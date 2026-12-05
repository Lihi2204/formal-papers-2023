module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Naryshkin, Andrea Vaccaro,
   "Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic groups",
   arXiv:2306.02056, https://arxiv.org/abs/2306.02056, DOI:
   https://doi.org/10.1007/s00208-024-03075-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02056.Defs

/-!
# Sequential Gromov Boundary and Compactness of Combinatorial Geodesic Ray Sets

This module establishes the canonical Gromov boundary carrier `CayleyBoundary` for a word-hyperbolic
group `G` with a finite symmetric generating set `S` (`IsFinSymmGen S`), together with
Proposition 3.1 (`\label{prop:compact}`) and the closedness/compactness of the boundary-ray
incidence relation needed for Proposition 3.3 of Petr Naryshkin and Andrea Vaccaro, *Hyperfiniteness
and Borel asymptotic dimension of boundary actions of hyperbolic groups* (`arXiv:2306.02056`).

## Main declarations

- `Papers.«arxiv-2306.02056».CayleyBoundary`,
  `Papers.«arxiv-2306.02056».cayleyRayLimit`,
  `Papers.«arxiv-2306.02056».cayleyCGRSet`
- `Papers.«arxiv-2306.02056».image_mul_left_cayleyCGRSet`,
  `Papers.«arxiv-2306.02056».nonempty_cayleyCGRSet`,
  `Papers.«arxiv-2306.02056».dist_le_two_mul_delta_of_mem_cayleyCGRSet`
- `Papers.«arxiv-2306.02056».cgrIncidenceSetAt`,
  `Papers.«arxiv-2306.02056».cgrIncidenceSet`,
  `Papers.«arxiv-2306.02056».isClosed_cgrIncidenceSet`,
  `Papers.«arxiv-2306.02056».isCompact_cgrIncidenceSet`
- `Papers.«arxiv-2306.02056».isCompact_cayleyCGRSet`,
  `Papers.«arxiv-2306.02056».isCompact_cayleyCGRSet_one`
- `Papers.«arxiv-2306.02056».cgrSet_eq_of_isRipsHyperbolicWith`
  (`cgrSet_eq_of_isRipsHyperbolicWith`)

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Proposition 3.1 (`\label{prop:compact}`, lines 350–356): `isCompact_cayleyCGRSet`,
  `isCompact_cayleyCGRSet_one`, `nonempty_cayleyCGRSet`.
- Section 3, Step 1 of Proposition 3.3 (`\label{prop:Borel}`, lines 376–386): `cgrIncidenceSet`,
  `isClosed_cgrIncidenceSet`, `isCompact_cgrIncidenceSet`.
-/

public section

open Filter Function MeasureTheory Set SimpleGraph TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2306_02056

section CompactCGR

/-- Canonical sequential Gromov boundary $\partial G$ of a word-hyperbolic group `G` with respect
to a finite symmetric generating set `S` (`hS : IsFinSymmGen S`) at basepoint `1 : G`. -/
abbrev CayleyBoundary {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) : Type _ :=
  @Metric.GromovBoundary G hS.insert_one.wordMetricSpace.toPseudoMetricSpace (1 : G)
    (hG.isGromovHyperbolic hS.insert_one)

/-- Scoped isometric action instance on `(G, hS.insert_one.wordMetricSpace)`. -/
scoped instance instIsIsometricSMulWordMetric {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) :
    let _ : MetricSpace G := hS.insert_one.wordMetricSpace
    IsIsometricSMul G G :=
  hS.insert_one.isIsometricSMul_wordMetricSpace

/-- Scoped properness instance on `(G, hS.insert_one.wordMetricSpace)`. -/
scoped instance instProperSpaceWordMetric {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) :
    @ProperSpace G hS.insert_one.wordMetricSpace.toPseudoMetricSpace :=
  hS.insert_one.properSpace_wordMetricSpace

/-- Scoped separability instance on `(G, hS.insert_one.wordMetricSpace)`. -/
scoped instance instSeparableSpaceWordMetric {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) :
    @SeparableSpace G hS.insert_one.wordMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace G := hS.insert_one.wordMetricSpace
  have _ : Countable G := hS.countable
  exact ⟨⟨Set.univ, Set.countable_univ, dense_univ⟩⟩

/-- Scoped `MulAction G (CayleyBoundary hS hG)`. -/
noncomputable scoped instance instMulActionCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    MulAction G (CayleyBoundary hS hG) :=
  @MulAction.instMulActionGromovBoundary G G _ hS.insert_one.wordMetricSpace.toPseudoMetricSpace _
    hS.insert_one.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS.insert_one) (1 : G)

/-- Scoped `ContinuousConstSMul G (CayleyBoundary hS hG)`. -/
scoped instance instContinuousConstSMulCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    ContinuousConstSMul G (CayleyBoundary hS hG) :=
  @MulAction.instContinuousConstSMulGromovBoundary G G _
    hS.insert_one.wordMetricSpace.toPseudoMetricSpace _
    hS.insert_one.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS.insert_one) (1 : G)

/-- Scoped `MeasurableConstSMul G (CayleyBoundary hS hG)`. -/
scoped instance instMeasurableConstSMulCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    MeasurableConstSMul G (CayleyBoundary hS hG) :=
  @MulAction.instMeasurableConstSMulGromovBoundary G G _
    hS.insert_one.wordMetricSpace.toPseudoMetricSpace
    (hG.isGromovHyperbolic hS.insert_one) _
    hS.insert_one.isIsometricSMul_wordMetricSpace (1 : G)

/-- Scoped `CompactSpace (CayleyBoundary hS hG)`. -/
scoped instance instCompactSpaceCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    CompactSpace (CayleyBoundary hS hG) :=
  hS.insert_one.compactSpace_gromovBoundary hG (1 : G)

/-- Scoped `SeparableSpace (CayleyBoundary hS hG)`. -/
scoped instance instSeparableSpaceCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    SeparableSpace (CayleyBoundary hS hG) := by
  let _ : MetricSpace G := hS.insert_one.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS.insert_one
  have _ : SeparableSpace G := instSeparableSpaceWordMetric hS
  exact Metric.instSeparableSpaceGromovBoundary (1 : G)

/-- Scoped `SecondCountableTopology (CayleyBoundary hS hG)`. -/
scoped instance instSecondCountableTopologyCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    SecondCountableTopology (CayleyBoundary hS hG) := by
  let _ : MetricSpace G := hS.insert_one.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS.insert_one
  have _ : SeparableSpace G := instSeparableSpaceWordMetric hS
  exact Metric.instSecondCountableTopologyGromovBoundary (1 : G)

/-- Scoped `PolishSpace (CayleyBoundary hS hG)`. -/
scoped instance instPolishSpaceCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    PolishSpace (CayleyBoundary hS hG) := by
  let _ : MetricSpace G := hS.insert_one.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS.insert_one
  have _ : ProperSpace G := hS.insert_one.properSpace_wordMetricSpace
  exact Metric.polishSpace_gromovBoundary_of_properSpace (1 : G)

/-- Scoped `StandardBorelSpace (CayleyBoundary hS hG)`. -/
scoped instance instStandardBorelSpaceCayleyBoundary {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    StandardBorelSpace (CayleyBoundary hS hG) := by
  let _ : MetricSpace G := hS.insert_one.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS.insert_one
  have _ : ProperSpace G := hS.insert_one.properSpace_wordMetricSpace
  exact Metric.standardBorelSpace_gromovBoundary_of_properSpace (1 : G)

/-- Any finite discrete Borel space induces `BorelSpace (ℕ → α)` and
`StandardBorelSpace (ℕ → α)` under the product measurable space. -/
theorem borelSpace_and_standardBorelSpace_pi_nat {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α] [Finite α] :
    BorelSpace (ℕ → α) ∧ StandardBorelSpace (ℕ → α) :=
  ⟨inferInstance, inferInstance⟩

/-- Independence of `SimpleGraph.cgrSet` from the Rips hyperbolicity parameter `ν` and witness. -/
theorem cgrSet_eq_of_isRipsHyperbolicWith {V : Type*} {Γ : SimpleGraph V} {ν₁ ν₂ : ℕ}
    (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Γ.IsRipsHyperbolicWith ν₂) (o x : V)
    (η : @Metric.GromovBoundary V hrips₁.connected.metricSpace.toPseudoMetricSpace o
      hrips₁.isGromovHyperbolic) :
    SimpleGraph.cgrSet hrips₁ o x η = SimpleGraph.cgrSet hrips₂ o x η := by rfl

/-- Any `δ`-hyperbolic Cayley graph of a finite symmetric generating set yields
`TauCeti.IsWordHyperbolicGroup G`. -/
lemma IsFinSymmGen.isWordHyperbolicGroup_of_delta {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) {δ : ℝ} (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) :
    TauCeti.IsWordHyperbolicGroup G :=
  (exists_isGraphDeltaHyperbolic_mulCayley_iff hS).mp ⟨δ, hδ⟩

/-- Existence of a Rips hyperbolicity constant `ν : ℕ` for `SimpleGraph.mulCayley S` when `G` is
word-hyperbolic. -/
theorem exists_isRipsHyperbolicWith_mulCayley {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    ∃ ν : ℕ, (SimpleGraph.mulCayley S).IsRipsHyperbolicWith ν := by
  have hgh : @Metric.IsGromovHyperbolic G
      hS.connected_mulCayley.metricSpace.toPseudoMetricSpace := by
    rw [metricSpace_mulCayley_eq_wordMetricSpace hS]
    exact hG.isGromovHyperbolic hS.insert_one
  exact (hS.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic).mpr hgh

/-- Every combinatorial geodesic ray in `SimpleGraph.mulCayley S` is a Gromov sequence at basepoint
`1 : G` in `hS.insert_one.wordMetricSpace`. -/
lemma isGromovSeq_cayleyRay {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S) {γ : ℕ → G}
    (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ) :
    @Metric.IsGromovSeq G hS.insert_one.wordMetricSpace.toPseudoMetricSpace (1 : G) γ := by
  rw [← metricSpace_mulCayley_eq_wordMetricSpace hS]
  exact hγ.isGromovSeq hS.connected_mulCayley (1 : G)

/-- Boundary limit in `CayleyBoundary hS hG` of a combinatorial geodesic ray in
`SimpleGraph.mulCayley S`. -/
noncomputable def cayleyRayLimit {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {γ : ℕ → G}
    (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ) : CayleyBoundary hS hG :=
  @Metric.GromovBoundary.mk G hS.insert_one.wordMetricSpace.toPseudoMetricSpace
    (hG.isGromovHyperbolic hS.insert_one) (1 : G) γ (isGromovSeq_cayleyRay hS hγ)

lemma cayleyRayLimit_def {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {γ : ℕ → G}
    (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ) :
    cayleyRayLimit hS hG hγ =
      @Metric.GromovBoundary.mk G hS.insert_one.wordMetricSpace.toPseudoMetricSpace
        (hG.isGromovHyperbolic hS.insert_one) (1 : G) γ (isGromovSeq_cayleyRay hS hγ) := by
  rfl

@[simp]
lemma smul_cayleyRayLimit {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (g : G) {γ : ℕ → G}
    (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ) :
    g • cayleyRayLimit hS hG hγ =
    cayleyRayLimit hS hG (hγ.map_iso (SimpleGraph.mulCayleyLeftIso S g)) :=
  @MulAction.smul_gromovBoundary_mk G G _ hS.insert_one.wordMetricSpace.toPseudoMetricSpace _
    hS.insert_one.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS.insert_one) (1 : G) g γ
    (isGromovSeq_cayleyRay hS hγ)

lemma cayleyRayLimit_shift {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {γ : ℕ → G}
    (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ) (k : ℕ) :
    cayleyRayLimit hS hG (hγ.shift k) = cayleyRayLimit hS hG hγ := by
  obtain ⟨ν, hrips⟩ := exists_isRipsHyperbolicWith_mulCayley hS hG
  have hm : hrips.connected.metricSpace = hS.insert_one.wordMetricSpace :=
    metricSpace_mulCayley_eq_wordMetricSpace hS
  have hgen : ∀ (m : MetricSpace G) (_ : hrips.connected.metricSpace = m)
      (hgh : @Metric.IsGromovHyperbolic G m.toPseudoMetricSpace)
      (h1 : @Metric.IsGromovSeq G m.toPseudoMetricSpace (1 : G) (fun n ↦ γ (k + n)))
      (h2 : @Metric.IsGromovSeq G m.toPseudoMetricSpace (1 : G) γ),
      @Metric.GromovBoundary.mk G m.toPseudoMetricSpace hgh (1 : G) (fun n ↦ γ (k + n)) h1 =
        @Metric.GromovBoundary.mk G m.toPseudoMetricSpace hgh (1 : G) γ h2 := by
    intro m hm' hgh h1 h2
    subst hm'
    have hgh_eq : hgh = hrips.isGromovHyperbolic := Subsingleton.elim _ _
    subst hgh_eq
    exact hγ.limit_shift hrips (1 : G) k
  exact hgen _ hm _ _ _

lemma cayleyRayLimit_eq_iff_bdd_dist {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {γ₁ γ₂ : ℕ → G}
    (hγ₁ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ₁)
    (hγ₂ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ₂) :
    cayleyRayLimit hS hG hγ₁ = cayleyRayLimit hS hG hγ₂ ↔
      ∃ C : ℕ, ∀ n : ℕ, (SimpleGraph.mulCayley S).dist (γ₁ n) (γ₂ n) ≤ C := by
  obtain ⟨ν, hrips⟩ := exists_isRipsHyperbolicWith_mulCayley hS hG
  have hm : hrips.connected.metricSpace = hS.insert_one.wordMetricSpace :=
    metricSpace_mulCayley_eq_wordMetricSpace hS
  have hgen : ∀ (m : MetricSpace G) (_ : hrips.connected.metricSpace = m)
      (hgh : @Metric.IsGromovHyperbolic G m.toPseudoMetricSpace)
      (h1 : @Metric.IsGromovSeq G m.toPseudoMetricSpace (1 : G) γ₁)
      (h2 : @Metric.IsGromovSeq G m.toPseudoMetricSpace (1 : G) γ₂),
      (@Metric.GromovBoundary.mk G m.toPseudoMetricSpace hgh (1 : G) γ₁ h1 =
        @Metric.GromovBoundary.mk G m.toPseudoMetricSpace hgh (1 : G) γ₂ h2) ↔
        ∃ C : ℕ, ∀ n : ℕ, (SimpleGraph.mulCayley S).dist (γ₁ n) (γ₂ n) ≤ C := by
    intro m hm' hgh h1 h2
    subst hm'
    have hgh_eq : hgh = hrips.isGromovHyperbolic := Subsingleton.elim _ _
    subst hgh_eq
    exact hγ₁.limit_eq_iff_bdd_dist hrips (1 : G) hγ₂
  exact hgen _ hm _ _ _

/-- The set $\mathrm{CGR}(x, \eta)$ of combinatorial geodesic rays in `SimpleGraph.mulCayley S`
starting at `x : G` and converging to `η : CayleyBoundary hS hG`. -/
def cayleyCGRSet {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) (η : CayleyBoundary hS hG) : Set (ℕ → G) :=
  {γ : ℕ → G | ∃ hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ,
    γ 0 = x ∧ cayleyRayLimit hS hG hγ = η}

lemma cayleyCGRSet_def {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) (η : CayleyBoundary hS hG) :
    cayleyCGRSet hS hG x η =
      {γ : ℕ → G | ∃ hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ,
        γ 0 = x ∧ cayleyRayLimit hS hG hγ = η} := by rfl

@[simp, grind =]
lemma mem_cayleyCGRSet_iff {G : Type*} [Group G] {S : Set G} {hS : IsFinSymmGen S}
    {hG : TauCeti.IsWordHyperbolicGroup G} {x : G} {η : CayleyBoundary hS hG} {γ : ℕ → G} :
    γ ∈ cayleyCGRSet hS hG x η ↔
      ∃ hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ,
        γ 0 = x ∧ cayleyRayLimit hS hG hγ = η := by rfl

/-- Left-translation equivariance of `cayleyCGRSet`. -/
theorem image_mul_left_cayleyCGRSet {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (g x : G) (η : CayleyBoundary hS hG) :
    (fun (γ : ℕ → G) (n : ℕ) ↦ g * γ n) '' cayleyCGRSet hS hG x η =
      cayleyCGRSet hS hG (g * x) (g • η) := by
  ext γ'
  simp only [Set.mem_image, mem_cayleyCGRSet_iff]
  constructor
  · rintro ⟨γ, ⟨hγ, rfl, rfl⟩, rfl⟩
    exact ⟨hγ.map_iso (SimpleGraph.mulCayleyLeftIso S g), rfl,
      (smul_cayleyRayLimit hS hG g hγ).symm⟩
  · rintro ⟨hγ', hx', hlim'⟩
    have hγinv : (SimpleGraph.mulCayley S).IsCombGeodesicRay (fun n ↦ g⁻¹ * γ' n) :=
      hγ'.map_iso (SimpleGraph.mulCayleyLeftIso S g⁻¹)
    refine ⟨fun n ↦ g⁻¹ * γ' n, ⟨hγinv, by simp [hx'], ?_⟩,
      funext fun n ↦ mul_inv_cancel_left g (γ' n)⟩
    apply (MulAction.injective g)
    dsimp only
    rw [smul_cayleyRayLimit, ← hlim']
    congr 1
    exact funext fun n ↦ mul_inv_cancel_left g (γ' n)

lemma mem_cayleyCGRSet_mul_left_iff {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (g x : G) (η : CayleyBoundary hS hG) {γ : ℕ → G} :
    (fun n ↦ g * γ n) ∈ cayleyCGRSet hS hG (g * x) (g • η) ↔ γ ∈ cayleyCGRSet hS hG x η := by
  rw [← image_mul_left_cayleyCGRSet]
  exact Function.Injective.mem_set_image fun _ _ h ↦
    funext fun n ↦ mul_left_cancel (congr_fun h n)

/-- Every `cayleyCGRSet hS hG x η` is nonempty. -/
theorem nonempty_cayleyCGRSet {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) (η : CayleyBoundary hS hG) :
    (cayleyCGRSet hS hG x η).Nonempty := by
  obtain ⟨ν, hrips⟩ := exists_isRipsHyperbolicWith_mulCayley hS hG
  have hm : hrips.connected.metricSpace = hS.insert_one.wordMetricSpace :=
    metricSpace_mulCayley_eq_wordMetricSpace hS
  have hfine := isFine_mulCayley hS.finite hS.inv_eq_self
  have hgen : ∀ (m : MetricSpace G) (_ : hrips.connected.metricSpace = m)
      (hgh : @Metric.IsGromovHyperbolic G m.toPseudoMetricSpace)
      (ξ : @Metric.GromovBoundary G m.toPseudoMetricSpace (1 : G) hgh),
      ∃ (γ : ℕ → G) (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ)
        (hs : @Metric.IsGromovSeq G m.toPseudoMetricSpace (1 : G) γ),
        γ 0 = x ∧ @Metric.GromovBoundary.mk G m.toPseudoMetricSpace hgh (1 : G) γ hs = ξ := by
    intro m hm' hgh ξ
    subst hm'
    have hgh_eq : hgh = hrips.isGromovHyperbolic := Subsingleton.elim _ _
    subst hgh_eq
    obtain ⟨γ, hγ⟩ := SimpleGraph.nonempty_cgrSet_of_isFine hrips hfine (1 : G) x ξ
    rw [SimpleGraph.mem_cgrSet_iff] at hγ
    obtain ⟨hray, hx0, hlim⟩ := hγ
    exact ⟨γ, hray, hray.isGromovSeq hrips.connected (1 : G), hx0, hlim⟩
  obtain ⟨γ, hγ, _, h0, hlim⟩ := hgen _ hm _ η
  exact ⟨γ, hγ, h0, hlim⟩

/-- Coterminal combinatorial geodesic rays in `cayleyCGRSet hS hG x η` stay within `2 * ⌊δ⌋₊`
(hence `≤ 2 * δ`) at every time step when `mulCayley S` is `δ`-hyperbolic. -/
theorem dist_le_two_mul_delta_of_mem_cayleyCGRSet {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {x : G} {η : CayleyBoundary hS hG}
    {γ₁ γ₂ : ℕ → G} (h₁ : γ₁ ∈ cayleyCGRSet hS hG x η) (h₂ : γ₂ ∈ cayleyCGRSet hS hG x η)
    (t : ℕ) :
    ((SimpleGraph.mulCayley S).dist (γ₁ t) (γ₂ t) : ℝ) ≤ 2 * δ := by
  let hrips := hδ.isRipsHyperbolicWith_floor hS.connected_mulCayley
  have hm : hrips.connected.metricSpace = hS.insert_one.wordMetricSpace :=
    metricSpace_mulCayley_eq_wordMetricSpace hS
  obtain ⟨hγ₁, hx₁, hlim₁⟩ := h₁
  obtain ⟨hγ₂, hx₂, hlim₂⟩ := h₂
  have hlim_eq : cayleyRayLimit hS hG hγ₁ = cayleyRayLimit hS hG hγ₂ := hlim₁.trans hlim₂.symm
  have hgen : ∀ (m : MetricSpace G) (_ : hrips.connected.metricSpace = m)
      (hgh : @Metric.IsGromovHyperbolic G m.toPseudoMetricSpace)
      (hs₁ : @Metric.IsGromovSeq G m.toPseudoMetricSpace (1 : G) γ₁)
      (hs₂ : @Metric.IsGromovSeq G m.toPseudoMetricSpace (1 : G) γ₂),
      @Metric.GromovBoundary.mk G m.toPseudoMetricSpace hgh (1 : G) γ₁ hs₁ =
        @Metric.GromovBoundary.mk G m.toPseudoMetricSpace hgh (1 : G) γ₂ hs₂ →
      (SimpleGraph.mulCayley S).dist (γ₁ t) (γ₂ t) ≤ 2 * ⌊δ⌋₊ := by
    intro m hm' hgh hs₁ hs₂ heq
    subst hm'
    have hgh_eq : hgh = hrips.isGromovHyperbolic := Subsingleton.elim _ _
    subst hgh_eq
    exact hγ₁.dist_le_two_mul_of_limit_eq hrips (1 : G) hγ₂ (hx₁.trans hx₂.symm) heq t
  have hnat := hgen _ hm _ _ _ hlim_eq
  calc ((SimpleGraph.mulCayley S).dist (γ₁ t) (γ₂ t) : ℝ)
      ≤ ((2 * ⌊δ⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = 2 * (⌊δ⌋₊ : ℝ) := by push_cast; ring
    _ ≤ 2 * δ := by linarith [Nat.floor_le hδ.pos.le]

/-- The incidence set $A_x = \{(\eta, \gamma) \in \partial G \times G^\mathbb{N} \mid
\gamma \in \mathrm{CGR}(x, \eta)\}$ at an arbitrary starting vertex `x : G`. -/
def cgrIncidenceSetAt {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) : Set (CayleyBoundary hS hG × (ℕ → G)) :=
  {p | p.2 ∈ cayleyCGRSet hS hG x p.1}

lemma cgrIncidenceSetAt_def {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) :
    cgrIncidenceSetAt hS hG x = {p | p.2 ∈ cayleyCGRSet hS hG x p.1} := by rfl

@[simp]
lemma mem_cgrIncidenceSetAt_iff {G : Type*} [Group G] {S : Set G} {hS : IsFinSymmGen S}
    {hG : TauCeti.IsWordHyperbolicGroup G} {x : G} {p : CayleyBoundary hS hG × (ℕ → G)} :
    p ∈ cgrIncidenceSetAt hS hG x ↔ p.2 ∈ cayleyCGRSet hS hG x p.1 := by rfl

/-- The incidence set $A = \{(\eta, \Gamma) \in \partial G \times G^\mathbb{N} \mid
\Gamma \in \mathrm{CGR}(e, \eta)\}$ from Proposition 3.3 (`main.tex` line 378). -/
def cgrIncidenceSet {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) : Set (CayleyBoundary hS hG × (ℕ → G)) :=
  cgrIncidenceSetAt hS hG (1 : G)

lemma cgrIncidenceSet_def {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) :
    cgrIncidenceSet hS hG = {p | p.2 ∈ cayleyCGRSet hS hG (1 : G) p.1} := by rfl

@[simp]
lemma mem_cgrIncidenceSet_iff {G : Type*} [Group G] {S : Set G} {hS : IsFinSymmGen S}
    {hG : TauCeti.IsWordHyperbolicGroup G} {p : CayleyBoundary hS hG × (ℕ → G)} :
    p ∈ cgrIncidenceSet hS hG ↔ p.2 ∈ cayleyCGRSet hS hG (1 : G) p.1 := by rfl

/-- Closedness of `cgrIncidenceSetAt hS hG x` in `∂G × (ℕ → G)` when `G` has the discrete
topology. -/
theorem isClosed_cgrIncidenceSetAt {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) :
    IsClosed (cgrIncidenceSetAt hS hG x) := by
  have _ : Countable G := hS.countable
  rw [← isSeqClosed_iff_isClosed]
  intro ps p hps htend
  have htend_η : Tendsto (fun k ↦ (ps k).1) atTop (𝓝 p.1) := continuous_fst.tendsto _ |>.comp htend
  have htend_γ : Tendsto (fun k ↦ (ps k).2) atTop (𝓝 p.2) := continuous_snd.tendsto _ |>.comp htend
  have hpt : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, (ps k).2 m = p.2 m := fun m ↦
    eventually_atTop.mp ((tendsto_pi_nhds.mp htend_γ m) (isOpen_discrete {p.2 m} |>.mem_nhds rfl))
  have hp0 : p.2 0 = x := by
    obtain ⟨N, hN⟩ := hpt 0
    rw [← hN N le_rfl]
    exact (hps N).choose_spec.1
  have hp_ray : (SimpleGraph.mulCayley S).IsCombGeodesicRay p.2 := by
    rw [SimpleGraph.isCombGeodesicRay_iff]
    intro m n
    obtain ⟨Nm, hNm⟩ := hpt m
    obtain ⟨Nn, hNn⟩ := hpt n
    let N := max Nm Nn
    rw [← hNm N (le_max_left _ _), ← hNn N (le_max_right _ _)]
    exact SimpleGraph.isCombGeodesicRay_iff.mp (hps N).choose m n
  refine ⟨hp_ray, hp0, ?_⟩
  obtain ⟨ν, hrips⟩ := exists_isRipsHyperbolicWith_mulCayley hS hG
  have hm : hrips.connected.metricSpace = hS.insert_one.wordMetricSpace :=
    metricSpace_mulCayley_eq_wordMetricSpace hS
  have hfine := isFine_mulCayley hS.finite hS.inv_eq_self
  obtain ⟨ρ, hρ_ray, hρ0, hρ_lim⟩ := nonempty_cayleyCGRSet hS hG x p.1
  rw [← hρ_lim, cayleyRayLimit_eq_iff_bdd_dist]
  refine ⟨6 * ν, fun m ↦ ?_⟩
  have hclose : ∃ N : ℕ, ∀ k ≥ N, ∃ α ∈ cayleyCGRSet hS hG x (ps k).1,
      ∃ β ∈ cayleyCGRSet hS hG x p.1,
        ∀ t ≤ m, (SimpleGraph.mulCayley S).dist (α t) (β t) ≤ 2 * ν := by
    have hgen : ∀ (ms : MetricSpace G) (_ : hrips.connected.metricSpace = ms)
        (hgh : @Metric.IsGromovHyperbolic G ms.toPseudoMetricSpace)
        (ηs : ℕ → @Metric.GromovBoundary G ms.toPseudoMetricSpace (1 : G) hgh)
        (η : @Metric.GromovBoundary G ms.toPseudoMetricSpace (1 : G) hgh),
        @Tendsto ℕ _ ηs atTop
          (@nhds _ (@Metric.instTopologicalSpaceGromovBoundary G ms.toPseudoMetricSpace hgh 1) η) →
        ∀ᶠ k in atTop,
          ∃ (α : ℕ → G) (hα : (SimpleGraph.mulCayley S).IsCombGeodesicRay α)
            (hsα : @Metric.IsGromovSeq G ms.toPseudoMetricSpace 1 α),
            α 0 = x ∧ @Metric.GromovBoundary.mk G ms.toPseudoMetricSpace hgh 1 α hsα = ηs k ∧
          ∃ (β : ℕ → G) (hβ : (SimpleGraph.mulCayley S).IsCombGeodesicRay β)
            (hsβ : @Metric.IsGromovSeq G ms.toPseudoMetricSpace 1 β),
            β 0 = x ∧ @Metric.GromovBoundary.mk G ms.toPseudoMetricSpace hgh 1 β hsβ = η ∧
            ∀ t ≤ m, (SimpleGraph.mulCayley S).dist (α t) (β t) ≤ 2 * ν := by
      intro ms hms hgh ηs η ht
      subst hms
      have hgh_eq : hgh = hrips.isGromovHyperbolic := Subsingleton.elim _ _
      subst hgh_eq
      have hne := fun μ ↦ SimpleGraph.nonempty_cgrSet_of_isFine hrips hfine 1 x μ
      have h := (SimpleGraph.tendsto_gromovBoundary_iff_cgrSet_close hrips 1 x hne).mp ht m
      filter_upwards [h] with k ⟨α, hα, β, hβ, hdist⟩
      rw [SimpleGraph.mem_cgrSet_iff] at hα hβ
      obtain ⟨hαr, hα0, hαl⟩ := hα
      obtain ⟨hβr, hβ0, hβl⟩ := hβ
      exact ⟨α, hαr, hαr.isGromovSeq hrips.connected 1, hα0, hαl,
        β, hβr, hβr.isGromovSeq hrips.connected 1, hβ0, hβl, hdist⟩
    refine (eventually_atTop.mp (hgen _ hm _ (fun k ↦ (ps k).1) p.1 htend_η)).imp
      fun N hN k hk ↦ ?_
    obtain ⟨α, hαr, _, hα0, hαl, β, hβr, _, hβ0, hβl, hdist⟩ := hN k hk
    exact ⟨α, ⟨hαr, hα0, hαl⟩, β, ⟨hβr, hβ0, hβl⟩, hdist⟩
  obtain ⟨N₁, hN₁⟩ := hclose
  obtain ⟨N₂, hN₂⟩ := hpt m
  let k := max N₁ N₂
  obtain ⟨α, hα, β, hβ, hαβ⟩ := hN₁ k (le_max_left _ _)
  have hpk_eq : (ps k).2 m = p.2 m := hN₂ k (le_max_right _ _)
  have hd_two : ∀ {ξ : CayleyBoundary hS hG} {u v : ℕ → G},
      u ∈ cayleyCGRSet hS hG x ξ → v ∈ cayleyCGRSet hS hG x ξ →
      (SimpleGraph.mulCayley S).dist (u m) (v m) ≤ 2 * ν := by
    intro ξ u v ⟨hu, hu0, hul⟩ ⟨hv, hv0, hvl⟩
    have hulv : cayleyRayLimit hS hG hu = cayleyRayLimit hS hG hv := hul.trans hvl.symm
    have hgen2 : ∀ (ms : MetricSpace G) (_ : hrips.connected.metricSpace = ms)
        (hgh : @Metric.IsGromovHyperbolic G ms.toPseudoMetricSpace)
        (su : @Metric.IsGromovSeq G ms.toPseudoMetricSpace 1 u)
        (sv : @Metric.IsGromovSeq G ms.toPseudoMetricSpace 1 v),
        @Metric.GromovBoundary.mk G ms.toPseudoMetricSpace hgh 1 u su =
          @Metric.GromovBoundary.mk G ms.toPseudoMetricSpace hgh 1 v sv →
        (SimpleGraph.mulCayley S).dist (u m) (v m) ≤ 2 * ν := by
      intro ms hms hgh su sv heq
      subst hms
      have hgh_eq : hgh = hrips.isGromovHyperbolic := Subsingleton.elim _ _
      subst hgh_eq
      exact hu.dist_le_two_mul_of_limit_eq hrips 1 hv (hu0.trans hv0.symm) heq m
    exact hgen2 _ hm _ _ _ hulv
  have hd1 : (SimpleGraph.mulCayley S).dist ((ps k).2 m) (α m) ≤ 2 * ν := hd_two (hps k) hα
  have hd2 : (SimpleGraph.mulCayley S).dist (α m) (β m) ≤ 2 * ν := hαβ m le_rfl
  have hd3 : (SimpleGraph.mulCayley S).dist (β m) (ρ m) ≤ 2 * ν :=
    hd_two hβ ⟨hρ_ray, hρ0, hρ_lim⟩
  rw [← hpk_eq]
  have ht1 := hS.connected_mulCayley.dist_triangle (u := (ps k).2 m) (v := α m) (w := ρ m)
  have ht2 := hS.connected_mulCayley.dist_triangle (u := α m) (v := β m) (w := ρ m)
  omega

/-- Closedness of the incidence set $A = \{(\eta, \Gamma) \mid \Gamma \in \mathrm{CGR}(e, \eta)\}$
in $\partial G \times G^\mathbb{N}$ (Step 1 of Proposition 3.3, `main.tex` line 381). -/
theorem isClosed_cgrIncidenceSet {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    IsClosed (cgrIncidenceSet hS hG) :=
  isClosed_cgrIncidenceSetAt hS hG (1 : G)

/-- Compactness of the incidence set `cgrIncidenceSetAt hS hG x` in `∂G × (ℕ → G)`. -/
theorem isCompact_cgrIncidenceSetAt {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) :
    IsCompact (cgrIncidenceSetAt hS hG x) := by
  have hbox : IsCompact (Set.univ.pi fun n : ℕ ↦
      {g : G | ((SimpleGraph.mulCayley S).dist x g : ℝ) ≤ n}) :=
    isCompact_univ_pi fun n ↦ (hS.finite_closedBall_mulCayley x n).isCompact
  refine (isCompact_univ.prod hbox).of_isClosed_subset (isClosed_cgrIncidenceSetAt hS hG x) ?_
  rintro ⟨η, γ⟩ ⟨hγ, rfl, _⟩
  refine ⟨trivial, fun n _ ↦ ?_⟩
  have hd : (SimpleGraph.mulCayley S).dist (γ 0) (γ n) = n := by
    simpa using hγ.dist_of_le (Nat.zero_le n)
  exact_mod_cast hd.le

/-- Compactness of `cgrIncidenceSet hS hG` in `∂G × (ℕ → G)`. -/
theorem isCompact_cgrIncidenceSet {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    IsCompact (cgrIncidenceSet hS hG) :=
  isCompact_cgrIncidenceSetAt hS hG (1 : G)

/-- Closedness of `cayleyCGRSet hS hG x η` in `ℕ → G` (`[DiscreteTopology G]`). -/
theorem isClosed_cayleyCGRSet {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (x : G)
    (η : CayleyBoundary hS hG) :
    IsClosed (cayleyCGRSet hS hG x η) :=
  (isClosed_cgrIncidenceSetAt hS hG x).preimage (Continuous.prodMk_right η)

/-- **Proposition 3.1** (`\label{prop:compact}`, general base vertex `x`): `cayleyCGRSet hS hG x η`
is compact in `ℕ → G` equipped with the product of the discrete topology on `G`. -/
theorem isCompact_cayleyCGRSet {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (x : G)
    (η : CayleyBoundary hS hG) :
    IsCompact (cayleyCGRSet hS hG x η) := by
  have hbox : IsCompact (Set.univ.pi fun n : ℕ ↦
      {g : G | ((SimpleGraph.mulCayley S).dist x g : ℝ) ≤ n}) :=
    isCompact_univ_pi fun n ↦ (hS.finite_closedBall_mulCayley x n).isCompact
  refine hbox.of_isClosed_subset (isClosed_cayleyCGRSet hS hG x η) fun γ ⟨hγ, hx, _⟩ n _ ↦ ?_
  have hd : (SimpleGraph.mulCayley S).dist x (γ n) = n := by
    simpa [hx] using hγ.dist_of_le (Nat.zero_le n)
  exact_mod_cast hd.le

/-- **Proposition 3.1** (`\label{prop:compact}`, `main.tex` line 350): $\mathrm{CGR}(e, \eta)$ is
compact (and nonempty) in $G^\mathbb{N}$. -/
theorem isCompact_cayleyCGRSet_one {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) :
    IsCompact (cayleyCGRSet hS hG (1 : G) η) :=
  isCompact_cayleyCGRSet hS hG (1 : G) η

end CompactCGR

end Papers.arxiv_2306_02056
