module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.LineMeasure
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Poisson Process of Lines, Vacant Set, Invariance, and Harris–FKG

This module sets up the Poisson point process $\Pi$ on $\mathbb{L}$ with intensity $\alpha\mu$
($\alpha > 0$) from Section 2 (`\label{sec:lines}`) of Guillaume Blanc (arXiv:2310.09286v1):

- The intensity measure $\alpha\mu$ (`lineProcessIntensity`) and canonical Poisson point process
  law `linePoissonLaw α` on `Measure Line3`.
- The vacant set $\mathcal{V}(\pi) = \mathbb{T} \setminus \bigcup_{\ell \in \pi} \ell$
  (`vacantSet`), geodesic connectivity events `(x ↔ y)` (`isVacantGeodesic`), and predicates
  for vacant rays, half-lines, and bi-infinite lines (`vacantContainsRay`,
  `vacantContainsRayThrough`, `vacantContainsHalfLine`, `vacantContainsLine`).
- Automorphism invariance $\phi_* \Pi \stackrel{d}{=} \Pi$ (`map_autLine_linePoissonLaw`) and
  symmetry of `vacantContainsRayThrough` across children of the root.
- Ball intersection decay `lineMeasure_ballFinset_inter_le` and the finite-ball Harris–FKG
  correlation inequality `linePoissonLaw_real_mul_le_inter_of_monotone_ball`.

## Main declarations

- `Papers.«arxiv-2310.09286».lineProcessIntensity`, `Papers.«arxiv-2310.09286».linePoissonLaw`,
  `Papers.«arxiv-2310.09286».isPoissonRandomMeasure_linePoissonLaw`: Poisson process of lines
  with intensity $\alpha\mu$.
- `Papers.«arxiv-2310.09286».vacantSet`, `Papers.«arxiv-2310.09286».isVacantGeodesic`,
  `Papers.«arxiv-2310.09286».vacantContainsRay`,
  `Papers.«arxiv-2310.09286».vacantContainsRayThrough`,
  `Papers.«arxiv-2310.09286».vacantContainsHalfLine`,
  `Papers.«arxiv-2310.09286».vacantContainsLine`: vacant set and geometric percolation events.
- `Papers.«arxiv-2310.09286».map_autLine_linePoissonLaw`,
  `Papers.«arxiv-2310.09286».prob_vacantContainsRayThrough_eq_of_isChild`: automorphism invariance.
- `Papers.«arxiv-2310.09286».lineMeasure_ballFinset_inter_le`,
  `Papers.«arxiv-2310.09286».linePoissonLaw_real_mul_le_inter_of_monotone_ball`: ball intersection
  decay and finite-ball Harris–FKG correlation inequality.

## Source correspondence

- `3_1.tex`, Section 2 (`\label{sec:lines}`), introductory
  setup and basic properties of $\Pi$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_09286

/-! ### 1. Intensity Measure $\alpha\mu$ and Canonical Poisson Law -/

section PoissonSetup

/-- Intensity measure $\alpha \cdot \mu$ on `Line3` for parameter $\alpha \in \mathbb{R}$. -/
noncomputable def lineProcessIntensity (α : ℝ) : Measure Line3 :=
  ENNReal.ofReal α • lineMeasure

theorem lineProcessIntensity_def (α : ℝ) :
    lineProcessIntensity α = ENNReal.ofReal α • lineMeasure := rfl

@[simp]
theorem lineProcessIntensity_apply (α : ℝ) (s : Set Line3) :
    lineProcessIntensity α s = ENNReal.ofReal α * lineMeasure s := by
  rw [lineProcessIntensity_def, smul_apply, smul_eq_mul]

instance instSigmaFiniteLineProcessIntensity (α : ℝ) :
    SigmaFinite (lineProcessIntensity α) :=
  ⟨⟨⟨fun n ↦ spanningSets lineMeasure n, fun _ ↦ trivial,
    fun n ↦ by
      rw [lineProcessIntensity, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top lineMeasure n),
    iUnion_spanningSets lineMeasure⟩⟩⟩

/-- Canonical law of the Poisson process $\Pi$ of lines on $\mathbb{L}$ with intensity
$\alpha \cdot \mu$. -/
noncomputable def linePoissonLaw (α : ℝ) : Measure (Measure Line3) :=
  Measure.poissonLaw (lineProcessIntensity α)

instance instIsProbabilityMeasureLinePoissonLaw (α : ℝ) :
    IsProbabilityMeasure (linePoissonLaw α) := by
  rw [linePoissonLaw]
  infer_instance

theorem isPoissonRandomMeasure_linePoissonLaw (α : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure (linePoissonLaw α) id (lineProcessIntensity α) :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    (fun _ hf ↦ (lineProcessIntensity α).laplaceFunctional_poissonLaw hf)

theorem lineProcessIntensity_linePassesBoth {α : ℝ} (hα : 0 ≤ α) {x y : Tree3} (hxy : x ≠ y) :
    lineProcessIntensity α (linePassesBoth x y) =
      ENNReal.ofReal (α * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
  rw [lineProcessIntensity, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    lineMeasure_linePassesBoth hxy, ← ENNReal.ofReal_mul hα]

theorem lineProcessIntensity_linePasses {α : ℝ} (hα : 0 ≤ α) (x : Tree3) :
    lineProcessIntensity α (linePasses x) = ENNReal.ofReal (3 / 4 * α) := by
  rw [lineProcessIntensity, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    lineMeasure_linePasses x, ← ENNReal.ofReal_mul hα]
  congr 1
  ring

end PoissonSetup

/-! ### 2. Vacant Set, Geodesic Connectivity, and Percolation Events -/

section VacantEvents

theorem isClopen_linePasses (x : Tree3) : IsClopen (linePasses x) := by
  have hcard : (tree3.neighborFinset x).card = 3 := by
    rw [tree3.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_tree3 x
  obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hfin_eq⟩ := Finset.card_eq_three.mp hcard
  have hadj₁ : tree3.Adj x w₁ :=
    (tree3.mem_neighborFinset x w₁).mp (hfin_eq ▸ Finset.mem_insert_self w₁ {w₂, w₃})
  have hadj₂ : tree3.Adj x w₂ :=
    (tree3.mem_neighborFinset x w₂).mp
      (hfin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ {w₃}))
  have hadj₃ : tree3.Adj x w₃ :=
    (tree3.mem_neighborFinset x w₃).mp
      (hfin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₃)))
  have hpart : linePasses x =
      linePassesBoth w₁ w₂ ∪ linePassesBoth w₂ w₃ ∪ linePassesBoth w₁ w₃ := by
    ext ℓ
    simp only [Set.mem_union, mem_linePasses_iff, mem_linePassesBoth_iff]
    constructor
    · intro hxℓ
      obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
      have hx_r := hxℓ
      rw [ha_range] at hx_r
      obtain ⟨m₀, rfl⟩ := hx_r
      have hadj_plus : tree3.Adj (a m₀) (a (m₀ + 1)) :=
        tree3.dist_eq_one_iff_adj.mp (by rw [ha_geo m₀ (m₀ + 1)]; omega)
      have hadj_minus : tree3.Adj (a m₀) (a (m₀ - 1)) :=
        tree3.dist_eq_one_iff_adj.mp (by rw [ha_geo m₀ (m₀ - 1)]; omega)
      have hne_pm : a (m₀ + 1) ≠ a (m₀ - 1) := fun h ↦ by
        have hd := ha_geo (m₀ + 1) (m₀ - 1)
        rw [h, SimpleGraph.dist_self] at hd
        omega
      have hp_mem : a (m₀ + 1) ∈ tree3.neighborFinset (a m₀) :=
        (tree3.mem_neighborFinset _ _).mpr hadj_plus
      have hm_mem : a (m₀ - 1) ∈ tree3.neighborFinset (a m₀) :=
        (tree3.mem_neighborFinset _ _).mpr hadj_minus
      rw [hfin_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp_mem hm_mem
      have hp_ℓ : a (m₀ + 1) ∈ lineVerts ℓ := ha_range ▸ ⟨m₀ + 1, rfl⟩
      have hm_ℓ : a (m₀ - 1) ∈ lineVerts ℓ := ha_range ▸ ⟨m₀ - 1, rfl⟩
      rcases hp_mem with hp1 | hp2 | hp3 <;> rcases hm_mem with hm1 | hm2 | hm3
      · exact False.elim (hne_pm (hp1.trans hm1.symm))
      · exact Or.inl (Or.inl ⟨hp1 ▸ hp_ℓ, hm2 ▸ hm_ℓ⟩)
      · exact Or.inr ⟨hp1 ▸ hp_ℓ, hm3 ▸ hm_ℓ⟩
      · exact Or.inl (Or.inl ⟨hm1 ▸ hm_ℓ, hp2 ▸ hp_ℓ⟩)
      · exact False.elim (hne_pm (hp2.trans hm2.symm))
      · exact Or.inl (Or.inr ⟨hp2 ▸ hp_ℓ, hm3 ▸ hm_ℓ⟩)
      · exact Or.inr ⟨hm1 ▸ hm_ℓ, hp3 ▸ hp_ℓ⟩
      · exact Or.inl (Or.inr ⟨hm2 ▸ hm_ℓ, hp3 ▸ hp_ℓ⟩)
      · exact False.elim (hne_pm (hp3.trans hm3.symm))
    · have hmid : ∀ {u v : Tree3}, tree3.Adj x u → tree3.Adj x v → u ≠ v →
          u ∈ lineVerts ℓ → v ∈ lineVerts ℓ → x ∈ lineVerts ℓ := by
        intro u v hxu hxv huv huℓ hvℓ
        have hpath : (Walk.cons hxu.symm (Walk.cons hxv Walk.nil)).IsPath := by
          simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨by rintro (rfl | rfl) <;> [exact hxu.ne rfl; exact huv rfl], hxv.ne⟩
        have hx_supp : x ∈ (isTree_tree3.uniquePath u v).support := by
          rw [← isTree_tree3.uniquePath_eq_of_isPath hpath]
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, true_or, or_true]
        exact mem_lineVerts_of_mem_uniquePath huℓ hvℓ hx_supp
      rintro ((⟨h1, h2⟩ | ⟨h2, h3⟩) | ⟨h1, h3⟩)
      · exact hmid hadj₁ hadj₂ hw12 h1 h2
      · exact hmid hadj₂ hadj₃ hw23 h2 h3
      · exact hmid hadj₁ hadj₃ hw13 h1 h3
  rw [hpart]
  exact ((isClopen_linePassesBoth hw12).union (isClopen_linePassesBoth hw23)).union
    (isClopen_linePassesBoth hw13)

/-- The vacant set $\mathcal{V}(\pi) = \{x \in \mathbb{T} : \pi\langle x \rangle = 0\}$ of vertices
not covered by any line in $\pi$. -/
def vacantSet (π : Measure Line3) : Set Tree3 :=
  {x : Tree3 | π (linePasses x) = 0}

theorem mem_vacantSet_iff {π : Measure Line3} {x : Tree3} :
    x ∈ vacantSet π ↔ π (linePasses x) = 0 := Iff.rfl

theorem measurableSet_mem_vacantSet (x : Tree3) :
    MeasurableSet {π : Measure Line3 | x ∈ vacantSet π} :=
  (Measure.measurable_coe (isClopen_linePasses x).isOpen.measurableSet)
    (measurableSet_singleton 0)

/-- The finite set of vertices on the unique geodesic segment $\llbracket x, y \rrbracket$. -/
noncomputable def geodesicPathSet (x y : Tree3) : Finset Tree3 :=
  (isTree_tree3.uniquePath x y).support.toFinset

/-- The set of lines $\langle \llbracket x, y \rrbracket \rangle$ hitting the geodesic segment
$\llbracket x, y \rrbracket$. -/
noncomputable def lineHitsGeodesic (x y : Tree3) : Set Line3 :=
  lineHitsSet (geodesicPathSet x y : Set Tree3)

theorem mem_lineHitsSet_iff {ℓ : Line3} {S : Set Tree3} :
    ℓ ∈ lineHitsSet S ↔ (lineVerts ℓ ∩ S).Nonempty :=
  Iff.rfl

private lemma lineHitsSet_finset_eq_biUnion (S : Finset Tree3) :
    lineHitsSet (S : Set Tree3) = ⋃ x ∈ (S : Set Tree3), linePasses x := by
  ext ℓ
  simp only [mem_lineHitsSet_iff, mem_linePasses_iff, Set.mem_iUnion, Set.Nonempty,
    Set.mem_inter_iff]
  exact ⟨fun ⟨x, hxℓ, hxS⟩ ↦ ⟨x, hxS, hxℓ⟩, fun ⟨x, hxS, hxℓ⟩ ↦ ⟨x, hxℓ, hxS⟩⟩

theorem isClosed_lineHitsSet_finset (S : Finset Tree3) :
    IsClosed (lineHitsSet (S : Set Tree3)) := by
  rw [lineHitsSet_finset_eq_biUnion]
  exact isClosed_biUnion_finset fun x _ ↦ (isClopen_linePasses x).isClosed

theorem measurableSet_lineHitsSet_finset (S : Finset Tree3) :
    MeasurableSet (lineHitsSet (S : Set Tree3)) :=
  (isClosed_lineHitsSet_finset S).measurableSet

theorem lineMeasure_lineHitsSet_finset_lt_top (S : Finset Tree3) :
    lineMeasure (lineHitsSet (S : Set Tree3)) < ⊤ := by
  rw [lineHitsSet_finset_eq_biUnion]
  refine lt_of_le_of_lt (measure_biUnion_finset_le S linePasses) ?_
  rw [ENNReal.sum_lt_top]
  intro x _
  rw [lineMeasure_linePasses x]
  exact ENNReal.ofReal_lt_top

/-- The geodesic connectivity event $(x \leftrightarrow y) = (\pi\langle\llbracket x, y \rrbracket
\rangle = 0)$ that the vacant set contains $\llbracket x, y \rrbracket$. -/
def isVacantGeodesic (π : Measure Line3) (x y : Tree3) : Prop :=
  π (lineHitsGeodesic x y) = 0

theorem isVacantGeodesic_iff_forall_mem {π : Measure Line3} {x y : Tree3} :
    isVacantGeodesic π x y ↔
      ∀ z ∈ (isTree_tree3.uniquePath x y).support, z ∈ vacantSet π := by
  rw [isVacantGeodesic, lineHitsGeodesic, lineHitsSet_finset_eq_biUnion,
    measure_biUnion_null_iff (geodesicPathSet x y).countable_toSet]
  simp only [geodesicPathSet, Finset.mem_coe, List.mem_toFinset, mem_vacantSet_iff]

theorem isVacantGeodesic_self_iff {π : Measure Line3} {x : Tree3} :
    isVacantGeodesic π x x ↔ x ∈ vacantSet π := by
  rw [isVacantGeodesic_iff_forall_mem, isTree_tree3.uniquePath_self]
  simp only [Walk.support_nil, List.mem_singleton, forall_eq]

theorem measurableSet_isVacantGeodesic (x y : Tree3) :
    MeasurableSet {π : Measure Line3 | isVacantGeodesic π x y} :=
  (Measure.measurable_coe (measurableSet_lineHitsSet_finset (geodesicPathSet x y)))
    (measurableSet_singleton 0)

/-- Event that the vacant set $\mathcal{V}(\pi)$ contains an infinite geodesic ray starting at
the root $\varnothing$. -/
def vacantContainsRay (π : Measure Line3) : Prop :=
  ∃ ξ : Boundary3, ∀ n : ℕ, ξ n ∈ vacantSet π

/-- Event that the vacant set $\mathcal{V}(\pi)$ contains a ray starting at $\varnothing$ and
passing through $w \in \mathbb{T}$. -/
def vacantContainsRayThrough (π : Measure Line3) (w : Tree3) : Prop :=
  ∃ ξ : Boundary3, (∀ n : ℕ, ξ n ∈ vacantSet π) ∧ ∃ n : ℕ, ξ n = w

/-- Event that the vacant set $\mathcal{V}(\pi)$ contains an infinite geodesic half-line
$(x_0, x_1, \ldots)$ starting at some vertex $x_0 \in \mathbb{T}$. -/
def vacantContainsHalfLine (π : Measure Line3) : Prop :=
  ∃ (x : ℕ → Tree3),
    (∀ i j : ℕ, tree3.dist (x i) (x j) = (i - j : ℤ).natAbs) ∧
    ∀ n : ℕ, x n ∈ vacantSet π

/-- Event that the vacant set $\mathcal{V}(\pi)$ contains a bi-infinite line
$\ell \in \mathbb{L}$. -/
def vacantContainsLine (π : Measure Line3) : Prop :=
  ∃ ℓ : Line3, (lineVerts ℓ : Set Tree3) ⊆ vacantSet π

theorem vacantContainsLine_of_rayThrough_children {π : Measure Line3} {w₁ w₂ : Tree3}
    (hw₁ : isTree_tree3.IsChild root3 root3 w₁) (hw₂ : isTree_tree3.IsChild root3 root3 w₂)
    (hw12 : w₁ ≠ w₂)
    (h1 : vacantContainsRayThrough π w₁) (h2 : vacantContainsRayThrough π w₂) :
    vacantContainsLine π := by
  obtain ⟨ξ₁, hξ₁_vac, n₁, hn₁⟩ := h1
  obtain ⟨ξ₂, hξ₂_vac, n₂, hn₂⟩ := h2
  have hn₁_eq : n₁ = 1 := by
    have h : tree3.vertexLength root3 (ξ₁.toFun n₁) = n₁ := ξ₁.vertexLength_apply n₁
    rw [hn₁, hw₁.vertexLength_eq, SimpleGraph.vertexLength_self] at h
    omega
  have hn₂_eq : n₂ = 1 := by
    have h : tree3.vertexLength root3 (ξ₂.toFun n₂) = n₂ := ξ₂.vertexLength_apply n₂
    rw [hn₂, hw₂.vertexLength_eq, SimpleGraph.vertexLength_self] at h
    omega
  have hξ₁_1 : ξ₁ 1 = w₁ := hn₁_eq ▸ hn₁
  have hξ₂_1 : ξ₂ 1 = w₂ := hn₂_eq ▸ hn₂
  have hne : ξ₁ ≠ ξ₂ := fun h ↦
    hw12 (hξ₁_1.symm.trans ((congrArg (fun ζ : Boundary3 ↦ ζ 1) h).trans hξ₂_1))
  refine ⟨lineOfRays ⟨(ξ₁, ξ₂), hne⟩, ?_⟩
  intro z hz
  rw [mem_lineVerts_lineOfRays_iff] at hz
  rcases hz with ⟨n, _, rfl | rfl⟩
  · exact hξ₁_vac n
  · exact hξ₂_vac n

theorem vacantContainsLine_iff_exists_midpoint (π : Measure Line3) :
    vacantContainsLine π ↔
      ∃ x₀ : Tree3, ∀ N : ℕ, ∃ u ∈ isTree_tree3.sphereFinset x₀ N,
        ∃ v ∈ isTree_tree3.sphereFinset x₀ N,
          tree3.dist u v = 2 * N ∧ isVacantGeodesic π u v := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
    refine ⟨a 0, fun N ↦ ?_⟩
    have hu_d : tree3.dist (a 0) (a (-(N : ℤ))) = N := by
      rw [ha_geo]
      omega
    have hv_d : tree3.dist (a 0) (a (N : ℤ)) = N := by
      rw [ha_geo]
      omega
    refine ⟨a (-(N : ℤ)), (isTree_tree3.mem_sphereFinset_iff).mpr hu_d,
      a (N : ℤ), (isTree_tree3.mem_sphereFinset_iff).mpr hv_d, ?_, ?_⟩
    · rw [ha_geo]
      omega
    · rw [isVacantGeodesic_iff_forall_mem]
      intro z hz
      apply hℓ
      have hu_ℓ : a (-(N : ℤ)) ∈ lineVerts ℓ := ha_range ▸ ⟨-(N : ℤ), rfl⟩
      have hv_ℓ : a (N : ℤ) ∈ lineVerts ℓ := ha_range ▸ ⟨(N : ℤ), rfl⟩
      exact mem_lineVerts_of_mem_uniquePath hu_ℓ hv_ℓ hz
  · rintro ⟨x₀, hN⟩
    classical
    let GoodPair (N : ℕ) : Finset (Tree3 × Tree3) :=
      ((isTree_tree3.sphereFinset x₀ N) ×ˢ (isTree_tree3.sphereFinset x₀ N)).filter
        (fun p ↦ tree3.dist p.1 p.2 = 2 * N ∧ isVacantGeodesic π p.1 p.2)
    have hGood_ne : ∀ N : ℕ, (GoodPair N).Nonempty := by
      intro N
      obtain ⟨u, hu, v, hv, hd, hvac⟩ := hN N
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hd, hvac⟩⟩
    let step1 : Tree3 × Tree3 → Tree3 × Tree3 := fun p ↦
      (isTree_tree3.treeParent x₀ p.1, isTree_tree3.treeParent x₀ p.2)
    have hstep1_maps : ∀ N : ℕ, ∀ p ∈ GoodPair (N + 1), step1 p ∈ GoodPair N := by
      intro N p hp
      simp only [GoodPair, Finset.mem_filter, Finset.mem_product,
        isTree_tree3.mem_sphereFinset_iff, SimpleGraph.vertexLength_def] at hp ⊢
      obtain ⟨⟨hu_d, hv_d⟩, huv_d, hvac⟩ := hp
      have hu_ne : p.1 ≠ x₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hu_d; omega
      have hv_ne : p.2 ≠ x₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hv_d; omega
      have hpu_child := isTree_tree3.isChild_treeParent hu_ne
      have hpv_child := isTree_tree3.isChild_treeParent hv_ne
      have hpu_d : tree3.dist x₀ (isTree_tree3.treeParent x₀ p.1) = N := by
        have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hpu_child).2
        omega
      have hpv_d : tree3.dist x₀ (isTree_tree3.treeParent x₀ p.2) = N := by
        have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hpv_child).2
        omega
      have htri : tree3.dist p.1 p.2 ≤
          tree3.dist p.1 (isTree_tree3.treeParent x₀ p.1) +
            tree3.dist (isTree_tree3.treeParent x₀ p.1) (isTree_tree3.treeParent x₀ p.2) +
            tree3.dist (isTree_tree3.treeParent x₀ p.2) p.2 := by
        have t1 := isTree_tree3.connected.dist_triangle
          (u := p.1) (v := isTree_tree3.treeParent x₀ p.1) (w := p.2)
        have t2 := isTree_tree3.connected.dist_triangle
          (u := isTree_tree3.treeParent x₀ p.1) (v := isTree_tree3.treeParent x₀ p.2) (w := p.2)
        omega
      have hadj_u1 : tree3.dist p.1 (isTree_tree3.treeParent x₀ p.1) = 1 :=
        tree3.dist_eq_one_iff_adj.mpr hpu_child.adj.symm
      have hadj_v1 : tree3.dist (isTree_tree3.treeParent x₀ p.2) p.2 = 1 :=
        tree3.dist_eq_one_iff_adj.mpr hpv_child.adj
      have htri2 : tree3.dist (isTree_tree3.treeParent x₀ p.1) (isTree_tree3.treeParent x₀ p.2) ≤
          N + N := by
        have t := isTree_tree3.connected.dist_triangle
          (u := isTree_tree3.treeParent x₀ p.1) (v := x₀) (w := isTree_tree3.treeParent x₀ p.2)
        rw [SimpleGraph.dist_comm (G := tree3) (u := isTree_tree3.treeParent x₀ p.1) (v := x₀)]
          at t
        omega
      have hp_dist : tree3.dist (isTree_tree3.treeParent x₀ p.1) (isTree_tree3.treeParent x₀ p.2) =
          2 * N := by omega
      have hvac' : isVacantGeodesic π (isTree_tree3.treeParent x₀ p.1)
          (isTree_tree3.treeParent x₀ p.2) := by
        rw [isVacantGeodesic_iff_forall_mem] at hvac ⊢
        intro z hz
        apply hvac z
        rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq] at hz ⊢
        have t1 := isTree_tree3.connected.dist_triangle
          (u := p.1) (v := isTree_tree3.treeParent x₀ p.1) (w := z)
        have t2 := isTree_tree3.connected.dist_triangle
          (u := z) (v := isTree_tree3.treeParent x₀ p.2) (w := p.2)
        have t3 := isTree_tree3.connected.dist_triangle (u := p.1) (v := z) (w := p.2)
        omega
      exact ⟨⟨hpu_d, hpv_d⟩, hp_dist, hvac'⟩
    have hstep1_iter : ∀ (N k : ℕ), ∀ q ∈ GoodPair (N + k), step1^[k] q ∈ GoodPair N := by
      intro N k
      induction k generalizing N with
      | zero => intro q hq; simpa using hq
      | succ k ih =>
        intro q hq
        rw [Function.iterate_succ_apply']
        exact hstep1_maps N _ (ih (N + 1) q ((Nat.add_right_comm N k 1).symm ▸ hq))
    let InfDesc : ℕ → Tree3 × Tree3 → Prop := fun N p ↦
      p ∈ GoodPair N ∧ ∀ k : ℕ, ∃ q ∈ GoodPair (N + k), step1^[k] q = p
    have hInf0 : ∃ p₀, InfDesc 0 p₀ := by
      let choice_k : ℕ → GoodPair 0 := fun k ↦
        have h0_mem : (hGood_ne k).choose ∈ GoodPair (0 + k) := by
          rw [Nat.zero_add]; exact (hGood_ne k).choose_spec
        ⟨step1^[k] (hGood_ne k).choose, hstep1_iter 0 k _ h0_mem⟩
      obtain ⟨p₀, hp₀_inf⟩ := Finite.exists_infinite_fiber choice_k
      refine ⟨p₀.1, p₀.2, fun k ↦ ?_⟩
      rw [Nat.zero_add]
      obtain ⟨m, hm_mem, hmk⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp hp₀_inf) k
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
      refine ⟨step1^[d] (hGood_ne (k + d)).choose,
        hstep1_iter k d (hGood_ne (k + d)).choose (hGood_ne (k + d)).choose_spec, ?_⟩
      rw [← Function.iterate_add_apply]
      exact congrArg Subtype.val hm_mem
    have hInf_step : ∀ N p, InfDesc N p → ∃ q, InfDesc (N + 1) q ∧ step1 q = p := by
      intro N p ⟨_, hp_inf⟩
      let candFin : Finset (Tree3 × Tree3) :=
        (GoodPair (N + 1)).filter (fun q ↦ step1 q = p)
      let choice_k : ℕ → candFin := fun k ↦
        let w := (hp_inf (k + 1)).choose
        have hw_mem : w ∈ GoodPair (N + (k + 1)) := (hp_inf (k + 1)).choose_spec.1
        have hw_eq : step1^[k + 1] w = p := (hp_inf (k + 1)).choose_spec.2
        have hw'_mem : step1^[k] w ∈ GoodPair (N + 1) := by
          have h1 : N + (k + 1) = (N + 1) + k := by omega
          exact hstep1_iter (N + 1) k w (h1 ▸ hw_mem)
        have hw'_step : step1 (step1^[k] w) = p := by
          rw [← Function.iterate_succ_apply' step1 k w]
          exact hw_eq
        ⟨step1^[k] w, Finset.mem_filter.mpr ⟨hw'_mem, hw'_step⟩⟩
      obtain ⟨q₀, hq₀_inf⟩ := Finite.exists_infinite_fiber choice_k
      have hq₀_mem : q₀.1 ∈ GoodPair (N + 1) := (Finset.mem_filter.mp q₀.2).1
      have hq₀_step : step1 q₀.1 = p := (Finset.mem_filter.mp q₀.2).2
      refine ⟨q₀.1, ⟨hq₀_mem, fun k ↦ ?_⟩, hq₀_step⟩
      obtain ⟨m, hm_mem, hmk⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp hq₀_inf) k
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
      let w := (hp_inf (k + d + 1)).choose
      have hw_mem : w ∈ GoodPair (N + (k + d + 1)) := (hp_inf (k + d + 1)).choose_spec.1
      have h1 : N + (k + d + 1) = (N + 1 + k) + d := by omega
      refine ⟨step1^[d] w, hstep1_iter (N + 1 + k) d w (h1 ▸ hw_mem), ?_⟩
      rw [← Function.iterate_add_apply]
      exact congrArg Subtype.val hm_mem
    let seqPair : ∀ N : ℕ, {p : Tree3 × Tree3 // InfDesc N p} := fun N ↦
      Nat.rec (motive := fun n ↦ {p : Tree3 × Tree3 // InfDesc n p})
        ⟨hInf0.choose, hInf0.choose_spec⟩
        (fun n prev ↦
          let h := hInf_step n prev.1 prev.2
          ⟨h.choose, h.choose_spec.1⟩) N
    let seq : ℕ → Tree3 × Tree3 := fun N ↦ (seqPair N).1
    have hseq_inf : ∀ N, InfDesc N (seq N) := fun N ↦ (seqPair N).2
    have hseq_step : ∀ N, step1 (seq (N + 1)) = seq N := fun N ↦
      (hInf_step N (seqPair N).1 (seqPair N).2).choose_spec.2
    let a : ℤ → Tree3 := fun k ↦
      if 0 ≤ k then (seq k.toNat).2 else (seq (-k).toNat).1
    have hp0_eq : (seq 0).1 = x₀ ∧ (seq 0).2 = x₀ := by
      have hp0 := (hseq_inf 0).1
      simp only [GoodPair, Finset.mem_filter, Finset.mem_product,
        isTree_tree3.mem_sphereFinset_iff, SimpleGraph.vertexLength_def] at hp0
      refine ⟨?_, ?_⟩
      · by_contra h
        have := isTree_tree3.connected.pos_dist_of_ne (Ne.symm h)
        omega
      · by_contra h
        have := isTree_tree3.connected.pos_dist_of_ne (Ne.symm h)
        omega
    have ha_zero : a 0 = x₀ := by
      simp only [a, le_rfl, ↓reduceIte, Int.toNat_zero, hp0_eq.2]
    have ha_pos_child : ∀ n : ℕ, isTree_tree3.IsChild x₀ (seq n).2 (seq (n + 1)).2 := by
      intro n
      have hpar : isTree_tree3.treeParent x₀ (seq (n + 1)).2 = (seq n).2 :=
        congrArg Prod.snd (hseq_step n)
      have hv_d : tree3.dist x₀ (seq (n + 1)).2 = n + 1 := by
        have hp := (hseq_inf (n + 1)).1
        simp only [GoodPair, Finset.mem_filter, Finset.mem_product,
          isTree_tree3.mem_sphereFinset_iff, SimpleGraph.vertexLength_def] at hp
        exact hp.1.2
      have hv_ne : (seq (n + 1)).2 ≠ x₀ := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hv_d; omega
      exact hpar ▸ isTree_tree3.isChild_treeParent hv_ne
    have ha_neg_child : ∀ n : ℕ, isTree_tree3.IsChild x₀ (seq n).1 (seq (n + 1)).1 := by
      intro n
      have hpar : isTree_tree3.treeParent x₀ (seq (n + 1)).1 = (seq n).1 :=
        congrArg Prod.fst (hseq_step n)
      have hu_d : tree3.dist x₀ (seq (n + 1)).1 = n + 1 := by
        have hp := (hseq_inf (n + 1)).1
        simp only [GoodPair, Finset.mem_filter, Finset.mem_product,
          isTree_tree3.mem_sphereFinset_iff, SimpleGraph.vertexLength_def] at hp
        exact hp.1.1
      have hu_ne : (seq (n + 1)).1 ≠ x₀ := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hu_d; omega
      exact hpar ▸ isTree_tree3.isChild_treeParent hu_ne
    have ha_adj : ∀ k : ℤ, tree3.Adj (a k) (a (k + 1)) := by
      intro k
      by_cases hk0 : 0 ≤ k
      · have hk1 : 0 ≤ k + 1 := by omega
        have htoNat : (k + 1).toNat = k.toNat + 1 := by omega
        simp only [a, hk0, hk1, ↓reduceIte, htoNat]
        exact (ha_pos_child k.toNat).adj
      · push Not at hk0
        by_cases hk1 : k = -1
        · subst hk1
          have hc : isTree_tree3.IsChild x₀ x₀ (seq 1).1 := hp0_eq.1 ▸ ha_neg_child 0
          have ha_m1 : a (-1) = (seq 1).1 := by
            simp only [a, show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte, neg_neg, Int.toNat_one]
          have ha_0' : a (-1 + 1) = x₀ := by
            simpa using ha_zero
          rw [ha_m1, ha_0']
          exact hc.adj.symm
        · have hk1' : ¬ 0 ≤ k + 1 := by omega
          have htoNat : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
          simp only [a, not_le.mpr hk0, hk1', ↓reduceIte, htoNat]
          exact (ha_neg_child (-(k + 1)).toNat).adj.symm
    have ha_inj : Function.Injective a := by
      intro i j hij
      have hdist_u : ∀ n : ℕ, tree3.dist x₀ (seq n).1 = n := fun n ↦ by
        have hp := (hseq_inf n).1
        simp only [GoodPair, Finset.mem_filter, Finset.mem_product,
          isTree_tree3.mem_sphereFinset_iff, SimpleGraph.vertexLength_def] at hp
        exact hp.1.1
      have hdist_v : ∀ n : ℕ, tree3.dist x₀ (seq n).2 = n := fun n ↦ by
        have hp := (hseq_inf n).1
        simp only [GoodPair, Finset.mem_filter, Finset.mem_product,
          isTree_tree3.mem_sphereFinset_iff, SimpleGraph.vertexLength_def] at hp
        exact hp.1.2
      have hdist_uv : ∀ n : ℕ, tree3.dist (seq n).1 (seq n).2 = 2 * n := fun n ↦ by
        have hp := (hseq_inf n).1
        simp only [GoodPair, Finset.mem_filter] at hp
        exact hp.2.1
      by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j
      · simp only [a, hi, hj, ↓reduceIte] at hij
        have hd : i.toNat = j.toNat := by
          rw [← hdist_v i.toNat, ← hdist_v j.toNat, hij]
        omega
      · simp only [a, hi, hj, ↓reduceIte] at hij
        have hd1 : tree3.dist x₀ (seq i.toNat).2 = i.toNat := hdist_v _
        have hd2 : tree3.dist x₀ (seq (-j).toNat).1 = (-j).toNat := hdist_u _
        rw [← hij] at hd2
        have hlen_eq : i.toNat = (-j).toNat := hd1.symm.trans hd2
        have h0 : tree3.dist (seq (-j).toNat).1 (seq i.toNat).2 = 0 := by
          rw [hij, SimpleGraph.dist_self]
        rw [hlen_eq, hdist_uv] at h0
        have hj_pos : 0 < (-j).toNat := by omega
        omega
      · simp only [a, hi, hj, ↓reduceIte] at hij
        have hd1 : tree3.dist x₀ (seq (-i).toNat).1 = (-i).toNat := hdist_u _
        have hd2 : tree3.dist x₀ (seq j.toNat).2 = j.toNat := hdist_v _
        rw [hij] at hd1
        have hlen_eq : (-i).toNat = j.toNat := hd1.symm.trans hd2
        have h0 : tree3.dist (seq (-i).toNat).1 (seq j.toNat).2 = 0 := by
          rw [hij, SimpleGraph.dist_self]
        rw [← hlen_eq, hdist_uv] at h0
        have hi_pos : 0 < (-i).toNat := by omega
        omega
      · simp only [a, hi, hj, ↓reduceIte] at hij
        have hd : (-i).toNat = (-j).toNat := by
          rw [← hdist_u (-i).toNat, ← hdist_u (-j).toNat, hij]
        omega
    have ha_geo : IsBiInfiniteGeodesic a := by
      have hdist_le : ∀ (r : ℕ) (m : ℤ), tree3.dist (a m) (a (m + r)) ≤ r := by
        intro r
        induction r with
        | zero =>
          intro m
          simp only [Nat.cast_zero, add_zero, SimpleGraph.dist_self, le_rfl]
        | succ r ihr =>
          intro m
          have h1 : m + ((r + 1 : ℕ) : ℤ) = (m + r) + 1 := by push_cast; ring
          rw [h1]
          have t := isTree_tree3.connected.dist_triangle
            (u := a m) (v := a (m + r)) (w := a ((m + r) + 1))
          have hstep1 : tree3.dist (a (m + r)) (a ((m + r) + 1)) = 1 :=
            tree3.dist_eq_one_iff_adj.mpr (ha_adj (m + r))
          have := ihr m
          omega
      have hlen : ∀ (d : ℕ) (m : ℤ), tree3.dist (a m) (a (m + d)) = d := by
        intro d
        induction d with
        | zero =>
          intro m
          simp only [Nat.cast_zero, add_zero, SimpleGraph.dist_self]
        | succ d ih =>
          intro m
          have h1 : m + ((d + 1 : ℕ) : ℤ) = (m + d) + 1 := by push_cast; ring
          rw [h1]
          have hadj : tree3.Adj (a (m + d)) (a ((m + d) + 1)) := ha_adj (m + d)
          rcases hadj.diff_dist_adj (u := a m) with heq | hplus | hminus
          · exfalso
            have hmem := isTree_tree3.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
              (isTree_tree3.uniquePath_isPath (a m) (a (m + d)))
              (isTree_tree3.uniquePath_isPath (a m) (a ((m + d) + 1))) hadj
            by_cases hanc : isTree_tree3.IsAncestor (a m) (a (m + d)) (a ((m + d) + 1))
            · have ha := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc
              rw [tree3.dist_eq_one_iff_adj.mpr hadj] at ha
              omega
            · have ha := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hmem hanc)
              rw [tree3.dist_eq_one_iff_adj.mpr hadj.symm] at ha
              omega
          · rw [ih m] at hplus
            exact hplus
          · exfalso
            rw [ih m] at hminus
            cases d with
            | zero =>
              have hstep1 : tree3.dist (a m) (a (m + (0 : ℕ) + 1)) = 1 := by
                simpa using tree3.dist_eq_one_iff_adj.mpr (ha_adj m)
              omega
            | succ d' =>
              have h2 : m + ((d' + 1 : ℕ) : ℤ) = (m + d') + 1 := by push_cast; ring
              have hadj_prev : tree3.Adj (a (m + d')) (a ((m + d') + 1)) := ha_adj (m + d')
              have hc1 : isTree_tree3.IsChild (a m) (a (m + d')) (a ((m + d') + 1)) := by
                refine isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨hadj_prev, ?_⟩
                have ih' := ih m
                rw [h2] at ih'
                have hle' := hdist_le d' m
                have htri_d' := isTree_tree3.connected.dist_triangle
                  (u := a m) (v := a (m + d')) (w := a (m + d' + 1))
                have hadj1 : tree3.dist (a (m + d')) (a (m + d' + 1)) = 1 :=
                  tree3.dist_eq_one_iff_adj.mpr hadj_prev
                linarith
              have hc2 : isTree_tree3.IsChild (a m) (a ((m + d') + 1 + 1)) (a ((m + d') + 1)) := by
                refine isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨?_, ?_⟩
                · rw [← h2]; exact hadj.symm
                · rw [← h2, ih m, hminus]; omega
              have hpar_eq := hc2.unique_parent hc1
              have hinj := ha_inj hpar_eq
              omega
      intro i j
      rcases le_total i j with hij | hji
      · obtain ⟨d, rfl⟩ := Int.exists_add_of_le hij
        rw [hlen d i]
        omega
      · obtain ⟨d, rfl⟩ := Int.exists_add_of_le hji
        rw [SimpleGraph.dist_comm (G := tree3), hlen d j]
        omega
    refine ⟨lineOfBiInfiniteGeodesic ha_geo, ?_⟩
    intro z hz
    rw [lineVerts_lineOfBiInfiniteGeodesic] at hz
    obtain ⟨k, rfl⟩ := hz
    by_cases hk0 : 0 ≤ k
    · simp only [a, hk0, ↓reduceIte]
      have hp := (hseq_inf k.toNat).1
      simp only [GoodPair, Finset.mem_filter] at hp
      exact (isVacantGeodesic_iff_forall_mem.mp hp.2.2) _
        (SimpleGraph.Walk.end_mem_support _)
    · simp only [a, hk0, ↓reduceIte]
      have hp := (hseq_inf (-k).toNat).1
      simp only [GoodPair, Finset.mem_filter] at hp
      exact (isVacantGeodesic_iff_forall_mem.mp hp.2.2) _
        (SimpleGraph.Walk.start_mem_support _)

theorem measurableSet_vacantContainsLine :
    MeasurableSet {π : Measure Line3 | vacantContainsLine π} := by
  have heq : {π : Measure Line3 | vacantContainsLine π} =
      ⋃ x₀ : Tree3, ⋂ N : ℕ,
        ⋃ u ∈ isTree_tree3.sphereFinset x₀ N,
          ⋃ v ∈ isTree_tree3.sphereFinset x₀ N,
            if tree3.dist u v = 2 * N then {π | isVacantGeodesic π u v} else ∅ := by
    ext π
    simp only [Set.mem_ofPred_eq, vacantContainsLine_iff_exists_midpoint, Set.mem_iUnion,
      Set.mem_iInter, exists_prop]
    refine exists_congr fun x₀ ↦ forall_congr' fun N ↦ exists_congr fun u ↦ ?_
    refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    split_ifs with hd
    · simp only [hd, true_and, Set.mem_ofPred_eq]
    · simp only [hd, false_and, Set.mem_empty_iff_false]
  rw [heq]
  refine MeasurableSet.iUnion fun x₀ ↦ MeasurableSet.iInter fun N ↦ ?_
  refine Finset.measurableSet_biUnion _ fun u _ ↦ Finset.measurableSet_biUnion _ fun v _ ↦ ?_
  split_ifs
  · exact measurableSet_isVacantGeodesic u v
  · exact MeasurableSet.empty

theorem vacantContainsRayThrough_iff_forall_sphere (π : Measure Line3) (w : Tree3) :
    vacantContainsRayThrough π w ↔
      ∀ N ≥ tree3.dist root3 w, ∃ u ∈ isTree_tree3.sphereFinset root3 N,
        isTree_tree3.IsAncestor root3 w u ∧ isVacantGeodesic π root3 u := by
  set d₀ := tree3.dist root3 w
  constructor
  · rintro ⟨ξ, hξ_vac, n₀, hn₀⟩ N hN
    have hn₀_eq : n₀ = d₀ := by
      have h := ξ.vertexLength_apply n₀
      rw [hn₀] at h
      exact h.symm
    refine ⟨ξ N, (isTree_tree3.mem_sphereFinset_iff).mpr ?_, ?_, ?_⟩
    · exact ξ.vertexLength_apply N
    · rw [← hn₀, hn₀_eq]
      exact ξ.isAncestor_apply_of_le hN
    · rw [isVacantGeodesic_iff_forall_mem]
      intro z hz
      have hz_d : tree3.dist root3 z ≤ N := by
        have hsum := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hz
        have hN_d := ξ.vertexLength_apply N
        simp only [SimpleGraph.vertexLength_def] at hN_d
        omega
      have hz_eq : z = ξ (tree3.dist root3 z) := by
        have hanc : isTree_tree3.IsAncestor root3 z (ξ N) := hz
        exact ξ.eq_of_isAncestor_apply hanc
      rw [hz_eq]
      exact hξ_vac _
  · intro hall
    classical
    let GoodVert (k : ℕ) : Finset Tree3 :=
      (isTree_tree3.sphereFinset root3 (d₀ + k)).filter
        (fun u ↦ isTree_tree3.IsAncestor root3 w u ∧ isVacantGeodesic π root3 u)
    have hGood_ne : ∀ k : ℕ, (GoodVert k).Nonempty := by
      intro k
      obtain ⟨u, hu, hanc, hvac⟩ := hall (d₀ + k) (Nat.le_add_right d₀ k)
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hanc, hvac⟩⟩
    let par : Tree3 → Tree3 := isTree_tree3.treeParent root3
    have hpar_maps : ∀ k : ℕ, ∀ u ∈ GoodVert (k + 1), par u ∈ GoodVert k := by
      intro k u hu
      simp only [GoodVert, Finset.mem_filter, isTree_tree3.mem_sphereFinset_iff,
        SimpleGraph.vertexLength_def] at hu ⊢
      obtain ⟨hu_d, hanc, hvac⟩ := hu
      have hu_ne : u ≠ root3 := fun h ↦ by rw [h, SimpleGraph.dist_self] at hu_d; omega
      have hchild := isTree_tree3.isChild_treeParent hu_ne
      have hpu_d : tree3.dist root3 (par u) = d₀ + k := by
        have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hchild).2
        exact Nat.succ.inj (h1.symm.trans hu_d)
      have hanc' : isTree_tree3.IsAncestor root3 w (par u) := by
        have hup := isTree_tree3.uniquePath_append_of_mem_support hchild.2
        have hstep : isTree_tree3.uniquePath (isTree_tree3.treeParent root3 u) u =
            Walk.cons hchild.adj Walk.nil :=
          (isTree_tree3.uniquePath_eq_of_isPath
            (Walk.IsPath.cons Walk.IsPath.nil (by
              simp only [Walk.support_nil, List.mem_singleton]
              exact hchild.adj.ne))).symm
        have hw_mem : w ∈ (isTree_tree3.uniquePath root3 u).support := hanc
        rw [← hup, hstep, Walk.support_append] at hw_mem
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
          List.mem_singleton] at hw_mem
        rcases hw_mem with hw1 | rfl
        · exact hw1
        · exfalso
          omega
      have hvac' : isVacantGeodesic π root3 (par u) := by
        rw [isVacantGeodesic_iff_forall_mem] at hvac ⊢
        intro z hz
        apply hvac z
        rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq] at hz ⊢
        have hadj1 : tree3.dist (par u) u = 1 := tree3.dist_eq_one_iff_adj.mpr hchild.adj
        have htri_z : tree3.dist z u ≤ tree3.dist z (par u) + tree3.dist (par u) u :=
          isTree_tree3.connected.dist_triangle
        have htri_r : tree3.dist root3 u ≤ tree3.dist root3 z + tree3.dist z u :=
          isTree_tree3.connected.dist_triangle
        omega
      exact ⟨hpu_d, hanc', hvac'⟩
    have hpar_iter : ∀ (k m : ℕ), ∀ q ∈ GoodVert (k + m), par^[m] q ∈ GoodVert k := by
      intro k m
      induction m generalizing k with
      | zero => intro q hq; simpa using hq
      | succ m ih =>
        intro q hq
        rw [Function.iterate_succ_apply']
        exact hpar_maps k _ (ih (k + 1) q ((Nat.add_right_comm k m 1).symm ▸ hq))
    let InfRay : ℕ → Tree3 → Prop := fun k u ↦
      u ∈ GoodVert k ∧ ∀ m : ℕ, ∃ q ∈ GoodVert (k + m), par^[m] q = u
    have hInf0 : ∃ u₀, InfRay 0 u₀ := by
      let choice_m : ℕ → GoodVert 0 := fun m ↦
        have h0_mem : (hGood_ne m).choose ∈ GoodVert (0 + m) := by
          rw [Nat.zero_add]; exact (hGood_ne m).choose_spec
        ⟨par^[m] (hGood_ne m).choose, hpar_iter 0 m _ h0_mem⟩
      obtain ⟨u₀, hu₀_inf⟩ := Finite.exists_infinite_fiber choice_m
      refine ⟨u₀.1, u₀.2, fun m ↦ ?_⟩
      rw [Nat.zero_add]
      obtain ⟨r, hr_mem, hrm⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp hu₀_inf) m
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm.le
      refine ⟨par^[d] (hGood_ne (m + d)).choose,
        hpar_iter m d (hGood_ne (m + d)).choose (hGood_ne (m + d)).choose_spec, ?_⟩
      rw [← Function.iterate_add_apply]
      exact congrArg Subtype.val hr_mem
    have hInf_step : ∀ k u, InfRay k u → ∃ v, InfRay (k + 1) v ∧ par v = u := by
      intro k u ⟨_, hu_inf⟩
      let candFin : Finset Tree3 := (GoodVert (k + 1)).filter (fun v ↦ par v = u)
      let choice_m : ℕ → candFin := fun m ↦
        let q := (hu_inf (m + 1)).choose
        have hq_mem : q ∈ GoodVert (k + (m + 1)) := (hu_inf (m + 1)).choose_spec.1
        have hq_eq : par^[m + 1] q = u := (hu_inf (m + 1)).choose_spec.2
        have hq'_mem : par^[m] q ∈ GoodVert (k + 1) := by
          have h1 : k + (m + 1) = (k + 1) + m := by omega
          exact hpar_iter (k + 1) m q (h1 ▸ hq_mem)
        have hq'_step : par (par^[m] q) = u := by
          rw [← Function.iterate_succ_apply' par m q]
          exact hq_eq
        ⟨par^[m] q, Finset.mem_filter.mpr ⟨hq'_mem, hq'_step⟩⟩
      obtain ⟨v₀, hv₀_inf⟩ := Finite.exists_infinite_fiber choice_m
      refine ⟨v₀.1, ⟨(Finset.mem_filter.mp v₀.2).1, fun m ↦ ?_⟩,
        (Finset.mem_filter.mp v₀.2).2⟩
      obtain ⟨r, hr_mem, hrm⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp hv₀_inf) m
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm.le
      let q := (hu_inf (m + d + 1)).choose
      have hq_mem : q ∈ GoodVert (k + (m + d + 1)) := (hu_inf (m + d + 1)).choose_spec.1
      have h1 : k + (m + d + 1) = (k + 1 + m) + d := by omega
      refine ⟨par^[d] q, hpar_iter (k + 1 + m) d q (h1 ▸ hq_mem), ?_⟩
      rw [← Function.iterate_add_apply]
      exact congrArg Subtype.val hr_mem
    let uPair : ∀ k : ℕ, {u : Tree3 // InfRay k u} := fun k ↦
      Nat.rec (motive := fun n ↦ {u : Tree3 // InfRay n u})
        ⟨hInf0.choose, hInf0.choose_spec⟩
        (fun n prev ↦
          let h := hInf_step n prev.1 prev.2
          ⟨h.choose, h.choose_spec.1⟩) k
    let u : ℕ → Tree3 := fun k ↦ (uPair k).1
    have hu_inf : ∀ k, InfRay k (u k) := fun k ↦ (uPair k).2
    have hu_step : ∀ k, par (u (k + 1)) = u k := fun k ↦
      (hInf_step k (uPair k).1 (uPair k).2).choose_spec.2
    have hu0_eq : u 0 = w := by
      have hp0 := (hu_inf 0).1
      simp only [GoodVert, Finset.mem_filter, isTree_tree3.mem_sphereFinset_iff,
        SimpleGraph.vertexLength_def] at hp0
      have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hp0.2.1
      by_contra h
      have := isTree_tree3.connected.pos_dist_of_ne (Ne.symm h)
      omega
    have hu_child : ∀ k : ℕ, isTree_tree3.IsChild root3 (u k) (u (k + 1)) := by
      intro k
      have hu_d : tree3.dist root3 (u (k + 1)) = d₀ + (k + 1) := by
        have hp := (hu_inf (k + 1)).1
        simp only [GoodVert, Finset.mem_filter, isTree_tree3.mem_sphereFinset_iff,
          SimpleGraph.vertexLength_def] at hp
        exact hp.1
      have hu_ne : u (k + 1) ≠ root3 := fun h ↦ by rw [h, SimpleGraph.dist_self] at hu_d; omega
      exact hu_step k ▸ isTree_tree3.isChild_treeParent hu_ne
    let p₀ := isTree_tree3.uniquePath root3 w
    have hp₀_len : p₀.length = d₀ := isTree_tree3.uniquePath_length_eq_dist root3 w
    have hp₀_end : p₀.getVert d₀ = w := hp₀_len ▸ p₀.getVert_length
    have hp₀_dist_le : ∀ (a b : ℕ), a ≤ b → b ≤ d₀ →
        tree3.dist (p₀.getVert a) (p₀.getVert b) ≤ b - a := by
      intro a b hab hb
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction r with
      | zero => simp only [Nat.add_zero, SimpleGraph.dist_self, Nat.zero_le]
      | succ r ihr =>
        have hadd : a + (r + 1) = a + r + 1 := by omega
        rw [hadd]
        have hadj1 : tree3.dist (p₀.getVert (a + r)) (p₀.getVert (a + r + 1)) = 1 :=
          tree3.dist_eq_one_iff_adj.mpr (p₀.adj_getVert_succ (by omega))
        have t := isTree_tree3.connected.dist_triangle
          (u := p₀.getVert a) (v := p₀.getVert (a + r)) (w := p₀.getVert (a + r + 1))
        have := ihr (by omega)
        have hsub : a + r + 1 - a = (a + r - a) + 1 := by omega
        omega
    have hlen_f : ∀ n : ℕ, tree3.dist root3 (if n ≤ d₀ then p₀.getVert n else u (n - d₀)) = n := by
      intro n
      by_cases hn : n ≤ d₀
      · simp only [hn, ↓reduceIte]
        have hmem := p₀.getVert_mem_support n
        have hsum := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem
        have hle1 : tree3.dist root3 (p₀.getVert n) ≤ n := by
          have h := hp₀_dist_le 0 n (Nat.zero_le n) hn
          rw [p₀.getVert_zero] at h
          exact h
        have hle2 : tree3.dist (p₀.getVert n) w ≤ d₀ - n := by
          have h := hp₀_dist_le n d₀ hn le_rfl
          rw [hp₀_end] at h
          exact h
        omega
      · simp only [hn, ↓reduceIte]
        have hp := (hu_inf (n - d₀)).1
        simp only [GoodVert, Finset.mem_filter, isTree_tree3.mem_sphereFinset_iff,
          SimpleGraph.vertexLength_def] at hp
        omega
    let ξ : Boundary3 :=
      { toFun := fun n ↦ if n ≤ d₀ then p₀.getVert n else u (n - d₀)
        zero_eq := by
          simp only [Nat.zero_le, ↓reduceIte]
          exact p₀.getVert_zero
        adj := fun n ↦ by
          by_cases hn : n + 1 ≤ d₀
          · have hn0 : n ≤ d₀ := by omega
            simp only [hn0, ↓reduceIte, hn]
            exact p₀.adj_getVert_succ (by omega)
          · by_cases hnd : n = d₀
            · have hnot : ¬ d₀ + 1 ≤ d₀ := by omega
              simp only [hnd, le_rfl, ↓reduceIte, hnot, hp₀_end, Nat.add_sub_cancel_left]
              rw [← hu0_eq]
              exact (hu_child 0).adj
            · have hn1 : ¬ n ≤ d₀ := by omega
              have hsub : n + 1 - d₀ = (n - d₀) + 1 := by omega
              simp only [hn1, ↓reduceIte, hn, hsub]
              exact (hu_child (n - d₀)).adj
        injective := fun a b hab ↦ by
          have := congrArg (tree3.dist root3) hab
          rwa [hlen_f a, hlen_f b] at this }
    refine ⟨ξ, fun n ↦ ?_, d₀, ?_⟩
    · by_cases hn : n ≤ d₀
      · simp only [ξ, hn, ↓reduceIte]
        have hp0 := (hu_inf 0).1
        simp only [GoodVert, Finset.mem_filter] at hp0
        have hw_vac := isVacantGeodesic_iff_forall_mem.mp hp0.2.2
        rw [hu0_eq] at hw_vac
        exact hw_vac _ (p₀.getVert_mem_support n)
      · simp only [ξ, hn, ↓reduceIte]
        have hp := (hu_inf (n - d₀)).1
        simp only [GoodVert, Finset.mem_filter] at hp
        exact (isVacantGeodesic_iff_forall_mem.mp hp.2.2) _ (SimpleGraph.Walk.end_mem_support _)
    · simp only [ξ, le_rfl, ↓reduceIte, hp₀_end]

theorem measurableSet_vacantContainsRayThrough (w : Tree3) :
    MeasurableSet {π : Measure Line3 | vacantContainsRayThrough π w} := by
  classical
  have heq : {π : Measure Line3 | vacantContainsRayThrough π w} =
      ⋂ N : ℕ, ⋂ (_ : tree3.dist root3 w ≤ N),
        ⋃ u ∈ isTree_tree3.sphereFinset root3 N,
          if isTree_tree3.IsAncestor root3 w u then {π | isVacantGeodesic π root3 u} else ∅ := by
    ext π
    simp only [Set.mem_ofPred_eq, vacantContainsRayThrough_iff_forall_sphere, Set.mem_iInter,
      Set.mem_iUnion, exists_prop]
    refine forall_congr' fun N ↦ forall_congr' fun _ ↦ exists_congr fun u ↦
      and_congr_right fun _ ↦ ?_
    split_ifs with hanc
    · simp only [hanc, true_and, Set.mem_ofPred_eq]
    · simp only [hanc, false_and, Set.mem_empty_iff_false]
  rw [heq]
  refine MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun _ ↦ ?_
  refine Finset.measurableSet_biUnion _ fun u _ ↦ ?_
  split_ifs
  · exact measurableSet_isVacantGeodesic root3 u
  · exact MeasurableSet.empty

end VacantEvents

/-! ### 3. Automorphism Invariance and Ball Intersection Decay -/

section InvarianceAndDecay

/-- Automorphism invariance of the Poisson line process: $\phi_* \Pi \stackrel{d}{=} \Pi$ for every
graph automorphism $\phi : \mathbb{T} \simeq_g \mathbb{T}$. -/
theorem map_autLine_linePoissonLaw (α : ℝ) (φ : tree3 ≃g tree3) :
    (linePoissonLaw α).map (Measure.map (autLine φ)) = linePoissonLaw α := by
  have hprm := (isPoissonRandomMeasure_linePoissonLaw α).map (measurable_autLine φ)
  have hint : Measure.map (autLine φ) (lineProcessIntensity α) = lineProcessIntensity α := by
    rw [lineProcessIntensity, Measure.map_smul _ (measurable_autLine φ).aemeasurable,
      isInvariant_lineMeasure φ]
  rw [hint] at hprm
  exact ((hprm.identDistrib (isPoissonRandomMeasure_linePoissonLaw α)).map_eq).trans Measure.map_id

/-- Automorphism invariance of `vacantContainsRayThrough` across children of the root. -/
theorem prob_vacantContainsRayThrough_eq_of_isChild (α : ℝ) {w₁ w₂ : Tree3}
    (hw₁ : isTree_tree3.IsChild root3 root3 w₁) (hw₂ : isTree_tree3.IsChild root3 root3 w₂) :
    linePoissonLaw α {π | vacantContainsRayThrough π w₁} =
      linePoissonLaw α {π | vacantContainsRayThrough π w₂} := by
  have hd : tree3.dist root3 w₁ = tree3.dist root3 w₂ := by
    have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₁).2
    have h2 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₂).2
    rw [h1, h2]
  obtain ⟨φ, hφr, hφw⟩ := exists_aut_pair_of_dist_eq hd
  have hpre : (Measure.map (autLine φ)) ⁻¹' {π | vacantContainsRayThrough π w₂} =
      {π | vacantContainsRayThrough π w₁} := by
    ext π
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, vacantContainsRayThrough]
    constructor
    · rintro ⟨ξ, hξ_vac, n, hn⟩
      let ξ' : Boundary3 :=
        { toFun := fun k ↦ φ.symm (ξ k)
          zero_eq := by rw [ξ.zero_eq]; exact φ.symm_apply_eq.mpr hφr.symm
          adj := fun k ↦ φ.symm.map_rel_iff.mpr (ξ.adj k)
          injective := φ.symm.injective.comp ξ.injective }
      refine ⟨ξ', fun k ↦ ?_, n, ?_⟩
      · have hk := hξ_vac k
        rw [mem_vacantSet_iff, Measure.map_apply (measurable_autLine φ)
          (isClopen_linePasses _).isOpen.measurableSet] at hk
        have hpre_lp : autLine φ ⁻¹' linePasses (ξ k) = linePasses (φ.symm (ξ k)) := by
          ext ℓ
          simp only [Set.mem_preimage, mem_linePasses_iff, autLine_lineVerts]
          constructor
          · rintro ⟨x, hxℓ, hφx⟩
            rw [← hφx, φ.symm_apply_apply]
            exact hxℓ
          · intro h
            exact ⟨φ.symm (ξ k), h, φ.apply_symm_apply (ξ k)⟩
        rwa [hpre_lp] at hk
      · dsimp only [ξ']
        rw [hn]; exact φ.symm_apply_eq.mpr hφw.symm
    · rintro ⟨ξ, hξ_vac, n, hn⟩
      let ξ' : Boundary3 :=
        { toFun := fun k ↦ φ (ξ k)
          zero_eq := by rw [ξ.zero_eq, hφr]
          adj := fun k ↦ φ.map_rel_iff.mpr (ξ.adj k)
          injective := φ.injective.comp ξ.injective }
      refine ⟨ξ', fun k ↦ ?_, n, ?_⟩
      · rw [mem_vacantSet_iff, Measure.map_apply (measurable_autLine φ)
          (isClopen_linePasses _).isOpen.measurableSet]
        have hpre_lp : autLine φ ⁻¹' linePasses (φ (ξ k)) = linePasses (ξ k) := by
          ext ℓ
          simp only [Set.mem_preimage, mem_linePasses_iff, autLine_lineVerts]
          constructor
          · rintro ⟨x, hxℓ, hφx⟩
            exact (φ.injective hφx) ▸ hxℓ
          · intro h
            exact ⟨ξ k, h, rfl⟩
        rw [hpre_lp]
        exact hξ_vac k
      · dsimp only [ξ']
        rw [hn, hφw]
  have hmap_meas : Measurable (fun π : Measure Line3 ↦ Measure.map (autLine φ) π) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa only [Measure.map_apply (measurable_autLine φ) hs] using
        Measure.measurable_coe ((measurable_autLine φ) hs)
  rw [← hpre, ← Measure.map_apply_of_aemeasurable hmap_meas.aemeasurable,
    map_autLine_linePoissonLaw]
  exact measurableSet_vacantContainsRayThrough w₂

/-- Upper bound on the measure of lines hitting both $B_R(x)$ and $B_R(y)$ when
$d(x, y) > 2R$: $\mu(\langle B_R(x) \rangle \cap \langle B_R(y) \rangle) \le
|B_R(x)| \cdot |B_R(y)| \cdot 2^{-(d(x, y) - 2R)}$. -/
theorem lineMeasure_ballFinset_inter_le {x y : Tree3} {R : ℕ}
    (hsep : 2 * R < tree3.dist x y) :
    lineMeasure (lineHitsSet (isTree_tree3.ballFinset x R : Set Tree3) ∩
      lineHitsSet (isTree_tree3.ballFinset y R : Set Tree3)) ≤
      ENNReal.ofReal (((isTree_tree3.ballFinset x R).card : ℝ) *
        ((isTree_tree3.ballFinset y R).card : ℝ) *
        (2 : ℝ) ^ (-((tree3.dist x y - 2 * R : ℕ) : ℝ))) := by
  have hsub : lineHitsSet (isTree_tree3.ballFinset x R : Set Tree3) ∩
      lineHitsSet (isTree_tree3.ballFinset y R : Set Tree3) ⊆
      ⋃ u ∈ isTree_tree3.ballFinset x R, ⋃ v ∈ isTree_tree3.ballFinset y R,
        linePassesBoth u v := by
    intro ℓ ⟨hx, hy⟩
    simp only [mem_lineHitsSet_iff] at hx hy
    obtain ⟨u, hu_ℓ, hu_mem⟩ := hx
    obtain ⟨v, hv_ℓ, hv_mem⟩ := hy
    simp only [Set.mem_iUnion, exists_prop, mem_linePassesBoth_iff]
    exact ⟨u, hu_mem, v, hv_mem, hu_ℓ, hv_ℓ⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ u ∈ isTree_tree3.ballFinset x R,
      lineMeasure (⋃ v ∈ isTree_tree3.ballFinset y R, linePassesBoth u v) ≤
        ENNReal.ofReal (((isTree_tree3.ballFinset y R).card : ℝ) *
          (2 : ℝ) ^ (-((tree3.dist x y - 2 * R : ℕ) : ℝ))) := by
    intro u hu
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hu_d : tree3.dist x u ≤ R := (isTree_tree3.mem_ballFinset_iff).mp hu
    have hterm_v : ∀ v ∈ isTree_tree3.ballFinset y R,
        lineMeasure (linePassesBoth u v) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-((tree3.dist x y - 2 * R : ℕ) : ℝ))) := by
      intro v hv
      have hv_d : tree3.dist v y ≤ R := by
        rw [SimpleGraph.dist_comm (G := tree3)]
        exact (isTree_tree3.mem_ballFinset_iff).mp hv
      have htri : tree3.dist x y ≤ tree3.dist x u + tree3.dist u v + tree3.dist v y := by
        have t1 : tree3.dist x y ≤ tree3.dist x u + tree3.dist u y :=
          isTree_tree3.connected.dist_triangle
        have t2 : tree3.dist u y ≤ tree3.dist u v + tree3.dist v y :=
          isTree_tree3.connected.dist_triangle
        omega
      have huv_ne : u ≠ v := fun h ↦ by
        rw [h] at hu_d
        rw [h, SimpleGraph.dist_self] at htri
        omega
      rw [lineMeasure_linePassesBoth huv_ne]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hle_nat : tree3.dist x y - 2 * R ≤ tree3.dist u v := by omega
      have hle_real : ((tree3.dist x y - 2 * R : ℕ) : ℝ) ≤ (tree3.dist u v : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    refine (Finset.sum_le_sum hterm_v).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end InvarianceAndDecay

/-! ### 4. Finite-Ball Discretization and Harris–FKG Correlation Inequality -/

section HarrisFKG

/-- Subtype of nonempty subsets of the finite ball $[\mathbb{T}, \varnothing]_N$. -/
abbrev BallNonemptySubset (N : ℕ) :=
  {S : Finset Tree3 // S ⊆ isTree_tree3.ballFinset root3 N ∧ S.Nonempty}

private lemma finite_ballNonemptySubset (N : ℕ) : Finite (BallNonemptySubset N) := by
  let f : BallNonemptySubset N → Set (isTree_tree3.ballFinset root3 N) :=
    fun S ↦ {x | x.1 ∈ S.1}
  refine Finite.of_injective f fun S₁ S₂ h ↦ Subtype.ext (Finset.ext fun x ↦ ?_)
  constructor
  · intro hx
    have hxB : x ∈ isTree_tree3.ballFinset root3 N := S₁.2.1 hx
    have hmem : (⟨x, hxB⟩ : isTree_tree3.ballFinset root3 N) ∈ f S₁ := hx
    rw [h] at hmem
    exact hmem
  · intro hx
    have hxB : x ∈ isTree_tree3.ballFinset root3 N := S₂.2.1 hx
    have hmem : (⟨x, hxB⟩ : isTree_tree3.ballFinset root3 N) ∈ f S₂ := hx
    rw [← h] at hmem
    exact hmem

private lemma measurable_decide_eq_zero :
    Measurable (fun x : ℝ≥0∞ ↦ decide (x = 0)) := by
  intro s _
  have hcases : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · exact Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun b ↦ by cases b <;> assumption)))
    · refine Or.inr (Or.inl (Set.ext fun b ↦ ?_))
      cases b <;> simp [ht, hf]
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun b ↦ ?_)))
      cases b <;> simp [ht, hf]
    · refine Or.inl (Set.eq_empty_of_forall_notMem fun b ↦ ?_)
      cases b <;> simp [ht, hf]
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · have hpre : (fun x : ℝ≥0∞ ↦ decide (x = 0)) ⁻¹' {true} = {0} := by
      ext x; simp
    rw [hpre]
    exact measurableSet_singleton 0
  · have hpre : (fun x : ℝ≥0∞ ↦ decide (x = 0)) ⁻¹' {false} = ({0} : Set ℝ≥0∞)ᶜ := by
      ext x; simp
    rw [hpre]
    exact (measurableSet_singleton 0).compl
  · simp only [Set.preimage_univ, MeasurableSet.univ]

/-- Elementary atom on `Line3` consisting of lines whose intersection with the finite ball
$[\mathbb{T}, \varnothing]_N$ is `S.1`. -/
def ballTraceAtom (N : ℕ) (S : BallNonemptySubset N) : Set Line3 :=
  {ℓ : Line3 | ∀ x ∈ isTree_tree3.ballFinset root3 N, x ∈ lineVerts ℓ ↔ x ∈ S.1}

theorem measurableSet_ballTraceAtom (N : ℕ) (S : BallNonemptySubset N) :
    MeasurableSet (ballTraceAtom N S) := by
  have heq : ballTraceAtom N S =
      ⋂ x ∈ isTree_tree3.ballFinset root3 N,
        if x ∈ S.1 then linePasses x else (linePasses x)ᶜ := by
    ext ℓ
    simp only [ballTraceAtom, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall₂_congr fun x _ ↦ ?_
    split_ifs with hx <;> simp [hx]
  rw [heq]
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun x _ ↦ ?_
  split_ifs
  · exact (isClopen_linePasses x).isOpen.measurableSet
  · exact (isClopen_linePasses x).isOpen.measurableSet.compl

theorem pairwise_disjoint_ballTraceAtom (N : ℕ) :
    Pairwise (Function.onFun Disjoint (ballTraceAtom N)) := by
  intro S₁ S₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ℓ h1 h2
  apply hne
  ext x
  constructor
  · intro hx
    have hxB : x ∈ isTree_tree3.ballFinset root3 N := S₁.2.1 hx
    exact (h2 x hxB).mp ((h1 x hxB).mpr hx)
  · intro hx
    have hxB : x ∈ isTree_tree3.ballFinset root3 N := S₂.2.1 hx
    exact (h1 x hxB).mp ((h2 x hxB).mpr hx)

theorem mem_vacantSet_iff_forall_ballTraceAtom {π : Measure Line3} {N : ℕ} {x : Tree3}
    (hxB : x ∈ isTree_tree3.ballFinset root3 N) :
    x ∈ vacantSet π ↔
      ∀ S : BallNonemptySubset N, x ∈ S.1 → π (ballTraceAtom N S) = 0 := by
  classical
  have := finite_ballNonemptySubset N
  have hfin : {S : BallNonemptySubset N | x ∈ S.1}.Finite := Set.toFinite _
  have hunion : linePasses x =
      ⋃ S ∈ {S : BallNonemptySubset N | x ∈ S.1}, ballTraceAtom N S := by
    ext ℓ
    simp only [mem_linePasses_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro hxℓ
      let S₀ : Finset Tree3 :=
        (isTree_tree3.ballFinset root3 N).filter (fun z ↦ z ∈ lineVerts ℓ)
      have hx_S₀ : x ∈ S₀ := Finset.mem_filter.mpr ⟨hxB, hxℓ⟩
      refine ⟨⟨S₀, Finset.filter_subset _ _, ⟨x, hx_S₀⟩⟩, hx_S₀, fun z hz ↦ ?_⟩
      exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨hz, h⟩, fun h ↦ (Finset.mem_filter.mp h).2⟩
    · rintro ⟨S, hxS, hℓ⟩
      exact (hℓ x hxB).mpr hxS
  rw [mem_vacantSet_iff, hunion, measure_biUnion_null_iff hfin.countable]
  rfl

/-- Boolean configuration map sending a line point process `π` to the indicators of whether
each elementary ball trace atom `ballTraceAtom N S` is empty (`π (ballTraceAtom N S) = 0`). -/
noncomputable def ballAtomEmptyConfig (N : ℕ) (π : Measure Line3)
    (S : BallNonemptySubset N) : Bool :=
  decide (π (ballTraceAtom N S) = 0)

theorem measurable_ballAtomEmptyConfig (N : ℕ) : Measurable (ballAtomEmptyConfig N) := by
  refine measurable_pi_iff.mpr fun S ↦ ?_
  have hm : Measurable (fun π : Measure Line3 ↦ π (ballTraceAtom N S)) :=
    Measure.measurable_coe (measurableSet_ballTraceAtom N S)
  exact measurable_decide_eq_zero.comp hm

/-- Marginal Bernoulli success probability that `ballTraceAtom N S` is empty under
`linePoissonLaw α`. -/
noncomputable def ballAtomEmptyProb (α : ℝ) (N : ℕ) (S : BallNonemptySubset N) : unitInterval :=
  ⟨((linePoissonLaw α).map (fun π ↦ ballAtomEmptyConfig N π S)).real {true},
    measureReal_nonneg,
    by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one (μ := (linePoissonLaw α).map
          (fun π ↦ ballAtomEmptyConfig N π S)) (s := {true}))⟩

theorem map_ballAtomEmptyConfig_linePoissonLaw (α : ℝ) (N : ℕ) :
    (linePoissonLaw α).map (ballAtomEmptyConfig N) =
      bernoulliProdMeasure (ballAtomEmptyProb α N) := by
  have hm : ∀ S : BallNonemptySubset N, Measurable (fun π ↦ ballAtomEmptyConfig N π S) := fun S ↦
    measurable_decide_eq_zero.comp (Measure.measurable_coe (measurableSet_ballTraceAtom N S))
  have hind_eval := (isPoissonRandomMeasure_linePoissonLaw α).iIndepFun_eval
    (measurableSet_ballTraceAtom N) (pairwise_disjoint_ballTraceAtom N)
  have hind : iIndepFun (fun S π ↦ ballAtomEmptyConfig N π S) (linePoissonLaw α) :=
    hind_eval.comp (fun _ x ↦ decide (x = 0)) (fun _ ↦ measurable_decide_eq_zero)
  rw [hind.map_fun_eq_infinitePi_map hm, bernoulliProdMeasure_def]
  congr 1
  funext S
  have hprob : IsProbabilityMeasure
      ((linePoissonLaw α).map (fun π ↦ ballAtomEmptyConfig N π S)) :=
    ⟨by rw [Measure.map_apply (hm S) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine eq_bernoulliMeasure (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
    (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
  · have huniv : s = Set.univ := by
      ext b; cases b <;> simp [ht, hf]
    rw [huniv, measure_univ]
  · have hs_eq : s = {true} := by
      ext b; cases b <;> simp [ht, hf]
    rw [hs_eq]
    simp only [ballAtomEmptyProb, measureReal_def, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
    exact (ENNReal.ofReal_toReal (measure_ne_top
      ((linePoissonLaw α).map (fun π ↦ ballAtomEmptyConfig N π S)) {true})).symm
  · have hs_eq : s = {false} := by
      ext b; cases b <;> simp [ht, hf]
    rw [hs_eq]
    have hcompl : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton true),
      ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    simp only [ballAtomEmptyProb, measureReal_def]
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have hemp : s = ∅ := by
      ext b; cases b <;> simp [ht, hf]
    rw [hemp, measure_empty]

/-- **Harris–FKG inequality on finite balls**: any two monotone properties of the vacant
configuration on $[\mathbb{T}, \varnothing]_N$ are positively correlated under
`linePoissonLaw α`. -/
theorem linePoissonLaw_real_mul_le_inter_of_monotone_ball (α : ℝ) (N : ℕ)
    {P₁ P₂ : (isTree_tree3.ballFinset root3 N → Bool) → Prop}
    (hP₁ : Monotone P₁) (hP₂ : Monotone P₂) :
    (linePoissonLaw α).real
        {π | P₁ (fun x ↦ @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _))} *
      (linePoissonLaw α).real
        {π | P₂ (fun x ↦ @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _))} ≤
      (linePoissonLaw α).real
        ({π | P₁ (fun x ↦ @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _))} ∩
          {π | P₂ (fun x ↦ @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _))}) := by
  classical
  have := finite_ballNonemptySubset N
  let proj : (BallNonemptySubset N → Bool) → (isTree_tree3.ballFinset root3 N → Bool) :=
    fun b x ↦ decide (∀ S : BallNonemptySubset N, x.1 ∈ S.1 → b S = true)
  have hproj_mono : Monotone proj := by
    intro b₁ b₂ hle x
    simp only [proj, decide_eq_true_eq, Bool.le_iff_imp]
    intro h S hxS
    have h1 := h S hxS
    have h2 := hle S
    have htf : ¬ (true ≤ false) := by decide
    cases hb1 : b₁ S <;> cases hb2 : b₂ S <;> simp_all
  let U₁ : Set (BallNonemptySubset N → Bool) := {b | P₁ (proj b)}
  let U₂ : Set (BallNonemptySubset N → Bool) := {b | P₂ (proj b)}
  have hU₁_up : IsUpperSet U₁ := fun b₁ b₂ hle hb₁ ↦ hP₁ (hproj_mono hle) hb₁
  have hU₂_up : IsUpperSet U₂ := fun b₁ b₂ hle hb₂ ↦ hP₂ (hproj_mono hle) hb₂
  have hmU₁ : MeasurableSet U₁ := (Set.toFinite U₁).measurableSet
  have hmU₂ : MeasurableSet U₂ := (Set.toFinite U₂).measurableSet
  have hproj_eq : ∀ π : Measure Line3,
      proj (ballAtomEmptyConfig N π) = (fun x : isTree_tree3.ballFinset root3 N ↦
        @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _)) := by
    intro π
    ext x
    simp only [proj, ballAtomEmptyConfig, decide_eq_true_eq]
    rw [decide_eq_decide]
    exact (mem_vacantSet_iff_forall_ballTraceAtom x.2).symm
  have hpre₁ : {π | P₁ (fun x ↦ @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _))} =
      ballAtomEmptyConfig N ⁻¹' U₁ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, U₁]
    rw [hproj_eq π]
  have hpre₂ : {π | P₂ (fun x ↦ @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _))} =
      ballAtomEmptyConfig N ⁻¹' U₂ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, U₂]
    rw [hproj_eq π]
  rw [hpre₁, hpre₂, ← Set.preimage_inter,
    ← map_measureReal_apply (measurable_ballAtomEmptyConfig N) hmU₁,
    ← map_measureReal_apply (measurable_ballAtomEmptyConfig N) hmU₂,
    ← map_measureReal_apply (measurable_ballAtomEmptyConfig N) (hmU₁.inter hmU₂),
    map_ballAtomEmptyConfig_linePoissonLaw]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _ hU₁_up hU₂_up hmU₁ hmU₂

end HarrisFKG

end Papers.arxiv_2310_09286
