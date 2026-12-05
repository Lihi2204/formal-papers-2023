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

public import Papers.arxiv_2310_09286.LineErgodicity
public import PaperLib.Probability.BranchingProcess.Extinction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Percolation Phase Transition for the Vacant Set of Poisson Lines in $\mathbb{T}$

This module formalizes the percolation phase transition for the vacant set
$\mathcal{V}(\Pi) = \mathbb{T} \setminus \bigcup_{\ell \in \Pi} \ell$ of the invariant Poisson
process $\Pi$ of lines on the $3$-regular tree $\mathbb{T}$ with intensity $\alpha\mu$
($\alpha > 0$), corresponding to Theorem 1 (`\label{thm:visibility}`) and Section 2
(`\label{sec:lines}`, lines 265–318) of Guillaume Blanc (`arXiv:2310.09286v1`), under standard
Lean axioms:

- `alphaCrit`, `vacantSphere`, `vacantSphereCount`, `offspringLaw`: critical intensity
  $\alpha_0 = 4 \ln 2$, spherical vacant set $\mathcal{Z}_n$ and count $Z_n$, and
  $\mathrm{Binomial}(2, e^{-\alpha/4})$ offspring law.
- `probReal_vacantSphereCount_eq_zero`: Galton–Watson branching recursion giving
  $\mathbb{P}(Z_{n+1} = 0) = (1 - p^3) + p^3 ((1 - p) + p G_\mu^{\circ n}(0))^3$ with
  $p = e^{-\alpha/4}$.
- `ae_not_vacantContainsHalfLine_of_alphaCrit_le`: almost-sure absence of infinite vacant geodesic
  half-lines for $\alpha \ge \alpha_0$.
- `ae_vacantContainsLine_of_lt_alphaCrit`, `theorem_1_visibility`: almost-sure existence of a
  bi-infinite vacant line for $0 < \alpha < \alpha_0$ and the combined phase transition.

## Main declarations

- `Papers.«arxiv-2310.09286».alphaCrit`: critical intensity $\alpha_0 = 4 \ln 2$.
- `Papers.«arxiv-2310.09286».vacantSphere`, `Papers.«arxiv-2310.09286».vacantSphereCount`:
  vacant sphere $\mathcal{Z}_n$ and count $Z_n$ at radius $n$.
- `Papers.«arxiv-2310.09286».offspringLaw`: $\mathrm{Binomial}(2, e^{-\alpha/4})$ offspring law.
- `Papers.«arxiv-2310.09286».probReal_vacantSphereCount_eq_zero`: exact finite-horizon extinction
  probability $\mathbb{P}(Z_{n+1} = 0)$.
- `Papers.«arxiv-2310.09286».ae_not_vacantContainsHalfLine_of_alphaCrit_le`,
  `Papers.«arxiv-2310.09286».ae_vacantContainsLine_of_lt_alphaCrit`,
  `Papers.«arxiv-2310.09286».theorem_1_visibility`: visibility phase transition on $\mathbb{T}$.

## Source correspondence

- `3_1.tex`, Theorem 1 (`\label{thm:visibility}`, lines 116–122)
  and Section 2 (`\label{sec:lines}`, lines 265–318).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_09286

/-! ### 1. Critical Intensity, Vacant Sphere, and Offspring Distribution -/

section PercolationDefs

/-- Critical intensity parameter $\alpha_0 = 4 \ln 2$ for vacant percolation of Poisson lines on
the $3$-regular tree. -/
noncomputable def alphaCrit : ℝ := 4 * Real.log 2

/-- Definitional unfolding of `alphaCrit`. -/
theorem alphaCrit_def : alphaCrit = 4 * Real.log 2 := rfl

/-- Positivity of the critical intensity $\alpha_0 = 4 \ln 2 > 0$. -/
theorem alphaCrit_pos : 0 < alphaCrit := mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- The spherical vacant set $\mathcal{Z}_n(\pi) = \{x \in \partial[\mathbb{T}, \varnothing]_n :
\varnothing \leftrightarrow x\}$ of vertices at distance $n$ from `root3` connected to `root3` by
a vacant geodesic segment. -/
noncomputable def vacantSphere (π : Measure Line3) (n : ℕ) : Finset Tree3 := by
  classical
  exact (isTree_tree3.sphereFinset root3 n).filter (fun x ↦ isVacantGeodesic π root3 x)

/-- Membership characterization for `vacantSphere`. -/
@[simp, grind =]
theorem mem_vacantSphere_iff {π : Measure Line3} {n : ℕ} {x : Tree3} :
    x ∈ vacantSphere π n ↔ tree3.dist root3 x = n ∧ isVacantGeodesic π root3 x := by
  classical
  simp only [vacantSphere, Finset.mem_filter, isTree_tree3.mem_sphereFinset_iff,
    vertexLength_root3]

/-- The number $Z_n(\pi) = \#\mathcal{Z}_n(\pi)$ of vertices at distance $n$ from `root3`
connected to `root3` within the vacant set. -/
noncomputable def vacantSphereCount (π : Measure Line3) (n : ℕ) : ℕ := (vacantSphere π n).card

/-- Definitional unfolding of `vacantSphereCount`. -/
theorem vacantSphereCount_def (π : Measure Line3) (n : ℕ) :
    vacantSphereCount π n = (vacantSphere π n).card := rfl

/-- The $\mathrm{Binomial}(2, e^{-\alpha/4})$ offspring distribution governing the branching
process $(Z_n)_{n \ge 1}$ under `linePoissonLaw α`. -/
noncomputable def offspringLaw (α : ℝ) : Measure ℕ :=
  ProbabilityTheory.binaryOffspringMeasure ((1 - Real.exp (-α / 4)) ^ 2)
    (2 * Real.exp (-α / 4) * (1 - Real.exp (-α / 4))) ((Real.exp (-α / 4)) ^ 2)

/-- Definitional unfolding of `offspringLaw`. -/
theorem offspringLaw_def (α : ℝ) :
    offspringLaw α = ProbabilityTheory.binaryOffspringMeasure ((1 - Real.exp (-α / 4)) ^ 2)
      (2 * Real.exp (-α / 4) * (1 - Real.exp (-α / 4))) ((Real.exp (-α / 4)) ^ 2) := rfl

private lemma exp_neg_quarter_le_one {α : ℝ} (hα : 0 ≤ α) : Real.exp (-α / 4) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- For $\alpha \ge 0$, `offspringLaw α` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_offspringLaw {α : ℝ} (hα : 0 ≤ α) :
    IsProbabilityMeasure (offspringLaw α) := by
  have hp0 := Real.exp_nonneg (-α / 4); have hp1 := exp_neg_quarter_le_one hα
  exact ProbabilityTheory.isProbabilityMeasure_binaryOffspringMeasure
    (sq_nonneg _) (by positivity) (sq_nonneg _) (by ring)

/-- For $\alpha \ge 0$, `offspringLaw α` is a finite-mean offspring law on $\mathbb{N}$. -/
theorem hasFiniteOffspringMean_offspringLaw {α : ℝ} (hα : 0 ≤ α) :
    HasFiniteOffspringMean (offspringLaw α) := by
  have hp0 := Real.exp_nonneg (-α / 4); have hp1 := exp_neg_quarter_le_one hα
  exact ProbabilityTheory.hasFiniteOffspringMean_binaryOffspringMeasure
    (sq_nonneg _) (by positivity) (sq_nonneg _) (by ring)

/-- For $\alpha \ge 0$, the offspring mean of `offspringLaw α` is $2 e^{-\alpha/4}$. -/
theorem offspringMean_offspringLaw {α : ℝ} (hα : 0 ≤ α) :
    offspringMean (offspringLaw α) = 2 * Real.exp (-α / 4) := by
  have hp0 := Real.exp_nonneg (-α / 4); have hp1 := exp_neg_quarter_le_one hα
  rw [offspringLaw_def, ProbabilityTheory.offspringMean_binaryOffspringMeasure
    (sq_nonneg _) (by positivity) (sq_nonneg _)]
  ring

/-- For $\alpha \ge 0$ and all $s \in \mathbb{R}$, the probability generating function of
`offspringLaw α` is $((1 - e^{-\alpha/4}) + e^{-\alpha/4} s)^2$. -/
theorem pgf_offspringLaw {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    TauCeti.Probability.pgf id (offspringLaw α) s =
      ((1 - Real.exp (-α / 4)) + Real.exp (-α / 4) * s) ^ 2 := by
  have hp0 := Real.exp_nonneg (-α / 4); have hp1 := exp_neg_quarter_le_one hα
  rw [offspringLaw_def, ProbabilityTheory.pgf_binaryOffspringMeasure
    (sq_nonneg _) (by positivity) (sq_nonneg _)]
  ring

end PercolationDefs

/-! ### 2. Child-Pair Hitting Geometry and Measure Helpers -/

section Helpers

private lemma dist_root3_eq_of_mem_sphere {n : ℕ} {x : Tree3}
    (hx : x ∈ isTree_tree3.sphereFinset root3 n) : tree3.dist root3 x = n := by
  simpa only [vertexLength_root3] using (isTree_tree3.mem_sphereFinset_iff).mp hx

private lemma dist_root3_eq_one_of_isChild_root3 {w : Tree3}
    (hw : isTree_tree3.IsChild root3 root3 w) : tree3.dist root3 w = 1 := by
  have h := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw).2
  rw [SimpleGraph.dist_self, zero_add] at h; exact h

private lemma dist_root3_treeParent_add_one {y : Tree3} (hy : y ≠ root3) :
    tree3.dist root3 (isTree_tree3.treeParent root3 y) + 1 = tree3.dist root3 y := by
  simpa only [vertexLength_root3] using isTree_tree3.vertexLength_treeParent_add_one hy

private lemma isVacantGeodesic_treeParent {π : Measure Line3} {y : Tree3} (hy : y ≠ root3)
    (hvac : isVacantGeodesic π root3 y) :
    isVacantGeodesic π root3 (isTree_tree3.treeParent root3 y) := by
  rw [isVacantGeodesic_iff_forall_mem] at hvac ⊢
  intro z hz; apply hvac z
  have hup := isTree_tree3.uniquePath_append_of_mem_support
    (isTree_tree3.treeParent_isAncestor hy)
  rw [← hup, Walk.support_append, List.mem_append]; exact Or.inl hz

private lemma restrict_apply_of_subset {α : Type*} [MeasurableSpace α] (π : Measure α)
    {s t : Set α} (hs : MeasurableSet s) (hst : s ⊆ t) : π.restrict t s = π s := by
  rw [Measure.restrict_apply hs, Set.inter_eq_left.mpr hst]

private lemma setIntegral_finset_biUnion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) {E : ι → Set α}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) (hdisj : (s : Set ι).PairwiseDisjoint E)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x in ⋃ i ∈ s, E i, f x ∂μ = ∑ i ∈ s, ∫ x in E i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext x; simp
    have hdisj_a : Disjoint (E a) (⋃ i ∈ s, E i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hm_s : MeasurableSet (⋃ i ∈ s, E i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    rw [hunion, setIntegral_union hdisj_a hm_s hf.integrableOn hf.integrableOn,
      Finset.sum_insert ha, ih (fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private lemma setIntegral_pow_of_indepFun {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E)
    {X : α → ℕ} (hX : Measurable X) {s : ℝ} (hs : |s| ≤ 1)
    (hind : IndepFun (E.indicator (fun _ ↦ (1 : ℝ))) (fun ω ↦ s ^ X ω) μ) :
    ∫ ω in E, s ^ X ω ∂μ = μ.real E * TauCeti.Probability.pgf X μ s := by
  have hmul := hind.integral_fun_mul_eq_mul_integral
    (aestronglyMeasurable_const.indicator hE)
    (TauCeti.Probability.integrable_pow_of_abs_le_one hX.aemeasurable hs).aestronglyMeasurable
  have hprod : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * s ^ X ω) =
      E.indicator (fun ω ↦ s ^ X ω) := by
    ext ω; by_cases h : ω ∈ E <;> simp [h]
  rw [← integral_indicator hE, ← hprod, hmul, integral_indicator hE,
    setIntegral_const, smul_eq_mul, mul_one, TauCeti.Probability.pgf_def]

private lemma measurable_map_autLine (φ : tree3 ≃g tree3) :
    Measurable (fun π : Measure Line3 ↦ Measure.map (autLine φ) π) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simpa only [Measure.map_apply (measurable_autLine φ) hs] using
      Measure.measurable_coe ((measurable_autLine φ) hs)

private lemma preimage_autLine_linePasses (φ : tree3 ≃g tree3) (x : Tree3) :
    autLine φ ⁻¹' linePasses (φ x) = linePasses x := by
  ext ℓ
  change φ x ∈ lineVerts (autLine φ ℓ) ↔ x ∈ lineVerts ℓ
  rw [autLine_lineVerts]
  exact ⟨fun ⟨u, hu, hφu⟩ ↦ (φ.injective hφu) ▸ hu, fun h ↦ ⟨x, h, rfl⟩⟩

private lemma mem_vacantSet_map_autLine_iff (φ : tree3 ≃g tree3) (π : Measure Line3) (x : Tree3) :
    φ x ∈ vacantSet (Measure.map (autLine φ) π) ↔ x ∈ vacantSet π := by
  rw [mem_vacantSet_iff, mem_vacantSet_iff,
    Measure.map_apply (measurable_autLine φ) (isClopen_linePasses _).isOpen.measurableSet,
    preimage_autLine_linePasses]

private lemma exists_two_children_ne_root3 {y : Tree3} (hy : y ≠ root3) :
    ∃ y₁ y₂ : Tree3, y₁ ≠ y₂ ∧ isTree_tree3.childrenFinset root3 y = {y₁, y₂} :=
  Finset.card_eq_two.mp (card_childrenFinset_ne_root3 hy)

private lemma exists_three_children_root3 :
    ∃ w₁ w₂ w₃ : Tree3, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      isTree_tree3.childrenFinset root3 root3 = {w₁, w₂, w₃} :=
  Finset.card_eq_three.mp card_childrenFinset_root3

private lemma walk_two_children_isPath {x y₁ y₂ : Tree3}
    (hy₁ : y₁ ∈ isTree_tree3.childrenFinset root3 x)
    (hy₂ : y₂ ∈ isTree_tree3.childrenFinset root3 x) (hne : y₁ ≠ y₂) :
    (Walk.cons ((isTree_tree3.mem_childrenFinset_iff).mp hy₁).adj.symm
      (Walk.cons ((isTree_tree3.mem_childrenFinset_iff).mp hy₂).adj Walk.nil)).IsPath := by
  have hc₁ := (isTree_tree3.mem_childrenFinset_iff).mp hy₁
  have hc₂ := (isTree_tree3.mem_childrenFinset_iff).mp hy₂
  simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨by rintro (rfl | rfl) <;> [exact hc₁.ne.symm rfl; exact hne rfl], hc₂.ne⟩

private lemma dist_eq_two_of_mem_childrenFinset {x y₁ y₂ : Tree3}
    (hy₁ : y₁ ∈ isTree_tree3.childrenFinset root3 x)
    (hy₂ : y₂ ∈ isTree_tree3.childrenFinset root3 x) (hne : y₁ ≠ y₂) :
    tree3.dist y₁ y₂ = 2 := by
  rw [← isTree_tree3.uniquePath_length_eq_dist,
    ← isTree_tree3.uniquePath_eq_of_isPath (walk_two_children_isPath hy₁ hy₂ hne)]; rfl

private lemma linePassesBoth_children_subset_linePasses {x y₁ y₂ : Tree3}
    (hy₁ : y₁ ∈ isTree_tree3.childrenFinset root3 x)
    (hy₂ : y₂ ∈ isTree_tree3.childrenFinset root3 x) (hne : y₁ ≠ y₂) :
    linePassesBoth y₁ y₂ ⊆ linePasses x := by
  have hx_supp : x ∈ (isTree_tree3.uniquePath y₁ y₂).support := by
    rw [← isTree_tree3.uniquePath_eq_of_isPath (walk_two_children_isPath hy₁ hy₂ hne)]
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, true_or, or_true]
  exact fun _ ⟨h1, h2⟩ ↦ mem_lineVerts_of_mem_uniquePath h1 h2 hx_supp

private lemma linePasses_subset_treeParent_union_children {y y₁ y₂ : Tree3}
    (hchild_eq : isTree_tree3.childrenFinset root3 y = {y₁, y₂}) :
    linePasses y ⊆ linePasses (isTree_tree3.treeParent root3 y) ∪ linePassesBoth y₁ y₂ := by
  intro ℓ hyℓ
  obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  obtain ⟨m₀, hm₀⟩ := (ha_range ▸ hyℓ : y ∈ Set.range a)
  have hadj_p : tree3.Adj y (a (m₀ + 1)) := by
    rw [← hm₀, ← tree3.dist_eq_one_iff_adj, ha_geo]; omega
  have hadj_m : tree3.Adj y (a (m₀ - 1)) := by
    rw [← hm₀, ← tree3.dist_eq_one_iff_adj, ha_geo]; omega
  have hne_pm : a (m₀ + 1) ≠ a (m₀ - 1) := fun h ↦ by
    have hd := ha_geo (m₀ + 1) (m₀ - 1); rw [h, SimpleGraph.dist_self] at hd; omega
  have hnbr : ∀ u : Tree3, tree3.Adj y u →
      u = isTree_tree3.treeParent root3 y ∨ u = y₁ ∨ u = y₂ := by
    intro u hadj
    rcases (isTree_tree3.adj_iff_isChild_or_isChild (o := root3)).mp hadj with hc | hup
    · right; have hmem := (isTree_tree3.mem_childrenFinset_iff).mpr hc
      rwa [hchild_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    · left; exact (isTree_tree3.isAncestor_treeParent_of_isChild hup).symm
  have hp_mem : a (m₀ + 1) ∈ lineVerts ℓ := ha_range ▸ ⟨m₀ + 1, rfl⟩
  have hm_mem : a (m₀ - 1) ∈ lineVerts ℓ := ha_range ▸ ⟨m₀ - 1, rfl⟩
  rcases hnbr (a (m₀ + 1)) hadj_p with hp | hp | hp <;>
    rcases hnbr (a (m₀ - 1)) hadj_m with hm | hm | hm
  all_goals first | exact Or.inl (hp ▸ hp_mem) | exact Or.inl (hm ▸ hm_mem) |
    exact False.elim (hne_pm (hp.trans hm.symm)) | exact Or.inr ⟨hp ▸ hp_mem, hm ▸ hm_mem⟩ |
    exact Or.inr ⟨hm ▸ hm_mem, hp ▸ hp_mem⟩

private lemma isVacantGeodesic_iff_treeParent_and_children {π : Measure Line3} {y y₁ y₂ : Tree3}
    (hy : y ≠ root3) (hy₁ : y₁ ∈ isTree_tree3.childrenFinset root3 y)
    (hy₂ : y₂ ∈ isTree_tree3.childrenFinset root3 y) (hne : y₁ ≠ y₂)
    (hchild_eq : isTree_tree3.childrenFinset root3 y = {y₁, y₂}) :
    isVacantGeodesic π root3 y ↔
      isVacantGeodesic π root3 (isTree_tree3.treeParent root3 y) ∧
        π (linePassesBoth y₁ y₂) = 0 := by
  let p := isTree_tree3.treeParent root3 y
  have hconcat : isTree_tree3.uniquePath root3 y =
      (isTree_tree3.uniquePath root3 p).concat (isTree_tree3.adj_treeParent hy) :=
    isTree_tree3.isAcyclic.path_concat (isTree_tree3.uniquePath_isPath root3 p)
      (isTree_tree3.uniquePath_isPath root3 y) (isTree_tree3.adj_treeParent hy)
      (isTree_tree3.treeParent_isAncestor hy)
  have hgeod_eq : geodesicPathSet root3 y = insert y (geodesicPathSet root3 p) := by
    ext z
    change z ∈ (isTree_tree3.uniquePath root3 y).support.toFinset ↔
      z ∈ insert y (isTree_tree3.uniquePath root3 p).support.toFinset
    simp only [List.mem_toFinset, hconcat, Walk.support_concat,
      List.mem_append, List.mem_singleton, Finset.mem_insert]; tauto
  have hhits_eq : lineHitsGeodesic root3 y = linePasses y ∪ lineHitsGeodesic root3 p := by
    ext ℓ
    change (lineVerts ℓ ∩ (geodesicPathSet root3 y : Set Tree3)).Nonempty ↔
      y ∈ lineVerts ℓ ∨ (lineVerts ℓ ∩ (geodesicPathSet root3 p : Set Tree3)).Nonempty
    simp only [hgeod_eq, Finset.coe_insert, Set.Nonempty, Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨z, hzℓ, h⟩ ↦ h.elim (fun hzy ↦ Or.inl (hzy ▸ hzℓ)) (fun hz ↦ Or.inr ⟨z, hzℓ, hz⟩),
      fun h ↦ h.elim (fun hyℓ ↦ ⟨y, hyℓ, Or.inl rfl⟩) (fun ⟨z, hzℓ, hz⟩ ↦ ⟨z, hzℓ, Or.inr hz⟩)⟩
  have hp_sub : linePasses p ⊆ lineHitsGeodesic root3 p := fun ℓ hpℓ ↦
    ⟨p, hpℓ, Finset.mem_coe.mpr
      (List.mem_toFinset.mpr (isTree_tree3.uniquePath root3 p).end_mem_support)⟩
  have hunion_eq : lineHitsGeodesic root3 y =
      lineHitsGeodesic root3 p ∪ linePassesBoth y₁ y₂ := by
    rw [hhits_eq]
    refine Set.Subset.antisymm ?_ ?_
    · rintro ℓ (hyℓ | hpℓ)
      · rcases linePasses_subset_treeParent_union_children hchild_eq hyℓ with h1 | h2
        · exact Or.inl (hp_sub h1)
        · exact Or.inr h2
      · exact Or.inl hpℓ
    · rintro ℓ (hpℓ | hbℓ)
      · exact Or.inr hpℓ
      · exact Or.inl (linePassesBoth_children_subset_linePasses hy₁ hy₂ hne hbℓ)
  change π (lineHitsGeodesic root3 y) = 0 ↔
    π (lineHitsGeodesic root3 p) = 0 ∧ π (linePassesBoth y₁ y₂) = 0
  rw [hunion_eq]
  refine ⟨fun h0 ↦ ⟨measure_mono_null Set.subset_union_left h0,
      measure_mono_null Set.subset_union_right h0⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  exact le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])) bot_le

private lemma dist_root3_ge_of_mem_linePassesBoth_children {y y₁ y₂ : Tree3}
    (hy₁ : y₁ ∈ isTree_tree3.childrenFinset root3 y)
    (hy₂ : y₂ ∈ isTree_tree3.childrenFinset root3 y) (hne : y₁ ≠ y₂)
    {ℓ : Line3} (hℓ : ℓ ∈ linePassesBoth y₁ y₂) {z : Tree3} (hz : z ∈ lineVerts ℓ) :
    tree3.dist root3 y ≤ tree3.dist root3 z ∧
      (tree3.dist root3 z = tree3.dist root3 y → z = y) := by
  obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  obtain ⟨i₁, hi₁⟩ := (ha_range ▸ hℓ.1 : y₁ ∈ Set.range a)
  obtain ⟨i₂, hi₂⟩ := (ha_range ▸ hℓ.2 : y₂ ∈ Set.range a)
  obtain ⟨k, rfl⟩ := (ha_range ▸ hz : z ∈ Set.range a)
  have hd12 : (i₁ - i₂).natAbs = 2 := by
    rw [← ha_geo, hi₁, hi₂]; exact dist_eq_two_of_mem_childrenFinset hy₁ hy₂ hne
  have hc₁ := (isTree_tree3.mem_childrenFinset_iff).mp hy₁
  have hc₂ := (isTree_tree3.mem_childrenFinset_iff).mp hy₂
  have hray_step : ∀ (s : ℤ) (_ : s = 1 ∨ s = -1) (m₀ : ℤ),
      a m₀ = y → isTree_tree3.IsChild root3 y (a (m₀ + s)) →
      ∀ r : ℕ, isTree_tree3.IsChild root3 (a (m₀ + s * (r : ℤ)))
        (a (m₀ + s * ((r + 1 : ℕ) : ℤ))) := by
    intro s hs m₀ hm₀ hfirst r; induction r with
    | zero => simpa [hm₀] using hfirst
    | succ r ih =>
      have hadj : tree3.Adj (a (m₀ + s * ((r + 1 : ℕ) : ℤ)))
          (a (m₀ + s * ((r + 2 : ℕ) : ℤ))) := by
        rw [← tree3.dist_eq_one_iff_adj, ha_geo]; rcases hs with rfl | rfl <;> omega
      rcases (isTree_tree3.adj_iff_isChild_or_isChild (o := root3)).mp hadj with hc | hup
      · exact hc
      · exfalso
        have hd_ne : tree3.dist (a (m₀ + s * ((r + 2 : ℕ) : ℤ)))
            (a (m₀ + s * (r : ℤ))) = 0 := by rw [hup.unique_parent ih, SimpleGraph.dist_self]
        rw [ha_geo] at hd_ne; rcases hs with rfl | rfl <;> omega
  have hray_dist : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (m₀ : ℤ),
      a m₀ = y → isTree_tree3.IsChild root3 y (a (m₀ + s)) →
      ∀ r : ℕ, tree3.dist root3 (a (m₀ + s * (r : ℤ))) = tree3.dist root3 y + r := by
    intro s hs m₀ hm₀ hfirst r; induction r with
    | zero => simp [hm₀]
    | succ r ih =>
      have := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp (hray_step s hs m₀ hm₀ hfirst r)).2
      omega
  have hmid_eq : ∀ {u₁ u₂ : Tree3} (hu₁ : isTree_tree3.IsChild root3 y u₁)
      (hu₂ : isTree_tree3.IsChild root3 y u₂) (_ : u₁ ≠ u₂)
      (j₁ j₂ : ℤ), j₂ = j₁ + 2 → a j₁ = u₁ → a j₂ = u₂ → a (j₁ + 1) = y := by
    intro u₁ u₂ hu₁ hu₂ hu12 j₁ j₂ hj₂ hj₁ hj₂_eq
    have hadj1 : tree3.Adj u₁ (a (j₁ + 1)) := by
      rw [← hj₁, ← tree3.dist_eq_one_iff_adj, ha_geo]; omega
    have hadj2 : tree3.Adj (a (j₁ + 1)) u₂ := by
      rw [← hj₂_eq, ← tree3.dist_eq_one_iff_adj, ha_geo]; omega
    rcases (isTree_tree3.adj_iff_isChild_or_isChild (o := root3)).mp hadj1 with hc | hup
    · exfalso
      rcases (isTree_tree3.adj_iff_isChild_or_isChild (o := root3)).mp hadj2 with hc' | hup'
      · have := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hc).2
        have := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hc').2
        have := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hu₁).2
        have := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hu₂).2; omega
      · exact hu12 (hc.unique_parent hup')
    · exact hup.unique_parent hu₁
  have hex_mid : ∃ m₀ : ℤ, a m₀ = y ∧ isTree_tree3.IsChild root3 y (a (m₀ + 1)) ∧
      isTree_tree3.IsChild root3 y (a (m₀ + (-1))) := by
    by_cases horder : i₂ = i₁ + 2
    · refine ⟨i₁ + 1, hmid_eq hc₁ hc₂ hne i₁ i₂ horder hi₁ hi₂, ?_, ?_⟩
      · have : i₁ + 1 + 1 = i₂ := by omega
        rwa [this, hi₂]
      · have : i₁ + 1 + (-1) = i₁ := by omega
        rwa [this, hi₁]
    · have horder' : i₁ = i₂ + 2 := by omega
      refine ⟨i₂ + 1, hmid_eq hc₂ hc₁ hne.symm i₂ i₁ horder' hi₂ hi₁, ?_, ?_⟩
      · have : i₂ + 1 + 1 = i₁ := by omega
        rwa [this, hi₁]
      · have : i₂ + 1 + (-1) = i₂ := by omega
        rwa [this, hi₂]
  obtain ⟨m₀, hm₀, hpos1, hneg1⟩ := hex_mid
  have hdist_all : tree3.dist root3 (a k) = tree3.dist root3 y + (k - m₀).natAbs := by
    by_cases hk : m₀ ≤ k
    · set r := (k - m₀).natAbs
      rw [show k = m₀ + 1 * (r : ℤ) by omega, hray_dist 1 (Or.inl rfl) m₀ hm₀ hpos1 r]
    · set r := (k - m₀).natAbs
      rw [show k = m₀ + (-1) * (r : ℤ) by omega, hray_dist (-1) (Or.inr rfl) m₀ hm₀ hneg1 r]
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hkm : k = m₀ := by omega
  rw [hkm, hm₀]

private lemma disjoint_linePassesBoth_children_lineBallHits {y y₁ y₂ : Tree3} (hy : y ≠ root3)
    (hy₁ : y₁ ∈ isTree_tree3.childrenFinset root3 y)
    (hy₂ : y₂ ∈ isTree_tree3.childrenFinset root3 y) (hne : y₁ ≠ y₂) :
    Disjoint (linePassesBoth y₁ y₂) (lineBallHits (tree3.dist root3 y - 1)) := by
  rw [Set.disjoint_left]; intro ℓ hℓ ⟨z, hzℓ, hzB⟩
  rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, vertexLength_root3] at hzB
  have := (dist_root3_ge_of_mem_linePassesBoth_children hy₁ hy₂ hne hℓ hzℓ).1
  have := isTree_tree3.connected.pos_dist_of_ne hy.symm; omega

private lemma disjoint_linePassesBoth_children_of_ne {y y' y₁ y₂ y'₁ y'₂ : Tree3}
    (hd : tree3.dist root3 y = tree3.dist root3 y') (hyy' : y ≠ y')
    (hy₁ : y₁ ∈ isTree_tree3.childrenFinset root3 y)
    (hy₂ : y₂ ∈ isTree_tree3.childrenFinset root3 y) (hne : y₁ ≠ y₂)
    (hy'₁ : y'₁ ∈ isTree_tree3.childrenFinset root3 y')
    (hy'₂ : y'₂ ∈ isTree_tree3.childrenFinset root3 y') (hne' : y'₁ ≠ y'₂) :
    Disjoint (linePassesBoth y₁ y₂) (linePassesBoth y'₁ y'₂) := by
  rw [Set.disjoint_left]; intro ℓ hℓ hℓ'
  have hy'_mem := linePassesBoth_children_subset_linePasses hy'₁ hy'₂ hne' hℓ'
  exact hyy'
    ((dist_root3_ge_of_mem_linePassesBoth_children hy₁ hy₂ hne hℓ hy'_mem).2 hd.symm).symm

end Helpers

/-! ### 3. Galton–Watson Branching Recursion for `vacantSphereCount` -/

section BranchingRecursion

private noncomputable def childLeft {y : Tree3} (hy : y ≠ root3) : Tree3 :=
  Classical.choose (exists_two_children_ne_root3 hy)

private noncomputable def childRight {y : Tree3} (hy : y ≠ root3) : Tree3 :=
  Classical.choose (Classical.choose_spec (exists_two_children_ne_root3 hy))

private lemma childLeft_ne_childRight {y : Tree3} (hy : y ≠ root3) :
    childLeft hy ≠ childRight hy :=
  (Classical.choose_spec (Classical.choose_spec (exists_two_children_ne_root3 hy))).1

private lemma childrenFinset_eq_pair {y : Tree3} (hy : y ≠ root3) :
    isTree_tree3.childrenFinset root3 y = {childLeft hy, childRight hy} :=
  (Classical.choose_spec (Classical.choose_spec (exists_two_children_ne_root3 hy))).2

private lemma childLeft_mem_childrenFinset {y : Tree3} (hy : y ≠ root3) :
    childLeft hy ∈ isTree_tree3.childrenFinset root3 y := by
  rw [childrenFinset_eq_pair hy]; exact Finset.mem_insert_self _ _

private lemma childRight_mem_childrenFinset {y : Tree3} (hy : y ≠ root3) :
    childRight hy ∈ isTree_tree3.childrenFinset root3 y := by
  rw [childrenFinset_eq_pair hy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private lemma childLeft_ne_root3 {y : Tree3} (hy : y ≠ root3) : childLeft hy ≠ root3 :=
  ((isTree_tree3.mem_childrenFinset_iff).mp (childLeft_mem_childrenFinset hy)).ne_root

private lemma childRight_ne_root3 {y : Tree3} (hy : y ≠ root3) : childRight hy ≠ root3 :=
  ((isTree_tree3.mem_childrenFinset_iff).mp (childRight_mem_childrenFinset hy)).ne_root

private lemma dist_childLeft_eq {y : Tree3} (hy : y ≠ root3) :
    tree3.dist root3 (childLeft hy) = tree3.dist root3 y + 1 :=
  (isTree_tree3.isChild_iff_adj_and_dist_eq.mp
    ((isTree_tree3.mem_childrenFinset_iff).mp (childLeft_mem_childrenFinset hy))).2

private lemma dist_childRight_eq {y : Tree3} (hy : y ≠ root3) :
    tree3.dist root3 (childRight hy) = tree3.dist root3 y + 1 :=
  (isTree_tree3.isChild_iff_adj_and_dist_eq.mp
    ((isTree_tree3.mem_childrenFinset_iff).mp (childRight_mem_childrenFinset hy))).2

private lemma treeParent_childLeft {y : Tree3} (hy : y ≠ root3) :
    isTree_tree3.treeParent root3 (childLeft hy) = y :=
  isTree_tree3.isAncestor_treeParent_of_isChild
    ((isTree_tree3.mem_childrenFinset_iff).mp (childLeft_mem_childrenFinset hy))

private lemma treeParent_childRight {y : Tree3} (hy : y ≠ root3) :
    isTree_tree3.treeParent root3 (childRight hy) = y :=
  isTree_tree3.isAncestor_treeParent_of_isChild
    ((isTree_tree3.mem_childrenFinset_iff).mp (childRight_mem_childrenFinset hy))

private noncomputable def childPairSet {y : Tree3} (hy : y ≠ root3) : Set Line3 :=
  linePassesBoth (childLeft hy) (childRight hy)

private lemma measurableSet_childPairSet {y : Tree3} (hy : y ≠ root3) :
    MeasurableSet (childPairSet hy) :=
  (isClopen_linePassesBoth (childLeft_ne_childRight hy)).isOpen.measurableSet

private lemma disjoint_childPairSet_of_dist_eq {y y' : Tree3} (hy : y ≠ root3) (hy' : y' ≠ root3)
    (hd : tree3.dist root3 y = tree3.dist root3 y') (hyy' : y ≠ y') :
    Disjoint (childPairSet hy) (childPairSet hy') :=
  disjoint_linePassesBoth_children_of_ne hd hyy'
    (childLeft_mem_childrenFinset hy) (childRight_mem_childrenFinset hy)
    (childLeft_ne_childRight hy) (childLeft_mem_childrenFinset hy')
    (childRight_mem_childrenFinset hy') (childLeft_ne_childRight hy')

private lemma disjoint_childPairSet_lineBallHits {y : Tree3} (hy : y ≠ root3) :
    Disjoint (childPairSet hy) (lineBallHits (tree3.dist root3 y - 1)) :=
  disjoint_linePassesBoth_children_lineBallHits hy
    (childLeft_mem_childrenFinset hy) (childRight_mem_childrenFinset hy)
    (childLeft_ne_childRight hy)

private lemma lineProcessIntensity_childPairSet {α : ℝ} (hα : 0 ≤ α)
    {y : Tree3} (hy : y ≠ root3) :
    lineProcessIntensity α (childPairSet hy) = ENNReal.ofReal (α / 4) := by
  rw [childPairSet, lineProcessIntensity_linePassesBoth hα (childLeft_ne_childRight hy),
    dist_eq_two_of_mem_childrenFinset (childLeft_mem_childrenFinset hy)
      (childRight_mem_childrenFinset hy) (childLeft_ne_childRight hy)]
  have h2 : (2 : ℝ) ^ (-((2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [h2]; congr 1; ring

private lemma probReal_measure_eq_zero {α : ℝ} {s : Set Line3} (hs : MeasurableSet s)
    (hfin : lineProcessIntensity α s < ⊤) :
    (linePoissonLaw α).real {π : Measure Line3 | π s = 0} =
      Real.exp (-(lineProcessIntensity α s).toReal) := by
  have hlaw := (isPoissonRandomMeasure_linePoissonLaw α).hasLaw hs hfin
  have hpre : {π : Measure Line3 | π s = 0} = (fun π : Measure Line3 ↦ π s) ⁻¹' {0} := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply (Measure.measurable_coe hs) (measurableSet_singleton 0)]
  change ((Measure.map (fun ω : Measure Line3 ↦ (id ω) s) (linePoissonLaw α)) {0}).toReal = _
  rw [hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre0 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext n; simp
  rw [hpre0, ← measureReal_def, TauCeti.Probability.poissonMeasure_real_singleton_zero]; rfl

private lemma probReal_childPairSet_eq_zero {α : ℝ} (hα : 0 ≤ α) {y : Tree3} (hy : y ≠ root3) :
    (linePoissonLaw α).real {π : Measure Line3 | π (childPairSet hy) = 0} =
      Real.exp (-α / 4) := by
  have hint := lineProcessIntensity_childPairSet hα hy
  rw [probReal_measure_eq_zero (measurableSet_childPairSet hy)
    (by rw [hint]; exact ENNReal.ofReal_lt_top),
    hint, ENNReal.toReal_ofReal (by positivity)]
  congr 1; ring

private noncomputable def childIndicator {y : Tree3} (hy : y ≠ root3) (π : Measure Line3) : ℕ :=
  if π (childPairSet hy) = 0 then 1 else 0

private lemma measurable_childIndicator {y : Tree3} (hy : y ≠ root3) :
    Measurable (childIndicator hy) :=
  Measurable.ite
    ((Measure.measurable_coe (measurableSet_childPairSet hy)) (measurableSet_singleton 0))
    measurable_const measurable_const

private lemma pgf_childIndicator {α : ℝ} (hα : 0 ≤ α) {y : Tree3} (hy : y ≠ root3) (s : ℝ) :
    TauCeti.Probability.pgf (childIndicator hy) (linePoissonLaw α) s =
      (1 - Real.exp (-α / 4)) + Real.exp (-α / 4) * s := by
  let E0 : Set (Measure Line3) := {π | π (childPairSet hy) = 0}
  have hE0 : MeasurableSet E0 :=
    (Measure.measurable_coe (measurableSet_childPairSet hy)) (measurableSet_singleton 0)
  have hprob0 := probReal_childPairSet_eq_zero hα hy
  have hcongr0 : Set.EqOn (fun π ↦ s ^ childIndicator hy π) (fun _ ↦ s) E0 := by
    intro π (hπ : π (childPairSet hy) = 0); simp [childIndicator, hπ]
  have hcongr1 : Set.EqOn (fun π ↦ s ^ childIndicator hy π) (fun _ ↦ (1 : ℝ)) E0ᶜ := by
    intro π (hπ : π (childPairSet hy) ≠ 0); simp [childIndicator, hπ]
  rw [TauCeti.Probability.pgf_def, ← integral_add_compl hE0 (Integrable.of_bound
    (Measurable.aestronglyMeasurable (measurable_const.pow (measurable_childIndicator hy)))
    (max 1 |s|) (Filter.Eventually.of_forall fun π ↦ by
      dsimp only [childIndicator]; split_ifs
      · simp
      · simp)),
    setIntegral_congr_fun hE0 hcongr0, setIntegral_congr_fun hE0.compl hcongr1,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    probReal_compl_eq_one_sub hE0, hprob0]
  ring

private noncomputable def offspringVar {x : Tree3} (hx : x ≠ root3) (π : Measure Line3) : ℕ :=
  childIndicator (childLeft_ne_root3 hx) π + childIndicator (childRight_ne_root3 hx) π

private lemma measurable_offspringVar {x : Tree3} (hx : x ≠ root3) :
    Measurable (offspringVar hx) :=
  (measurable_childIndicator _).add (measurable_childIndicator _)

private lemma pgf_offspringVar {α : ℝ} (hα : 0 ≤ α) {x : Tree3} (hx : x ≠ root3)
    {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf (offspringVar hx) (linePoissonLaw α) s =
      TauCeti.Probability.pgf id (offspringLaw α) s := by
  have hdisj : Disjoint (childPairSet (childLeft_ne_root3 hx))
      (childPairSet (childRight_ne_root3 hx)) :=
    disjoint_childPairSet_of_dist_eq _ _
      ((dist_childLeft_eq hx).trans (dist_childRight_eq hx).symm) (childLeft_ne_childRight hx)
  have hind_rest := (isPoissonRandomMeasure_linePoissonLaw α).indepFun_restrict
    (measurableSet_childPairSet _) (measurableSet_childPairSet _) hdisj
  have hcomp : ∀ {y : Tree3} (hy : y ≠ root3), childIndicator hy =
      (fun μ : Measure Line3 ↦ if μ (childPairSet hy) = 0 then 1 else 0) ∘
        (fun π : Measure Line3 ↦ π.restrict (childPairSet hy)) := fun hy ↦ by
    ext π; simp [childIndicator, Measure.restrict_apply (measurableSet_childPairSet hy)]
  have hind : IndepFun (childIndicator (childLeft_ne_root3 hx))
      (childIndicator (childRight_ne_root3 hx)) (linePoissonLaw α) := by
    rw [hcomp _, hcomp _]
    exact hind_rest.comp (measurable_childIndicator _) (measurable_childIndicator _)
  rw [show offspringVar hx =
      childIndicator (childLeft_ne_root3 hx) + childIndicator (childRight_ne_root3 hx) from rfl,
    TauCeti.Probability.IndepFun.pgf_add_of_abs_le_one hind
      (measurable_childIndicator _).aemeasurable (measurable_childIndicator _).aemeasurable hs,
    pgf_childIndicator hα _ s, pgf_childIndicator hα _ s, pgf_offspringLaw hα s]
  ring

private lemma ne_root3_of_mem_sphere_succ {m : ℕ} {x : Tree3}
    (hx : x ∈ isTree_tree3.sphereFinset root3 (m + 1)) : x ≠ root3 := by
  intro h; have hd := dist_root3_eq_of_mem_sphere hx; rw [h, SimpleGraph.dist_self] at hd; omega

private lemma vacantSphereCount_add_two_eq_sum {m : ℕ} (π : Measure Line3) :
    vacantSphereCount π (m + 2) =
      ∑ x ∈ vacantSphere π (m + 1), if hx : x ≠ root3 then offspringVar hx π else 0 := by
  classical
  rw [vacantSphereCount_def]
  have hdisj : Set.PairwiseDisjoint (isTree_tree3.sphereFinset root3 (m + 1) : Set Tree3)
      (isTree_tree3.childrenFinset root3) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      hne <| ((isTree_tree3.mem_childrenFinset_iff).mp hv₁).unique_parent
        ((isTree_tree3.mem_childrenFinset_iff).mp hv₂)
  have hsphere : isTree_tree3.sphereFinset root3 (m + 2) =
      (isTree_tree3.sphereFinset root3 (m + 1)).disjiUnion
        (isTree_tree3.childrenFinset root3) hdisj := by
    ext v
    simp only [isTree_tree3.mem_sphereFinset_iff, vertexLength_root3, Finset.mem_disjiUnion,
      isTree_tree3.mem_childrenFinset_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨_, hu, hcu⟩ ↦ ?_⟩
    · have hvne : v ≠ root3 := by rintro rfl; rw [SimpleGraph.dist_self] at hv; omega
      have := dist_root3_treeParent_add_one hvne
      exact ⟨isTree_tree3.treeParent root3 v, by omega, isTree_tree3.isChild_treeParent hvne⟩
    · have hlen := hcu.vertexLength_eq; simp only [vertexLength_root3] at hlen; omega
  rw [vacantSphere, hsphere, Finset.filter_disjiUnion, Finset.card_disjiUnion,
    vacantSphere, Finset.sum_filter]
  simp_rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxne : x ≠ root3 := ne_root3_of_mem_sphere_succ hx
  have hdite : (if hx : x ≠ root3 then offspringVar hx π else 0) = offspringVar hxne π := by
    split_ifs; rfl
  rw [hdite, childrenFinset_eq_pair hxne,
    Finset.sum_insert (Finset.notMem_singleton.mpr (childLeft_ne_childRight hxne)),
    Finset.sum_singleton]
  have hvac_l := isVacantGeodesic_iff_treeParent_and_children (π := π) (childLeft_ne_root3 hxne)
    (childLeft_mem_childrenFinset (childLeft_ne_root3 hxne))
    (childRight_mem_childrenFinset (childLeft_ne_root3 hxne))
    (childLeft_ne_childRight (childLeft_ne_root3 hxne))
    (childrenFinset_eq_pair (childLeft_ne_root3 hxne))
  have hvac_r := isVacantGeodesic_iff_treeParent_and_children (π := π) (childRight_ne_root3 hxne)
    (childLeft_mem_childrenFinset (childRight_ne_root3 hxne))
    (childRight_mem_childrenFinset (childRight_ne_root3 hxne))
    (childLeft_ne_childRight (childRight_ne_root3 hxne))
    (childrenFinset_eq_pair (childRight_ne_root3 hxne))
  rw [treeParent_childLeft hxne] at hvac_l; rw [treeParent_childRight hxne] at hvac_r
  rw [hvac_l, hvac_r]
  by_cases hvx : isVacantGeodesic π RegularTreeBranch.base x
  · simp [hvx, offspringVar, childIndicator, childPairSet]; rfl
  · simp [hvx]

private lemma lineHitsGeodesic_subset_lineBallHits {R : ℕ} {x : Tree3}
    (hx : tree3.dist root3 x ≤ R) : lineHitsGeodesic root3 x ⊆ lineBallHits R := by
  intro ℓ ⟨z, hzℓ, hzG⟩
  refine ⟨z, hzℓ, ?_⟩
  rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, vertexLength_root3]
  have := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support (List.mem_toFinset.mp hzG)
  omega

private lemma measurable_vacantSphereCount (n : ℕ) :
    Measurable (fun π : Measure Line3 ↦ vacantSphereCount π n) := by
  classical
  have heq : (fun π : Measure Line3 ↦ vacantSphereCount π n) =
      fun π ↦ ∑ x ∈ isTree_tree3.sphereFinset root3 n,
        if isVacantGeodesic π root3 x then 1 else 0 := by
    ext π; rw [vacantSphereCount_def, vacantSphere, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_fun_sum _ fun x _ ↦
    Measurable.ite (measurableSet_isVacantGeodesic root3 x) measurable_const measurable_const

private lemma pgf_vacantSphereCount_one {α : ℝ} (hα : 0 ≤ α) {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf (fun π ↦ vacantSphereCount π 1) (linePoissonLaw α) s =
      (1 - (Real.exp (-α / 4)) ^ 3) +
        (Real.exp (-α / 4)) ^ 3 * ((1 - Real.exp (-α / 4)) + Real.exp (-α / 4) * s) ^ 3 := by
  classical
  obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hch_root⟩ := exists_three_children_root3
  have hw₁_mem : w₁ ∈ isTree_tree3.childrenFinset root3 root3 := by rw [hch_root]; simp
  have hw₂_mem : w₂ ∈ isTree_tree3.childrenFinset root3 root3 := by rw [hch_root]; simp
  have hw₃_mem : w₃ ∈ isTree_tree3.childrenFinset root3 root3 := by rw [hch_root]; simp
  have hw₁_ne : w₁ ≠ root3 := ((isTree_tree3.mem_childrenFinset_iff).mp hw₁_mem).ne_root
  have hw₂_ne : w₂ ≠ root3 := ((isTree_tree3.mem_childrenFinset_iff).mp hw₂_mem).ne_root
  have hw₃_ne : w₃ ≠ root3 := ((isTree_tree3.mem_childrenFinset_iff).mp hw₃_mem).ne_root
  have hw₁_d : tree3.dist root3 w₁ = 1 :=
    dist_root3_eq_one_of_isChild_root3 ((isTree_tree3.mem_childrenFinset_iff).mp hw₁_mem)
  have hw₂_d : tree3.dist root3 w₂ = 1 :=
    dist_root3_eq_one_of_isChild_root3 ((isTree_tree3.mem_childrenFinset_iff).mp hw₂_mem)
  have hw₃_d : tree3.dist root3 w₃ = 1 :=
    dist_root3_eq_one_of_isChild_root3 ((isTree_tree3.mem_childrenFinset_iff).mp hw₃_mem)
  have hsphere1 : isTree_tree3.sphereFinset root3 1 = {w₁, w₂, w₃} := by
    ext v; simp only [isTree_tree3.mem_sphereFinset_iff, vertexLength_root3, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hv ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
    have hvne : v ≠ root3 := by rintro rfl; rw [SimpleGraph.dist_self] at hv; omega
    have := dist_root3_treeParent_add_one hvne
    have hpar : isTree_tree3.treeParent root3 v = root3 :=
      (isTree_tree3.connected.dist_eq_zero_iff.mp (by omega)).symm
    have hmem := (isTree_tree3.mem_childrenFinset_iff).mpr
      (hpar ▸ isTree_tree3.isChild_treeParent hvne)
    rwa [hch_root, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hvac_w : ∀ (π : Measure Line3) {w : Tree3} (hw : w ≠ root3) (hd : tree3.dist root3 w = 1),
      isVacantGeodesic π root3 w ↔ π (linePasses root3) = 0 ∧ π (childPairSet hw) = 0 := by
    intro π w hw hd
    have := dist_root3_treeParent_add_one hw
    have hpar : isTree_tree3.treeParent root3 w = root3 :=
      (isTree_tree3.connected.dist_eq_zero_iff.mp (by omega)).symm
    have h := isVacantGeodesic_iff_treeParent_and_children (π := π) hw
      (childLeft_mem_childrenFinset hw) (childRight_mem_childrenFinset hw)
      (childLeft_ne_childRight hw) (childrenFinset_eq_pair hw)
    rwa [hpar, isVacantGeodesic_self_iff, mem_vacantSet_iff] at h
  have hball0 : lineBallHits 0 = linePasses root3 := by
    ext ℓ
    change (lineVerts ℓ ∩ (isTree_tree3.ballFinset root3 0 : Set Tree3)).Nonempty ↔
      root3 ∈ lineVerts ℓ
    simp only [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, vertexLength_root3,
      Set.Nonempty, Set.mem_inter_iff]
    exact ⟨fun ⟨z, hzℓ, hzd⟩ ↦ (isTree_tree3.connected.dist_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero hzd) ▸ hzℓ : root3 ∈ lineVerts ℓ),
      fun h ↦ ⟨root3, h, by rw [SimpleGraph.dist_self]⟩⟩
  let A : Fin 4 → Set Line3 :=
    ![linePasses root3, childPairSet hw₁_ne, childPairSet hw₂_ne, childPairSet hw₃_ne]
  have hA_meas : ∀ i : Fin 4, MeasurableSet (A i) := fun i ↦ by
    fin_cases i
    · exact (isClopen_linePasses root3).isOpen.measurableSet
    · exact measurableSet_childPairSet hw₁_ne
    · exact measurableSet_childPairSet hw₂_ne
    · exact measurableSet_childPairSet hw₃_ne
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    have hd0 : ∀ {w : Tree3} (hw : w ≠ root3), tree3.dist root3 w = 1 →
        Disjoint (A 0) (childPairSet hw) := fun {w} hw hd ↦ by
      change Disjoint (linePasses root3) (childPairSet hw)
      rw [← hball0, ← show tree3.dist root3 w - 1 = 0 by omega]
      exact (disjoint_childPairSet_lineBallHits hw).symm
    have hA_lt : ∀ {i j : Fin 4}, i < j → Disjoint (A i) (A j) := by
      intro i j hij; rw [Fin.lt_def] at hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hd0 hw₁_ne hw₁_d
      · exact hd0 hw₂_ne hw₂_d
      · exact hd0 hw₃_ne hw₃_d
      · exact disjoint_childPairSet_of_dist_eq hw₁_ne hw₂_ne (hw₁_d.trans hw₂_d.symm) hw12
      · exact disjoint_childPairSet_of_dist_eq hw₁_ne hw₃_ne (hw₁_d.trans hw₃_d.symm) hw13
      · exact disjoint_childPairSet_of_dist_eq hw₂_ne hw₃_ne (hw₂_d.trans hw₃_d.symm) hw23
    intro i j hij; rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hA_lt hlt
    · exact (hij rfl).elim
    · exact (hA_lt hgt).symm
  let X : Fin 4 → Measure Line3 → ℕ :=
    ![fun π ↦ if π (linePasses root3) = 0 then 1 else 0,
      childIndicator hw₁_ne, childIndicator hw₂_ne, childIndicator hw₃_ne]
  have hX_meas : ∀ i : Fin 4, Measurable (X i) := fun i ↦ by
    fin_cases i
    · exact Measurable.ite ((Measure.measurable_coe (hA_meas 0)) (measurableSet_singleton 0))
        measurable_const measurable_const
    · exact measurable_childIndicator hw₁_ne
    · exact measurable_childIndicator hw₂_ne
    · exact measurable_childIndicator hw₃_ne
  have hX_ind : iIndepFun X (linePoissonLaw α) := by
    let g : ∀ i : Fin 4, Measure Line3 → ℕ := fun i μ ↦ if μ (A i) = 0 then 1 else 0
    have hcomp : X = fun i π ↦ g i (π.restrict (A i)) := by
      funext i π; fin_cases i <;>
        simp only [X, g, A, restrict_apply_of_subset _ (hA_meas _) Set.Subset.rfl] <;> congr 1
    rw [hcomp]
    exact ((isPoissonRandomMeasure_linePoissonLaw α).iIndepFun_restrict hA_meas hA_disj).comp g
      fun i ↦ Measurable.ite ((Measure.measurable_coe (hA_meas i)) (measurableSet_singleton 0))
        measurable_const measurable_const
  let E0 : Set (Measure Line3) := {π | π (linePasses root3) = 0}
  have hE0 : MeasurableSet E0 := (Measure.measurable_coe (hA_meas 0)) (measurableSet_singleton 0)
  have hprobE0 : (linePoissonLaw α).real E0 = (Real.exp (-α / 4)) ^ 3 := by
    have hint := lineProcessIntensity_linePasses hα root3
    rw [show E0 = {π | π (A 0) = 0} from rfl, probReal_measure_eq_zero (hA_meas 0)
        (by rw [show A 0 = linePasses root3 from rfl, hint]; exact ENNReal.ofReal_lt_top),
      show A 0 = linePasses root3 from rfl, hint, ENNReal.toReal_ofReal (by positivity),
      ← Real.exp_nat_mul]
    congr 1; ring
  have hcount_eq : ∀ π : Measure Line3, vacantSphereCount π 1 =
      if π (linePasses root3) = 0 then X 1 π + X 2 π + X 3 π else 0 := by
    intro π
    rw [vacantSphereCount_def, vacantSphere, hsphere1, Finset.card_filter,
      Finset.sum_insert (by simp [hw12, hw13]), Finset.sum_insert (by simp [hw23]),
      Finset.sum_singleton]
    by_cases h0 : π (linePasses root3) = 0
    · simp only [h0, ↓reduceIte, hvac_w π hw₁_ne hw₁_d, hvac_w π hw₂_ne hw₂_d,
        hvac_w π hw₃_ne hw₃_d, true_and, X, Matrix.cons_val_one, Matrix.cons_val, childIndicator]
      ring
    · simp only [h0, ↓reduceIte, hvac_w π hw₁_ne hw₁_d, hvac_w π hw₂_ne hw₂_d,
        hvac_w π hw₃_ne hw₃_d, false_and]; rfl
  rw [TauCeti.Probability.pgf_def, ← integral_add_compl hE0
    (TauCeti.Probability.integrable_pow_of_abs_le_one
      (measurable_vacantSphereCount 1).aemeasurable hs)]
  have hsum123 : (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), X j) = X 1 + X 2 + X 3 := by
    ext π; simp [Finset.sum_insert, add_assoc]
  have hpart1 : ∫ π in E0, s ^ vacantSphereCount π 1 ∂linePoissonLaw α =
      (linePoissonLaw α).real E0 *
        TauCeti.Probability.pgf (X 1 + X 2 + X 3) (linePoissonLaw α) s := by
    have hcongr1 : Set.EqOn (fun π ↦ s ^ vacantSphereCount π 1)
        (fun π ↦ s ^ (X 1 π + X 2 π + X 3 π)) E0 := fun π (hπ : π (linePasses root3) = 0) ↦ by
      dsimp only; rw [hcount_eq π]; split_ifs; rfl
    rw [setIntegral_congr_fun hE0 hcongr1]
    have hind0 := (ProbabilityTheory.iIndepFun.indepFun_finsetSum_of_notMem hX_ind hX_meas
      (i := 0) (s := {1, 2, 3}) (by decide)).symm
    rw [hsum123] at hind0
    have hind_real := hind0.comp
      (measurable_from_top (f := fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0))
      (measurable_from_top (f := fun k : ℕ ↦ s ^ k))
    have hE0_fn : (fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) ∘ X 0 =
        E0.indicator (fun _ ↦ (1 : ℝ)) := by
      ext π; simp only [Function.comp_apply, Set.indicator_apply, X, Matrix.cons_val_zero]
      by_cases h0 : π (linePasses root3) = 0
      · have hmem : π ∈ E0 := h0; simp only [h0, ↓reduceIte, hmem]
      · have hmem : π ∉ E0 := h0; simp only [h0, ↓reduceIte, hmem, zero_ne_one]
    rw [hE0_fn] at hind_real
    exact setIntegral_pow_of_indepFun hE0 ((hX_meas 1).add (hX_meas 2) |>.add (hX_meas 3)) hs
      hind_real
  have hpart2 : ∫ π in E0ᶜ, s ^ vacantSphereCount π 1 ∂linePoissonLaw α =
      (linePoissonLaw α).real E0ᶜ := by
    have hcongr2 : Set.EqOn (fun π ↦ s ^ vacantSphereCount π 1) (fun _ ↦ (1 : ℝ)) E0ᶜ :=
      fun π (hπ : π (linePasses root3) ≠ 0) ↦ by
        dsimp only; rw [hcount_eq π, ite_eq_right (fun h ↦ absurd h hπ), pow_zero]
    rw [setIntegral_congr_fun hE0.compl hcongr2, setIntegral_const, smul_eq_mul, mul_one]
  have hpgf123 : TauCeti.Probability.pgf (X 1 + X 2 + X 3) (linePoissonLaw α) s =
      ((1 - Real.exp (-α / 4)) + Real.exp (-α / 4) * s) ^ 3 := by
    rw [← hsum123, TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hX_ind _
      (fun j _ ↦ (hX_meas j).aemeasurable) hs,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [X, Matrix.cons_val_one, Matrix.cons_val]
    rw [pgf_childIndicator hα hw₁_ne s, pgf_childIndicator hα hw₂_ne s,
      pgf_childIndicator hα hw₃_ne s]; ring
  rw [hpart1, hpart2, hpgf123, probReal_compl_eq_one_sub hE0, hprobE0]; ring

private theorem pgf_vacantSphereCount_succ {α : ℝ} (hα : 0 ≤ α) (m : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf (fun π ↦ vacantSphereCount π (m + 2)) (linePoissonLaw α) s =
      TauCeti.Probability.pgf (fun π ↦ vacantSphereCount π (m + 1)) (linePoissonLaw α)
        (TauCeti.Probability.pgf id (offspringLaw α) s) := by
  classical
  let Sph := isTree_tree3.sphereFinset root3 (m + 1)
  let A : Option Sph → Set Line3 := fun i ↦ match i with
    | none => lineBallHits (m + 1)
    | some x => childPairSet (childLeft_ne_root3 (ne_root3_of_mem_sphere_succ x.2)) ∪
        childPairSet (childRight_ne_root3 (ne_root3_of_mem_sphere_succ x.2))
  have hA_meas : ∀ i : Option Sph, MeasurableSet (A i) := fun i ↦ match i with
    | none => measurableSet_lineBallHits (m + 1)
    | some _ => (measurableSet_childPairSet _).union (measurableSet_childPairSet _)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    have hdisj_ball : ∀ x : Sph, Disjoint (A (some x)) (lineBallHits (m + 1)) := by
      intro x; have := dist_root3_eq_of_mem_sphere x.2
      have hdl : tree3.dist root3 (childLeft (ne_root3_of_mem_sphere_succ x.2)) - 1 = m + 1 := by
        have := dist_childLeft_eq (ne_root3_of_mem_sphere_succ x.2); omega
      have hdr : tree3.dist root3 (childRight (ne_root3_of_mem_sphere_succ x.2)) - 1 = m + 1 := by
        have := dist_childRight_eq (ne_root3_of_mem_sphere_succ x.2); omega
      exact Disjoint.union_left
        (hdl ▸ disjoint_childPairSet_lineBallHits _) (hdr ▸ disjoint_childPairSet_lineBallHits _)
    intro i j hij; cases i with
    | none => cases j with
      | none => exact (hij rfl).elim
      | some x => exact (hdisj_ball x).symm
    | some x => cases j with
      | none => exact hdisj_ball x
      | some y =>
        have hxy : x.1 ≠ y.1 := fun h ↦ hij (congrArg some (Subtype.ext h))
        have := dist_root3_eq_of_mem_sphere x.2; have := dist_root3_eq_of_mem_sphere y.2
        have hxl_d : tree3.dist root3 (childLeft (ne_root3_of_mem_sphere_succ x.2)) = m + 2 := by
          have := dist_childLeft_eq (ne_root3_of_mem_sphere_succ x.2); omega
        have hxr_d : tree3.dist root3 (childRight (ne_root3_of_mem_sphere_succ x.2)) = m + 2 := by
          have := dist_childRight_eq (ne_root3_of_mem_sphere_succ x.2); omega
        have hyl_d : tree3.dist root3 (childLeft (ne_root3_of_mem_sphere_succ y.2)) = m + 2 := by
          have := dist_childLeft_eq (ne_root3_of_mem_sphere_succ y.2); omega
        have hyr_d : tree3.dist root3 (childRight (ne_root3_of_mem_sphere_succ y.2)) = m + 2 := by
          have := dist_childRight_eq (ne_root3_of_mem_sphere_succ y.2); omega
        have hpar_ne : ∀ {u v : Tree3},
            isTree_tree3.treeParent root3 u ≠ isTree_tree3.treeParent root3 v → u ≠ v :=
          fun hne heq ↦ hne (congrArg (isTree_tree3.treeParent root3) heq)
        dsimp only [Function.onFun, A]
        refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
        · exact disjoint_childPairSet_of_dist_eq _ _ (hxl_d.trans hyl_d.symm)
            (hpar_ne (by rw [treeParent_childLeft, treeParent_childLeft]; exact hxy))
        · exact disjoint_childPairSet_of_dist_eq _ _ (hxl_d.trans hyr_d.symm)
            (hpar_ne (by rw [treeParent_childLeft, treeParent_childRight]; exact hxy))
        · exact disjoint_childPairSet_of_dist_eq _ _ (hxr_d.trans hyl_d.symm)
            (hpar_ne (by rw [treeParent_childRight, treeParent_childLeft]; exact hxy))
        · exact disjoint_childPairSet_of_dist_eq _ _ (hxr_d.trans hyr_d.symm)
            (hpar_ne (by rw [treeParent_childRight, treeParent_childRight]; exact hxy))
  have hind_rest := (isPoissonRandomMeasure_linePoissonLaw α).iIndepFun_restrict hA_meas hA_disj
  let G_set (S : Finset Sph) : Set (Measure Line3) :=
    {μ | Sph.filter (fun x ↦ μ (lineHitsGeodesic root3 x) = 0) = S.image Subtype.val}
  have hG_meas : ∀ S : Finset Sph, MeasurableSet (G_set S) := by
    intro S
    have hset_eq : G_set S = ⋂ x ∈ Sph, if x ∈ S.image Subtype.val then
        {μ | μ (lineHitsGeodesic root3 x) = 0} else {μ | μ (lineHitsGeodesic root3 x) ≠ 0} := by
      ext μ
      simp only [G_set, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Set.mem_iInter,
        Finset.mem_image]
      refine forall_congr' fun x ↦ ?_
      by_cases hxS : x ∈ Sph
      · simp only [hxS, true_and, forall_true_left]; split_ifs with hmem <;> simp [hmem]
      · simp only [hxS, false_and, false_iff, not_exists, not_and, IsEmpty.forall_iff, iff_true]
        intro y _ h; exact hxS (h ▸ y.2)
    rw [hset_eq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun x _ ↦ ?_
    split_ifs
    · exact measurableSet_isVacantGeodesic root3 x
    · exact (measurableSet_isVacantGeodesic root3 x).compl
  let E : Finset Sph → Set (Measure Line3) :=
    fun S ↦ (fun π : Measure Line3 ↦ π.restrict (A none)) ⁻¹' G_set S
  have hE_eq_vac : ∀ S : Finset Sph,
      E S = {π : Measure Line3 | vacantSphere π (m + 1) = S.image Subtype.val} := by
    intro S; ext π
    have hfilt : Sph.filter (fun x ↦ (π.restrict (A none)) (lineHitsGeodesic root3 x) = 0) =
        vacantSphere π (m + 1) := by
      rw [vacantSphere]
      refine Finset.filter_congr fun x hx ↦ ?_
      exact Eq.to_iff (congrArg (· = 0) (restrict_apply_of_subset π
        (measurableSet_lineHitsSet_finset (geodesicPathSet root3 x))
        (lineHitsGeodesic_subset_lineBallHits (dist_root3_eq_of_mem_sphere hx).le)))
    simp only [E, G_set, Set.mem_preimage, Set.mem_ofPred_eq, hfilt]
  have hE_meas : ∀ S : Finset Sph, MeasurableSet (E S) := fun S ↦
    (measurable_restrict_of_measurableSet (hA_meas none)) (hG_meas S)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro S₁ S₂ hne; rw [Function.onFun, Set.disjoint_left]; intro π h1 h2
    rw [hE_eq_vac] at h1 h2
    exact hne (Finset.image_injective Subtype.val_injective (h1.symm.trans h2))
  have hE_univ : (⋃ S ∈ (Finset.univ : Finset (Finset Sph)), E S) = Set.univ := by
    ext π; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true,
      hE_eq_vac, Set.mem_ofPred_eq]
    refine ⟨Sph.attach.filter (fun x ↦ x.1 ∈ vacantSphere π (m + 1)), Finset.ext fun x ↦ ?_⟩
    rw [Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun hx ↦ ⟨(isTree_tree3.mem_sphereFinset_iff).mpr
      (by rw [vertexLength_root3]; exact (mem_vacantSphere_iff.mp hx).1), hx⟩, fun ⟨_, h2⟩ ↦ h2⟩
  have hterm : ∀ S : Finset Sph,
      ∫ π in E S, s ^ vacantSphereCount π (m + 2) ∂linePoissonLaw α =
        (linePoissonLaw α).real (E S) *
          (TauCeti.Probability.pgf id (offspringLaw α) s) ^ S.card := by
    intro S
    have hcongr : Set.EqOn (fun π ↦ s ^ vacantSphereCount π (m + 2))
        (fun π ↦ s ^ (∑ x ∈ S, offspringVar (ne_root3_of_mem_sphere_succ x.2) π)) (E S) := by
      intro π hπ; rw [hE_eq_vac] at hπ; dsimp only
      rw [vacantSphereCount_add_two_eq_sum π, hπ,
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with h
      · rfl
      · exact absurd (ne_root3_of_mem_sphere_succ x.2) h
    rw [setIntegral_congr_fun (hE_meas S) hcongr]
    let gW : ∀ i : Option Sph, Measure Line3 → ℕ := fun i μ ↦ match i with
      | none => if μ ∈ G_set S then 1 else 0
      | some x => offspringVar (ne_root3_of_mem_sphere_succ x.2) μ
    have hgW_meas : ∀ i : Option Sph, Measurable (gW i) := fun i ↦ match i with
      | none => Measurable.ite (hG_meas S) measurable_const measurable_const
      | some _ => measurable_offspringVar _
    let W : Option Sph → Measure Line3 → ℕ := fun i π ↦ gW i (π.restrict (A i))
    have hW_meas : ∀ i : Option Sph, Measurable (W i) := fun i ↦
      (hgW_meas i).comp (measurable_restrict_of_measurableSet (hA_meas i))
    have hW_ind : iIndepFun W (linePoissonLaw α) := hind_rest.comp gW hgW_meas
    let S_opt : Finset (Option Sph) := S.image Option.some
    have hnot_mem : (none : Option Sph) ∉ S_opt := by simp [S_opt]
    have hW_some : ∀ x : Sph, W (some x) = offspringVar (ne_root3_of_mem_sphere_succ x.2) := by
      intro x; ext π; simp only [W, gW, A, offspringVar, childIndicator]
      rw [restrict_apply_of_subset _ (measurableSet_childPairSet _) Set.subset_union_left,
        restrict_apply_of_subset _ (measurableSet_childPairSet _) Set.subset_union_right]
    have hsum_W : (∑ i ∈ S_opt, W i) =
        fun π ↦ ∑ x ∈ S, offspringVar (ne_root3_of_mem_sphere_succ x.2) π := by
      ext π
      simp only [S_opt, Finset.sum_apply, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
        hW_some]
    have hind0 := (ProbabilityTheory.iIndepFun.indepFun_finsetSum_of_notMem hW_ind hW_meas
      hnot_mem).symm
    rw [hsum_W] at hind0
    have hind_real := hind0.comp
      (measurable_from_top (f := fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0))
      (measurable_from_top (f := fun k : ℕ ↦ s ^ k))
    have hES_fn : (fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) ∘ W none =
        (E S).indicator (fun _ ↦ (1 : ℝ)) := by
      ext π; simp only [Function.comp_apply, Set.indicator_apply]
      by_cases hπ : π ∈ E S
      · have hG : π.restrict (A none) ∈ G_set S := hπ; simp [W, gW, hπ, hG]
      · have hG : π.restrict (A none) ∉ G_set S := hπ; simp [W, gW, hπ, hG]
    rw [hES_fn] at hind_real
    rw [setIntegral_pow_of_indepFun (hE_meas S)
      (Finset.measurable_fun_sum S fun x _ ↦ measurable_offspringVar _) hs hind_real]
    congr 1
    have hpgf_sum := TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hW_ind S_opt
      (fun i _ ↦ (hW_meas i).aemeasurable) hs
    rw [← hsum_W, hpgf_sum, Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    simp_rw [hW_some, pgf_offspringVar hα _ hs]; rw [Finset.prod_const]
  rw [TauCeti.Probability.pgf_def, ← setIntegral_univ, ← hE_univ,
    setIntegral_finset_biUnion _ Finset.univ (fun S _ ↦ hE_meas S)
      (fun S₁ _ S₂ _ hne ↦ hE_disj hne)
      (TauCeti.Probability.integrable_pow_of_abs_le_one
        (measurable_vacantSphereCount (m + 2)).aemeasurable hs)]
  simp_rw [hterm]
  have hrhs_term : ∀ S : Finset Sph,
      (linePoissonLaw α).real (E S) *
          (TauCeti.Probability.pgf id (offspringLaw α) s) ^ S.card =
        ∫ π in E S, (TauCeti.Probability.pgf id (offspringLaw α) s) ^ vacantSphereCount π (m + 1)
          ∂linePoissonLaw α := by
    intro S
    have hcongr_rhs : Set.EqOn
        (fun π ↦ (TauCeti.Probability.pgf id (offspringLaw α) s) ^ vacantSphereCount π (m + 1))
        (fun _ ↦ (TauCeti.Probability.pgf id (offspringLaw α) s) ^ S.card) (E S) := by
      intro π hπ; rw [hE_eq_vac] at hπ; dsimp only
      rw [vacantSphereCount_def, hπ, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [setIntegral_congr_fun (hE_meas S) hcongr_rhs, setIntegral_const, smul_eq_mul]
  simp_rw [hrhs_term]
  have _ : IsProbabilityMeasure (offspringLaw α) := isProbabilityMeasure_offspringLaw hα
  rw [← setIntegral_finset_biUnion _ Finset.univ (fun S _ ↦ hE_meas S)
    (fun S₁ _ S₂ _ hne ↦ hE_disj hne)
    (TauCeti.Probability.integrable_pow_of_abs_le_one
      (measurable_vacantSphereCount (m + 1)).aemeasurable
      (ProbabilityTheory.abs_pgf_le_one (offspringLaw α) hs)),
    hE_univ, setIntegral_univ, ← TauCeti.Probability.pgf_def]

/-- Exact finite-horizon extinction probability $\mathbb{P}(Z_{n+1} = 0)$ for the spherical vacant
count $Z_{n+1}$ under `linePoissonLaw α` ($\alpha \ge 0$). -/
theorem probReal_vacantSphereCount_eq_zero {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    (linePoissonLaw α).real {π : Measure Line3 | vacantSphereCount π (n + 1) = 0} =
      (1 - (Real.exp (-α / 4)) ^ 3) +
        (Real.exp (-α / 4)) ^ 3 *
          ((1 - Real.exp (-α / 4)) +
            Real.exp (-α / 4) * ((TauCeti.Probability.pgf id (offspringLaw α))^[n] 0)) ^ 3 := by
  have _ := isProbabilityMeasure_offspringLaw hα
  have hpgf_gen : ∀ (k : ℕ) {s : ℝ}, |s| ≤ 1 →
      TauCeti.Probability.pgf (fun π ↦ vacantSphereCount π (k + 1)) (linePoissonLaw α) s =
        (1 - (Real.exp (-α / 4)) ^ 3) +
          (Real.exp (-α / 4)) ^ 3 *
            ((1 - Real.exp (-α / 4)) +
              Real.exp (-α / 4) * ((TauCeti.Probability.pgf id (offspringLaw α))^[k] s)) ^ 3 := by
    intro k; induction k with
    | zero => intro s hs; simpa using pgf_vacantSphereCount_one hα hs
    | succ k ih =>
      intro s hs; rw [pgf_vacantSphereCount_succ hα k hs,
        ih (ProbabilityTheory.abs_pgf_le_one (offspringLaw α) hs), Function.iterate_succ_apply]
  have h0 := hpgf_gen n (s := 0) (by norm_num)
  rwa [← TauCeti.Probability.pgf_map (measurable_vacantSphereCount (n + 1)).aemeasurable,
    TauCeti.Probability.pgf_zero, map_measureReal_apply (measurable_vacantSphereCount (n + 1))
      (measurableSet_singleton 0)] at h0

end BranchingRecursion

/-! ### 4. Subcritical and Critical Non-Visibility ($\alpha \ge \alpha_0$) -/

section SubcriticalAndCritical

private lemma gwExtinctionProb_offspringLaw_eq_one_of_alphaCrit_le {α : ℝ} (hα : alphaCrit ≤ α) :
    gwExtinctionProb (offspringLaw α) = 1 := by
  have hα0 : 0 ≤ α := alphaCrit_pos.le.trans hα
  rcases lt_or_eq_of_le hα with hlt | rfl
  · rw [alphaCrit_def] at hlt
    have hexp_lt : Real.exp (-α / 4) < 1 / 2 := by
      have h1 : Real.exp (-α / 4) < Real.exp (-Real.log 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1; linarith
    have _ : IsSubcriticalOffspring (offspringLaw α) :=
      { toHasFiniteOffspringMean := hasFiniteOffspringMean_offspringLaw hα0
        offspringMean_lt_one := by rw [offspringMean_offspringLaw hα0]; linarith }
    exact gwExtinctionProb_eq_one_of_isSubcriticalOffspring (offspringLaw α)
  · have hexp_eq : Real.exp (-alphaCrit / 4) = 1 / 2 := by
      rw [alphaCrit_def, show -(4 * Real.log 2) / 4 = -Real.log 2 by ring,
        Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have _ : IsCriticalOffspring (offspringLaw alphaCrit) :=
      { toHasFiniteOffspringMean := hasFiniteOffspringMean_offspringLaw hα0
        offspringMean_eq_one := by rw [offspringMean_offspringLaw hα0, hexp_eq]; norm_num }
    have h1_lt : (offspringLaw alphaCrit).real {1} < 1 := by
      rw [offspringLaw_def, Measure.real, ProbabilityTheory.binaryOffspringMeasure_apply]
      simp only [Set.indicator_of_mem, Set.mem_singleton_iff, zero_ne_one, not_false_eq_true,
        Set.indicator_of_notMem, OfNat.ofNat_ne_one, mul_zero, add_zero, zero_add, hexp_eq]
      norm_num [ENNReal.toReal_ofReal]
    exact gwExtinctionProb_eq_one_of_isCriticalOffspring (offspringLaw alphaCrit) h1_lt

private lemma vacantSphereCount_eq_zero_mono {π : Measure Line3} {m n : ℕ} (hmn : m ≤ n)
    (hm : vacantSphereCount π m = 0) : vacantSphereCount π n = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ k _ ih =>
    rw [vacantSphereCount_def, Finset.card_eq_zero] at ih ⊢
    ext y; simp only [mem_vacantSphere_iff, Finset.notMem_empty, iff_false, not_and]
    intro hyd hvac
    have hy_ne : y ≠ root3 := by rintro rfl; rw [SimpleGraph.dist_self] at hyd; omega
    have := dist_root3_treeParent_add_one hy_ne
    have hp_mem : isTree_tree3.treeParent root3 y ∈ vacantSphere π k :=
      mem_vacantSphere_iff.mpr ⟨by omega, isVacantGeodesic_treeParent hy_ne hvac⟩
    rw [ih] at hp_mem; exact Finset.notMem_empty _ hp_mem

/-- Characterization of `vacantContainsRay` via positivity of `vacantSphereCount` at all
levels. -/
theorem vacantContainsRay_iff_forall_vacantSphereCount_pos (π : Measure Line3) :
    vacantContainsRay π ↔ ∀ n : ℕ, 0 < vacantSphereCount π (n + 1) := by
  classical
  have hroot_iff : vacantContainsRayThrough π root3 ↔ vacantContainsRay π :=
    ⟨fun ⟨ξ, hvac, _⟩ ↦ ⟨ξ, hvac⟩, fun ⟨ξ, hvac⟩ ↦ ⟨ξ, hvac, 0, ξ.apply_zero⟩⟩
  rw [← hroot_iff, vacantContainsRayThrough_iff_forall_sphere]
  simp only [SimpleGraph.dist_self, ge_iff_le, zero_le, forall_true_left,
    isTree_tree3.isAncestor_root, true_and, vacantSphereCount_def, Finset.card_pos]
  refine ⟨fun h n ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨u, hu, hvac⟩ := h (n + 1); exact ⟨u, Finset.mem_filter.mpr ⟨hu, hvac⟩⟩
  · cases N with
    | zero =>
      obtain ⟨u, hu⟩ := h 0; rw [mem_vacantSphere_iff] at hu
      refine ⟨root3, (isTree_tree3.mem_sphereFinset_iff).mpr
        (by rw [vertexLength_root3, SimpleGraph.dist_self]), ?_⟩
      rw [isVacantGeodesic_self_iff]
      exact (isVacantGeodesic_iff_forall_mem.mp hu.2) root3
        (isTree_tree3.uniquePath root3 u).start_mem_support
    | succ n =>
      obtain ⟨u, hu⟩ := h n; rw [vacantSphere, Finset.mem_filter] at hu; exact ⟨u, hu.1, hu.2⟩

/-- Measurability of the event `vacantContainsRay`. -/
theorem measurableSet_vacantContainsRay :
    MeasurableSet {π : Measure Line3 | vacantContainsRay π} := by
  have heq : {π : Measure Line3 | vacantContainsRay π} =
      ⋂ n : ℕ, {π : Measure Line3 | 0 < vacantSphereCount π (n + 1)} := by
    ext π; simp [vacantContainsRay_iff_forall_vacantSphereCount_pos]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ (measurable_vacantSphereCount (n + 1)) measurableSet_Ioi

/-- For $\alpha \ge \alpha_0 = 4 \ln 2$, almost surely the vacant set contains no ray starting at
`root3`. -/
theorem ae_not_vacantContainsRay_of_alphaCrit_le {α : ℝ} (hα : alphaCrit ≤ α) :
    ∀ᵐ π ∂linePoissonLaw α, ¬ vacantContainsRay π := by
  have hα0 : 0 ≤ α := alphaCrit_pos.le.trans hα
  have _ := isProbabilityMeasure_offspringLaw hα0
  have hlim_pgf : Tendsto (fun n ↦ (TauCeti.Probability.pgf id (offspringLaw α))^[n] 0)
      atTop (nhds 1) := by
    rw [← gwExtinctionProb_offspringLaw_eq_one_of_alphaCrit_le hα]
    exact ProbabilityTheory.tendsto_iterate_pgf_zero (offspringLaw α)
  let p := Real.exp (-α / 4)
  have hlim_zero : Tendsto
      (fun n ↦ (linePoissonLaw α).real {π : Measure Line3 | vacantSphereCount π (n + 1) = 0})
      atTop (nhds 1) := by
    rw [show (fun n ↦
        (linePoissonLaw α).real {π : Measure Line3 | vacantSphereCount π (n + 1) = 0}) =
        fun n ↦ (1 - p ^ 3) + p ^ 3 * ((1 - p) + p *
          ((TauCeti.Probability.pgf id (offspringLaw α))^[n] 0)) ^ 3 from
      funext (probReal_vacantSphereCount_eq_zero hα0)]
    have h1 : (1 - p ^ 3) + p ^ 3 * ((1 - p) + p * 1) ^ 3 = 1 := by ring
    conv_rhs => rw [← h1]
    exact ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - p ^ 3) + p ^ 3 * ((1 - p) + p * t) ^ 3).tendsto 1).comp hlim_pgf
  let ExtEvent : Set (Measure Line3) := {π | ¬ vacantContainsRay π}
  have hExt_meas : MeasurableSet ExtEvent := measurableSet_vacantContainsRay.compl
  have hsub : ∀ n : ℕ, {π : Measure Line3 | vacantSphereCount π (n + 1) = 0} ⊆ ExtEvent := by
    intro n π (hn : vacantSphereCount π (n + 1) = 0) hray
    exact absurd hn ((vacantContainsRay_iff_forall_vacantSphereCount_pos π).mp hray n).ne'
  have hprob_one : (linePoissonLaw α).real ExtEvent = 1 :=
    le_antisymm
      ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
      (le_of_tendsto hlim_zero (Filter.Eventually.of_forall fun n ↦
        measureReal_mono (hsub n) (measure_ne_top (linePoissonLaw α) _)))
  have hcompl_eq : {π | ¬ ¬ vacantContainsRay π} = ExtEventᶜ := by ext π; simp [ExtEvent]
  rw [ae_iff, hcompl_eq, measure_compl hExt_meas (measure_ne_top _ _), measure_univ]
  have henn_one : linePoissonLaw α ExtEvent = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hprob_one,
      ENNReal.ofReal_one]
  rw [henn_one, tsub_self]

/-- For $\alpha \ge \alpha_0 = 4 \ln 2$, almost surely the vacant set $\mathcal{V}(\Pi)$ contains
no infinite geodesic half-line. -/
theorem ae_not_vacantContainsHalfLine_of_alphaCrit_le {α : ℝ} (hα : alphaCrit ≤ α) :
    ∀ᵐ π ∂linePoissonLaw α, ¬ vacantContainsHalfLine π := by
  let HalfLineFrom (x₀ : Tree3) : Set (Measure Line3) :=
    {π | ∃ (x : ℕ → Tree3), x 0 = x₀ ∧
      (∀ i j : ℕ, tree3.dist (x i) (x j) = (i - j : ℤ).natAbs) ∧ ∀ n : ℕ, x n ∈ vacantSet π}
  have hroot_eq : HalfLineFrom root3 = {π : Measure Line3 | vacantContainsRay π} := by
    ext π
    change (∃ (x : ℕ → Tree3), x 0 = root3 ∧
      (∀ i j : ℕ, tree3.dist (x i) (x j) = (i - j : ℤ).natAbs) ∧ ∀ n : ℕ, x n ∈ vacantSet π) ↔
      ∃ ξ : Boundary3, ∀ n : ℕ, ξ n ∈ vacantSet π
    refine ⟨fun ⟨x, hx0, hdist, hvac⟩ ↦ ⟨⟨x, hx0,
      fun n ↦ tree3.dist_eq_one_iff_adj.mp (by rw [hdist]; omega),
      fun i j hij ↦ by
        have hd0 : tree3.dist (x i) (x j) = 0 := by rw [hij, SimpleGraph.dist_self]
        rw [hdist] at hd0; omega⟩, hvac⟩,
      fun ⟨ξ, hvac⟩ ↦ ⟨ξ.toFun, ξ.apply_zero, fun i j ↦ ?_, hvac⟩⟩
    wlog hij : i ≤ j generalizing i j
    · rw [SimpleGraph.dist_comm (G := tree3),
        show ((i : ℤ) - (j : ℤ)).natAbs = ((j : ℤ) - (i : ℤ)).natAbs by omega]
      exact this j i (Nat.le_of_not_ge hij)
    have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (ξ.isAncestor_apply_of_le hij)
    rw [← vertexLength_root3, ← vertexLength_root3, ξ.vertexLength_apply,
      ξ.vertexLength_apply] at hadd
    change i + tree3.dist (ξ.toFun i) (ξ.toFun j) = j at hadd; omega
  have hnull_x₀ : ∀ x₀ : Tree3, linePoissonLaw α (HalfLineFrom x₀) = 0 := by
    intro x₀
    obtain ⟨φ, hφr, _⟩ := exists_aut_pair_of_dist_eq
      (show tree3.dist root3 root3 = tree3.dist x₀ x₀ by simp only [SimpleGraph.dist_self])
    have hpre : (Measure.map (autLine φ)) ⁻¹' (HalfLineFrom x₀) = HalfLineFrom root3 := by
      ext π; simp only [Set.mem_preimage, HalfLineFrom, Set.mem_ofPred_eq]
      refine ⟨fun ⟨x, hx0, hdist, hvac⟩ ↦ ⟨fun n ↦ φ.symm (x n), ?_,
          fun i j ↦ by rw [φ.symm.dist_eq, hdist], fun n ↦ ?_⟩,
        fun ⟨x, hx0, hdist, hvac⟩ ↦ ⟨fun n ↦ φ (x n), ?_,
          fun i j ↦ by rw [φ.dist_eq, hdist], fun n ↦ ?_⟩⟩
      · dsimp only; rw [hx0]; exact φ.symm_apply_eq.mpr hφr.symm
      · have hn := hvac n; rw [← φ.apply_symm_apply (x n)] at hn
        exact (mem_vacantSet_map_autLine_iff φ π (φ.symm (x n))).mp hn
      · dsimp only; rw [hx0, hφr]
      · exact (mem_vacantSet_map_autLine_iff φ π (x n)).mpr (hvac n)
    have hmeas_x₀ : MeasurableSet (HalfLineFrom x₀) := by
      have hpre_symm : (Measure.map (autLine φ.symm)) ⁻¹' (HalfLineFrom root3) =
          HalfLineFrom x₀ := by
        ext π; rw [Set.mem_preimage, ← hpre, Set.mem_preimage,
          Measure.map_map (measurable_autLine φ) (measurable_autLine φ.symm),
          show autLine φ ∘ autLine φ.symm = id from funext fun ℓ ↦ line_ext_of_lineVerts
            (Set.ext fun z ↦ by
              simp only [Function.comp_apply, autLine_lineVerts, Set.mem_image,
                exists_exists_and_eq_and, RelIso.apply_symm_apply, exists_eq_right, id_eq]),
          Measure.map_id]
      rw [← hpre_symm, hroot_eq]
      exact (measurable_map_autLine φ.symm) measurableSet_vacantContainsRay
    rw [← map_autLine_linePoissonLaw α φ,
      Measure.map_apply_of_aemeasurable (measurable_map_autLine φ).aemeasurable hmeas_x₀,
      hpre, hroot_eq]
    have hray_null := ae_iff.mp (ae_not_vacantContainsRay_of_alphaCrit_le hα)
    rwa [show {a : Measure Line3 | ¬ ¬ vacantContainsRay a} =
      {π : Measure Line3 | vacantContainsRay π} by ext π; simp] at hray_null
  have _ : Countable Tree3 := isTree_tree3.countable_of_locallyFinite
  have hunion : {π : Measure Line3 | vacantContainsHalfLine π} =
      ⋃ x₀ : Tree3, HalfLineFrom x₀ := by
    ext π
    change (∃ (x : ℕ → Tree3),
      (∀ i j : ℕ, tree3.dist (x i) (x j) = (i - j : ℤ).natAbs) ∧ ∀ n : ℕ, x n ∈ vacantSet π) ↔
      π ∈ ⋃ x₀ : Tree3, HalfLineFrom x₀
    simp only [HalfLineFrom, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨x, hdist, hvac⟩ ↦ ⟨x 0, x, rfl, hdist, hvac⟩,
      fun ⟨_, x, _, hdist, hvac⟩ ↦ ⟨x, hdist, hvac⟩⟩
  rw [ae_iff, show {a : Measure Line3 | ¬ ¬ vacantContainsHalfLine a} =
    {π : Measure Line3 | vacantContainsHalfLine π} by ext π; simp, hunion]
  exact measure_iUnion_null hnull_x₀

end SubcriticalAndCritical

/-! ### 5. Supercritical Line Percolation ($0 < \alpha < \alpha_0$) -/

section Supercritical

private lemma probReal_vacantContainsRay_pos_of_lt_alphaCrit {α : ℝ} (hα0 : 0 < α)
    (hα : α < alphaCrit) :
    0 < (linePoissonLaw α).real {π : Measure Line3 | vacantContainsRay π} := by
  have _ := isProbabilityMeasure_offspringLaw hα0.le
  have hp_gt : 1 / 2 < Real.exp (-α / 4) := by
    rw [alphaCrit_def] at hα
    have h1 : Real.exp (-Real.log 2) < Real.exp (-α / 4) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1; linarith
  have _ : IsSupercriticalOffspring (offspringLaw α) :=
    { toHasFiniteOffspringMean := hasFiniteOffspringMean_offspringLaw hα0.le
      one_lt_offspringMean := by rw [offspringMean_offspringLaw hα0.le]; linarith }
  let q := gwExtinctionProb (offspringLaw α)
  have hq_lt : q < 1 := gwExtinctionProb_lt_one_of_isSupercriticalOffspring (offspringLaw α)
  have hq_nonneg : 0 ≤ q := (gwExtinctionProb_mem_Icc (offspringLaw α)).1
  let p := Real.exp (-α / 4)
  have hp_pos : 0 < p := Real.exp_pos _; have hp1 : p ≤ 1 := exp_neg_quarter_le_one hα0.le
  have hbase_nonneg : 0 ≤ (1 - p) + p * q := by nlinarith
  have hbase_lt : (1 - p) + p * q < 1 := by nlinarith
  have hcube_lt : ((1 - p) + p * q) ^ 3 < 1 := by nlinarith [sq_nonneg ((1 - p) + p * q)]
  let qTree := (1 - p ^ 3) + p ^ 3 * ((1 - p) + p * q) ^ 3
  have hqTree_lt : qTree < 1 := by have : 0 < p ^ 3 := pow_pos hp_pos 3; nlinarith
  have hlim_zero : Tendsto
      (fun n ↦ (linePoissonLaw α).real {π : Measure Line3 | vacantSphereCount π (n + 1) = 0})
      atTop (nhds qTree) := by
    rw [funext (probReal_vacantSphereCount_eq_zero hα0.le)]
    exact ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - p ^ 3) + p ^ 3 * ((1 - p) + p * t) ^ 3).tendsto q).comp
      (ProbabilityTheory.tendsto_iterate_pgf_zero (offspringLaw α))
  let ExtEvent : Set (Measure Line3) := {π | ¬ vacantContainsRay π}
  have hExt_eq : ExtEvent = ⋃ n : ℕ, {π : Measure Line3 | vacantSphereCount π (n + 1) = 0} := by
    ext π; simp only [ExtEvent, vacantContainsRay_iff_forall_vacantSphereCount_pos,
      Set.mem_ofPred_eq, not_forall, not_lt, Nat.le_zero, Set.mem_iUnion]
  have hlim_union : Tendsto
      (fun n ↦ (linePoissonLaw α).real {π : Measure Line3 | vacantSphereCount π (n + 1) = 0})
      atTop (nhds ((linePoissonLaw α).real ExtEvent)) := by
    rw [hExt_eq]; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (μ := linePoissonLaw α) fun _ _ hmn _ hm ↦
        vacantSphereCount_eq_zero_mono (Nat.add_le_add_right hmn 1) hm)
  rw [show {π : Measure Line3 | vacantContainsRay π} = ExtEventᶜ by ext π; simp [ExtEvent],
    probReal_compl_eq_one_sub (hExt_eq ▸ MeasurableSet.iUnion fun n ↦
      (measurable_vacantSphereCount (n + 1)) (measurableSet_singleton 0)),
    tendsto_nhds_unique hlim_union hlim_zero]
  linarith

private lemma isAutLineInvariant_vacantContainsLine :
    isAutLineInvariant {π : Measure Line3 | vacantContainsLine π} := by
  intro φ; ext π
  change (∃ ℓ : Line3, (lineVerts ℓ : Set Tree3) ⊆ vacantSet (Measure.map (autLine φ) π)) ↔
    ∃ ℓ : Line3, (lineVerts ℓ : Set Tree3) ⊆ vacantSet π
  refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ⟨autLine φ.symm ℓ, fun z hz ↦ ?_⟩,
    fun ⟨ℓ, hℓ⟩ ↦ ⟨autLine φ ℓ, fun z hz ↦ ?_⟩⟩
  · rw [autLine_lineVerts] at hz; obtain ⟨w, hwℓ, rfl⟩ := hz
    have hw := hℓ hwℓ; rw [← φ.apply_symm_apply w] at hw
    exact (mem_vacantSet_map_autLine_iff φ π (φ.symm w)).mp hw
  · rw [autLine_lineVerts] at hz; obtain ⟨w, hwℓ, rfl⟩ := hz
    exact (mem_vacantSet_map_autLine_iff φ π w).mpr (hℓ hwℓ)

/-- For $0 < \alpha < \alpha_0 = 4 \ln 2$, almost surely the vacant set $\mathcal{V}(\Pi)$
contains a bi-infinite line. -/
theorem ae_vacantContainsLine_of_lt_alphaCrit {α : ℝ} (hα0 : 0 < α) (hα : α < alphaCrit) :
    ∀ᵐ π ∂linePoissonLaw α, vacantContainsLine π := by
  classical
  have hδ := probReal_vacantContainsRay_pos_of_lt_alphaCrit hα0 hα
  obtain ⟨w₁, w₂, w₃, hw12, _, _, hch_root⟩ := exists_three_children_root3
  have hw₁_child : isTree_tree3.IsChild root3 root3 w₁ :=
    (isTree_tree3.mem_childrenFinset_iff).mp (hch_root ▸ Finset.mem_insert_self _ _)
  have hw₂_child : isTree_tree3.IsChild root3 root3 w₂ :=
    (isTree_tree3.mem_childrenFinset_iff).mp
      (hch_root ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hw₃_child : isTree_tree3.IsChild root3 root3 w₃ :=
    (isTree_tree3.mem_childrenFinset_iff).mp (hch_root ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hray_union : {π : Measure Line3 | vacantContainsRay π} ⊆
      {π | vacantContainsRayThrough π w₁} ∪
        ({π | vacantContainsRayThrough π w₂} ∪ {π | vacantContainsRayThrough π w₃}) := by
    rintro π ⟨ξ, hξ_vac⟩
    have h1_mem : ξ 1 ∈ isTree_tree3.childrenFinset root3 root3 :=
      (isTree_tree3.mem_childrenFinset_iff).mpr (by simpa using ξ.isChild_succ 0)
    rw [hch_root, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h1_mem
    rcases h1_mem with h1 | h2 | h3
    · exact Or.inl ⟨ξ, hξ_vac, 1, h1⟩
    · exact Or.inr (Or.inl ⟨ξ, hξ_vac, 1, h2⟩)
    · exact Or.inr (Or.inr ⟨ξ, hξ_vac, 1, h3⟩)
  have hsym12 : (linePoissonLaw α).real {π | vacantContainsRayThrough π w₁} =
      (linePoissonLaw α).real {π | vacantContainsRayThrough π w₂} := by
    simp only [measureReal_def, prob_vacantContainsRayThrough_eq_of_isChild α hw₁_child hw₂_child]
  have hsym13 : (linePoissonLaw α).real {π | vacantContainsRayThrough π w₁} =
      (linePoissonLaw α).real {π | vacantContainsRayThrough π w₃} := by
    simp only [measureReal_def, prob_vacantContainsRayThrough_eq_of_isChild α hw₁_child hw₃_child]
  have hδ_le : (linePoissonLaw α).real {π : Measure Line3 | vacantContainsRay π} ≤
      3 * (linePoissonLaw α).real {π | vacantContainsRayThrough π w₁} := by
    have := (measureReal_mono hray_union (measure_ne_top (linePoissonLaw α) _)).trans
      (measureReal_union_le (μ := linePoissonLaw α) _ _)
    have := measureReal_union_le (μ := linePoissonLaw α)
      {π | vacantContainsRayThrough π w₂} {π | vacantContainsRayThrough π w₃}
    linarith
  have hw₁_pos : 0 < (linePoissonLaw α).real {π | vacantContainsRayThrough π w₁} := by linarith
  have hw₂_pos : 0 < (linePoissonLaw α).real {π | vacantContainsRayThrough π w₂} := by linarith
  let ApproxRay (w : Tree3) (N : ℕ) : Set (Measure Line3) :=
    {π | ∃ u ∈ isTree_tree3.sphereFinset root3 (N + 1),
      isTree_tree3.IsAncestor root3 w u ∧ isVacantGeodesic π root3 u}
  have hApprox_meas : ∀ w N, MeasurableSet (ApproxRay w N) := by
    intro w N
    have heq : ApproxRay w N = ⋃ u ∈ isTree_tree3.sphereFinset root3 (N + 1),
        if isTree_tree3.IsAncestor root3 w u then {π | isVacantGeodesic π root3 u} else ∅ := by
      ext π; simp only [ApproxRay, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
      split_ifs with hanc
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨hanc, h⟩⟩
      · exact ⟨fun h ↦ False.elim (hanc h.1), fun h ↦ False.elim h⟩
    rw [heq]; refine Finset.measurableSet_biUnion _ fun u _ ↦ ?_
    split_ifs
    · exact measurableSet_isVacantGeodesic root3 u
    · exact MeasurableSet.empty
  have hApprox_anti : ∀ {w : Tree3}, isTree_tree3.IsChild root3 root3 w →
      Antitone (ApproxRay w) := by
    intro w hw M N hMN
    induction N, hMN using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih =>
      intro π ⟨v, hv_sph, hv_anc, hv_vac⟩
      have hv_d := dist_root3_eq_of_mem_sphere hv_sph
      have hv_ne : v ≠ root3 := by rintro rfl; rw [SimpleGraph.dist_self] at hv_d; omega
      let p := isTree_tree3.treeParent root3 v
      have hp_d : tree3.dist root3 p = k + 1 := by
        have h1 := dist_root3_treeParent_add_one hv_ne
        change tree3.dist root3 p + 1 = tree3.dist root3 v at h1
        omega
      have hw_d := dist_root3_eq_one_of_isChild_root3 hw
      have hp_anc : isTree_tree3.IsAncestor root3 w p := by
        have hup := isTree_tree3.uniquePath_append_of_mem_support
          (isTree_tree3.treeParent_isAncestor hv_ne)
        have hstep : isTree_tree3.uniquePath p v =
            Walk.cons (isTree_tree3.adj_treeParent hv_ne) Walk.nil :=
          (isTree_tree3.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by
            simp only [Walk.support_nil, List.mem_singleton]
            exact (isTree_tree3.adj_treeParent hv_ne).ne))).symm
        have hw_mem : w ∈ (isTree_tree3.uniquePath root3 v).support := hv_anc
        rw [← hup, hstep, Walk.support_append] at hw_mem
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
          List.mem_singleton] at hw_mem
        rcases hw_mem with h1 | rfl
        · exact h1
        · omega
      exact ih ⟨p,
        (isTree_tree3.mem_sphereFinset_iff).mpr (by rw [vertexLength_root3]; exact hp_d),
        hp_anc, isVacantGeodesic_treeParent hv_ne hv_vac⟩
  have hApprox_iInter : ∀ {w : Tree3}, isTree_tree3.IsChild root3 root3 w →
      (⋂ N : ℕ, ApproxRay w N) = {π | vacantContainsRayThrough π w} := by
    intro w hw; have hw_d := dist_root3_eq_one_of_isChild_root3 hw; ext π
    simp only [Set.mem_iInter, ApproxRay, Set.mem_ofPred_eq,
      vacantContainsRayThrough_iff_forall_sphere, hw_d]
    exact ⟨fun hall N hN ↦ by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN; simpa [Nat.add_comm] using hall M,
      fun hall N ↦ hall (N + 1) (by omega)⟩
  have hfkg : ∀ N : ℕ,
      (linePoissonLaw α).real (ApproxRay w₁ N) * (linePoissonLaw α).real (ApproxRay w₂ N) ≤
        (linePoissonLaw α).real (ApproxRay w₁ N ∩ ApproxRay w₂ N) := by
    intro N
    let P_fn (w : Tree3) (cfg : isTree_tree3.ballFinset root3 (N + 1) → Bool) : Prop :=
      ∃ u ∈ isTree_tree3.sphereFinset root3 (N + 1), isTree_tree3.IsAncestor root3 w u ∧
        ∀ (z : Tree3) (hz : z ∈ isTree_tree3.ballFinset root3 (N + 1)),
          z ∈ (isTree_tree3.uniquePath root3 u).support → cfg ⟨z, hz⟩ = true
    have hP_mono : ∀ w, Monotone (P_fn w) := by
      intro w cfg₁ cfg₂ hle ⟨u, hu_sph, hanc, hvac⟩
      refine ⟨u, hu_sph, hanc, fun z hz hz_supp ↦ ?_⟩
      have h1 : cfg₁ ⟨z, hz⟩ = true := hvac z hz hz_supp
      have h2 : cfg₁ ⟨z, hz⟩ ≤ cfg₂ ⟨z, hz⟩ := hle ⟨z, hz⟩
      rw [h1] at h2; exact Bool.eq_true_of_true_le h2
    have hP_eq : ∀ w,
        {π : Measure Line3 |
          P_fn w (fun x ↦ @decide (x.1 ∈ vacantSet π) (Classical.propDecidable _))} =
        ApproxRay w N := by
      intro w; ext π; simp only [P_fn, ApproxRay, Set.mem_ofPred_eq]
      refine exists_congr fun u ↦ and_congr_right fun hu_sph ↦ and_congr_right fun _ ↦ ?_
      rw [isVacantGeodesic_iff_forall_mem]
      refine ⟨fun h z hz_supp ↦ decide_eq_true_eq.mp (h z (by
          rw [isTree_tree3.mem_ballFinset_iff, vertexLength_root3]
          have := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hz_supp
          have := dist_root3_eq_of_mem_sphere hu_sph; omega) hz_supp),
        fun h z _ hz_supp ↦ decide_eq_true_eq.mpr (h z hz_supp)⟩
    have h := linePoissonLaw_real_mul_le_inter_of_monotone_ball α (N + 1)
      (hP_mono w₁) (hP_mono w₂)
    rwa [hP_eq w₁, hP_eq w₂] at h
  have hlower : ∀ N : ℕ,
      (linePoissonLaw α).real {π | vacantContainsRayThrough π w₁} *
        (linePoissonLaw α).real {π | vacantContainsRayThrough π w₂} ≤
        (linePoissonLaw α).real (ApproxRay w₁ N ∩ ApproxRay w₂ N) := by
    intro N
    have hsub₁ : {π | vacantContainsRayThrough π w₁} ⊆ ApproxRay w₁ N := by
      rw [← hApprox_iInter hw₁_child]; exact Set.iInter_subset _ N
    have hsub₂ : {π | vacantContainsRayThrough π w₂} ⊆ ApproxRay w₂ N := by
      rw [← hApprox_iInter hw₂_child]; exact Set.iInter_subset _ N
    exact (mul_le_mul (measureReal_mono hsub₁ (measure_ne_top _ _))
      (measureReal_mono hsub₂ (measure_ne_top _ _))
      measureReal_nonneg measureReal_nonneg).trans (hfkg N)
  have hlim_inter : Tendsto
      (fun N ↦ (linePoissonLaw α).real (ApproxRay w₁ N ∩ ApproxRay w₂ N))
      atTop (nhds ((linePoissonLaw α).real
        ({π | vacantContainsRayThrough π w₁} ∩ {π | vacantContainsRayThrough π w₂}))) := by
    have hinter_eq : (⋂ N : ℕ, (ApproxRay w₁ N ∩ ApproxRay w₂ N)) =
        {π | vacantContainsRayThrough π w₁} ∩ {π | vacantContainsRayThrough π w₂} := by
      rw [Set.iInter_inter_distrib, hApprox_iInter hw₁_child, hApprox_iInter hw₂_child]
    rw [← hinter_eq]; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop
        (fun N ↦ ((hApprox_meas w₁ N).inter (hApprox_meas w₂ N)).nullMeasurableSet)
        (fun M N hMN ↦ Set.inter_subset_inter (hApprox_anti hw₁_child hMN)
          (hApprox_anti hw₂_child hMN)) ⟨0, measure_ne_top _ _⟩)
  have hinter_pos : 0 < (linePoissonLaw α).real
      ({π | vacantContainsRayThrough π w₁} ∩ {π | vacantContainsRayThrough π w₂}) :=
    (mul_pos hw₁_pos hw₂_pos).trans_le
      (ge_of_tendsto hlim_inter (Filter.Eventually.of_forall hlower))
  have hline_pos : 0 < (linePoissonLaw α).real {π : Measure Line3 | vacantContainsLine π} :=
    hinter_pos.trans_le (measureReal_mono (fun _ ⟨h1, h2⟩ ↦
      vacantContainsLine_of_rayThrough_children hw₁_child hw₂_child hw12 h1 h2)
      (measure_ne_top _ _))
  have hmeas_one : linePoissonLaw α {π : Measure Line3 | vacantContainsLine π} = 1 := by
    rcases isInvariantEvent_measure_zero_or_one hα0.le
      measurableSet_vacantContainsLine isAutLineInvariant_vacantContainsLine with h0 | h1
    · exfalso; rw [measureReal_def, h0, ENNReal.toReal_zero] at hline_pos
      exact lt_irrefl 0 hline_pos
    · exact h1
  have hcompl_line : {a : Measure Line3 | ¬ vacantContainsLine a} =
      {π : Measure Line3 | vacantContainsLine π}ᶜ := rfl
  rw [ae_iff, hcompl_line, measure_compl measurableSet_vacantContainsLine (measure_ne_top _ _),
    measure_univ, hmeas_one, tsub_self]

end Supercritical

/-! ### 6. Main Result: Visibility Phase Transition -/

section MainTheorem

/-- **Visibility to infinity, despite obstacles**: for the Poisson process $\Pi$ on $\mathbb{L}$
with intensity $\alpha\mu$ ($\alpha > 0$) and critical threshold $\alpha_0 = 4 \ln 2$:
- if $\alpha < \alpha_0$, almost surely the vacant set $\mathcal{V}(\Pi)$ contains a bi-infinite
  line;
- if $\alpha \ge \alpha_0$, almost surely the vacant set $\mathcal{V}(\Pi)$ contains no infinite
  geodesic half-line. -/
theorem theorem_1_visibility {α : ℝ} (hα : 0 < α) :
    (α < alphaCrit → ∀ᵐ π ∂linePoissonLaw α, vacantContainsLine π) ∧
      (alphaCrit ≤ α → ∀ᵐ π ∂linePoissonLaw α, ¬ vacantContainsHalfLine π) :=
  ⟨fun hlt ↦ ae_vacantContainsLine_of_lt_alphaCrit hα hlt,
   fun hge ↦ ae_not_vacantContainsHalfLine_of_alphaCrit_le hge⟩

end MainTheorem

end Papers.arxiv_2310_09286
