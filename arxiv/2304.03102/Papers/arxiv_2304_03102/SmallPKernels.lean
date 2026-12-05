module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.Model
public import PaperLib.Probability.StatisticalMechanics.QuasilocalSpecification

/-!
# Small-Parameter Threshold, Tree Utilities, and Finite-Volume Kernels

Parameter threshold `p1Threshold`, tree-ball and cylinder-event utilities, and the finite-volume
approximating conditional second-layer kernels `approxVolKernel` with their Markov, exterior
measurability, properness, consistency, and finite-volume DLR properties under standard Lean
axioms.

## Main declarations

- `p1Threshold`: lower-threshold parameter $p_1(d_{\max}) = 1 / (2 (d_{\max} + 1))$.
- `ballFinset_mono`, `adj_mem_ballFinset_succ`, `closedNeighbor_subset_ballFinset_succ`,
  `exists_ballFinset_superset`: tree-ball monotonicity and covering utilities.
- `eq_of_measurable_cylinderEvents`, `continuous_of_measurable_cylinderEventsOn`,
  `compactSpace_secondLayerSpace`: cylinder-event measurability and compactness utilities.
- `condCylinder`, `approxVolKernel`: finite-volume conditional second-layer kernels on $B_n(\rho)$.
- `isMarkovKernel_approxVolKernel`, `approxVolKernel_ext_props`,
  `approxVolKernel_proper_of_subset`, `approxVolKernel_consistent`,
  `approxVolKernel_dlr_of_subset`: structural properties of `approxVolKernel`.

## Source correspondence

Formalizes the small-$p$ threshold and finite-volume conditional kernel setup used in the proof of
Theorem 1 (`thm: NonGibbsGeneral`, part (a)) in `main.tex`
(`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

section ThresholdAndTreeUtilities

/-- Lower-threshold parameter `1 / (2 * (dMax + 1))` for the small-parameter quasilocal regime. -/
noncomputable def p1Threshold (dMax : ℕ) : ℝ := 1 / (2 * ((dMax : ℝ) + 1))

/-- Definitional unfolding of `p1Threshold`. -/
theorem p1Threshold_def (dMax : ℕ) :
    p1Threshold dMax = 1 / (2 * ((dMax : ℝ) + 1)) := by rfl

/-- Positivity of `p1Threshold dMax` for every `dMax : ℕ`. -/
theorem p1Threshold_pos (dMax : ℕ) : 0 < p1Threshold dMax := by
  rw [p1Threshold_def]; positivity

/-- `p1Threshold dMax` is at most `1 / 2` for every `dMax : ℕ`. -/
theorem p1Threshold_le_half (dMax : ℕ) : p1Threshold dMax ≤ 1 / 2 := by
  rw [p1Threshold_def, one_div_le_one_div (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) dMax]

/-- `p1Threshold dMax` is strictly less than `1`. -/
theorem p1Threshold_lt_one (dMax : ℕ) : p1Threshold dMax < 1 :=
  (p1Threshold_le_half dMax).trans_lt (by norm_num)

/-- If `p < p1Threshold dMax`, then `(dMax + 1) * p < 1 / 2`. -/
theorem dMax_add_one_mul_lt_half {dMax : ℕ} {p : ℝ} (hp : p < p1Threshold dMax) :
    ((dMax : ℝ) + 1) * p < 1 / 2 := by
  rw [p1Threshold_def] at hp; have hd : (0 : ℝ) < (dMax : ℝ) + 1 := by positivity
  calc ((dMax : ℝ) + 1) * p
    _ < ((dMax : ℝ) + 1) * (1 / (2 * ((dMax : ℝ) + 1))) := mul_lt_mul_of_pos_left hp hd
    _ = 1 / 2 := by field_simp [hd.ne']

/-- Membership in `Set.Ioo 0 (p1Threshold dMax)` implies membership in `Set.Ioo 0 1`. -/
theorem mem_Ioo_zero_one_of_mem_p1Threshold {dMax : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) : p ∈ Set.Ioo 0 1 :=
  ⟨hp.1, hp.2.trans (p1Threshold_lt_one dMax)⟩

/-- Monotonicity of tree balls `hG.ballFinset ρ` in the radius. -/
theorem ballFinset_mono {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {m n : ℕ} (hmn : m ≤ n) : hG.ballFinset ρ m ⊆ hG.ballFinset ρ n := fun _ hx ↦ by
  rw [hG.mem_ballFinset_iff] at hx ⊢; exact hx.trans hmn

/-- A neighbor of a vertex in `hG.ballFinset ρ n` lies in `hG.ballFinset ρ (n + 1)`. -/
theorem adj_mem_ballFinset_succ {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {ρ u v : V} {n : ℕ} (hu : u ∈ hG.ballFinset ρ n) (huv : G.Adj u v) :
    v ∈ hG.ballFinset ρ (n + 1) := by
  rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def] at hu ⊢
  rcases adj_dist_cases hG (ρ := ρ) huv with h | h <;> omega

/-- The closed neighborhood of a vertex in `hG.ballFinset ρ n` lies in `hG.ballFinset ρ (n + 1)`. -/
theorem closedNeighbor_subset_ballFinset_succ {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] {ρ u : V} {n : ℕ}
    (hu : u ∈ hG.ballFinset ρ n) :
    insert u (G.neighborFinset u) ⊆ hG.ballFinset ρ (n + 1) := fun _ hv ↦ by
  rcases Finset.mem_insert.mp hv with rfl | hv_nb
  · exact ballFinset_mono hG ρ (Nat.le_succ n) hu
  · exact adj_mem_ballFinset_succ hG hu ((G.mem_neighborFinset u _).mp hv_nb)

/-- Every finite vertex set is eventually contained in `hG.ballFinset ρ n`. -/
theorem exists_ballFinset_superset {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) (F : Finset V) :
    ∃ R : ℕ, ∀ n ≥ R, F ⊆ hG.ballFinset ρ n := by
  refine ⟨F.sup (G.dist ρ), fun n hn x hx ↦ ?_⟩
  rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def]; exact (Finset.le_sup hx).trans hn

private lemma eq_of_measurable_comap {α β : Type*} [MeasurableSpace β] {f : α → ℝ}
    {g : α → β} (hf : Measurable[MeasurableSpace.comap g inferInstance] f) {x y : α}
    (hxy : g x = g y) : f x = f y := by
  obtain ⟨B, _, hB⟩ :=
    MeasurableSpace.measurableSet_comap.mp (hf (measurableSet_singleton (f x)))
  have hx : g x ∈ B := by rw [← Set.mem_preimage, hB]; rfl
  rw [hxy, ← Set.mem_preimage, hB] at hx; exact (Set.mem_singleton_iff.mp hx).symm

/-- A function measurable with respect to `cylinderEvents Δ` depends only on coordinates in `Δ`. -/
theorem eq_of_measurable_cylinderEvents {V : Type*} {Δ : Set V} {f : (V → Bool) → ℝ}
    (hf : Measurable[cylinderEvents Δ] f) {η ζ : V → Bool} (heq : ∀ k ∈ Δ, η k = ζ k) :
    f η = f ζ := by
  have hf' : @Measurable (V → Bool) ℝ
      (MeasurableSpace.comap (fun (σ : V → Bool) (k : Δ) ↦ σ k.1) inferInstance)
      inferInstance f := by
    rw [cylinderEvents_eq_comap_restrict] at hf
    exact hf
  exact eq_of_measurable_comap hf' (funext fun k ↦ heq k.1 k.2)

private lemma mem_iff_of_cylinderEventsOn {V : Type*} {G : SimpleGraph V} {Δ : Set V}
    {B : Set (secondLayerSpace G)}
    (hB : MeasurableSet[cylinderEventsOn (secondLayerSpace G) Δ] B)
    {η ζ : secondLayerSpace G} (heq : ∀ k ∈ Δ, η.1 k = ζ.1 k) : η ∈ B ↔ ζ ∈ B := by
  have hf : @Measurable (secondLayerSpace G) ℝ
      (MeasurableSpace.comap (fun (ω : secondLayerSpace G) (k : Δ) ↦ ω.1 k.1) inferInstance)
      inferInstance (B.indicator fun _ ↦ (1 : ℝ)) := by
    have hBi : @Measurable (secondLayerSpace G) ℝ
        (cylinderEventsOn (secondLayerSpace G) Δ) inferInstance (B.indicator fun _ ↦ (1 : ℝ)) :=
      @Measurable.indicator (secondLayerSpace G) ℝ _ _
        (cylinderEventsOn (secondLayerSpace G) Δ) _ _
        (@measurable_const ℝ (secondLayerSpace G) _ (cylinderEventsOn (secondLayerSpace G) Δ) 1) hB
    rw [cylinderEventsOn_eq_comap_restrict] at hBi; exact hBi
  have h := eq_of_measurable_comap hf (funext fun k ↦ heq k.1 k.2)
  by_cases h1 : η ∈ B <;> by_cases h2 : ζ ∈ B <;> simp [h1, h2] at h ⊢

/-- Any real-valued function on `secondLayerSpace G` measurable with respect to a finite cylinder
sigma-algebra is continuous. -/
theorem continuous_of_measurable_cylinderEventsOn {V : Type*} {G : SimpleGraph V}
    {Δ : Finset V} {f : secondLayerSpace G → ℝ}
    (hf : Measurable[cylinderEventsOn (secondLayerSpace G) (Δ : Set V)] f) : Continuous f := by
  classical
  let res : secondLayerSpace G → (Δ → Bool) := fun ω k ↦ ω.1 k.1
  let g : (Δ → Bool) → ℝ := fun v ↦
    if h : ∃ ω : secondLayerSpace G, res ω = v then f h.choose else 0
  have hf' : Measurable[MeasurableSpace.comap res inferInstance] f :=
    cylinderEventsOn_eq_comap_restrict (secondLayerSpace G) (Δ : Set V) ▸ hf
  have hfg : f = g ∘ res := by
    ext ω; dsimp [g]; split_ifs with hex
    · exact eq_of_measurable_comap hf' hex.choose_spec.symm
    · exact absurd ⟨ω, rfl⟩ hex
  rw [hfg]
  exact (continuous_of_discreteTopology (f := g)).comp
    (continuous_pi fun k ↦ (continuous_apply k.1).comp continuous_subtype_val)

/-- On any locally finite graph, the second-layer configuration space is compact. -/
theorem compactSpace_secondLayerSpace {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] :
    CompactSpace (secondLayerSpace G) :=
  isCompact_iff_compactSpace.mp (isClosed_secondLayerSpace G).isCompact

end ThresholdAndTreeUtilities

section FiniteVolumeApproxKernel

/-- First-layer configurations whose image under `removeIsolated G` agrees with `η'` on
`B_n(ρ) \ Λ`. -/
noncomputable def condCylinder {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    Set (V → Bool) :=
  { σ | ∀ u ∈ hG.ballFinset ρ n \ Λ, removeIsolated G σ u = η'.1 u }

/-- Definitional unfolding of `condCylinder`. -/
theorem condCylinder_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    condCylinder hG ρ Λ η' n =
      { σ | ∀ u ∈ hG.ballFinset ρ n \ Λ, removeIsolated G σ u = η'.1 u } := by rfl

/-- Membership characterization for `condCylinder`. -/
@[simp]
theorem mem_condCylinder_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {ρ : V} {Λ : Finset V} {η' : secondLayerSpace G} {n : ℕ}
    {σ : V → Bool} :
    σ ∈ condCylinder hG ρ Λ η' n ↔
      ∀ u ∈ hG.ballFinset ρ n \ Λ, removeIsolated G σ u = η'.1 u := by rfl

/-- `condCylinder hG ρ Λ η' n` is measurable. -/
theorem measurableSet_condCylinder {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    MeasurableSet (condCylinder hG ρ Λ η' n) := by
  rw [show condCylinder hG ρ Λ η' n =
      ⋂ u ∈ hG.ballFinset ρ n \ Λ, { σ : V → Bool | removeIsolated G σ u = η'.1 u } from by
    ext σ; simp]
  exact Finset.measurableSet_biInter _ fun u _ ↦
    (measurableSet_singleton _).preimage
      ((measurable_pi_apply u).comp (measurable_removeIsolated G))

/-- For `p ∈ (0, 1)`, `condCylinder hG ρ Λ η' n` has strictly positive `bernoulliField` measure. -/
theorem bernoulliField_condCylinder_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    0 < bernoulliField V p (condCylinder hG ρ Λ η' n) := by
  have hsub : { σ : V → Bool | ∀ x ∈ hG.ballFinset ρ (n + 1), σ x = η'.1 x } ⊆
      condCylinder hG ρ Λ η' n := fun σ hσ u hu ↦ by
    have hnb : ∀ y ∈ insert u (G.neighborFinset u), σ y = η'.1 y := fun y hy ↦
      hσ y (closedNeighbor_subset_ballFinset_succ hG (Finset.mem_sdiff.mp hu).1 hy)
    rw [removeIsolated_depends_on_closedNeighbor G hnb, removeIsolated_eq_self_of_mem G η'.2]
  exact lt_of_lt_of_le (bernoulliField_cylinder_pos hp (hG.ballFinset ρ (n + 1)) η'.1)
    (measure_mono hsub)

private noncomputable def condCylinderRestrict {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (n : ℕ)
    (v : ↥(hG.ballFinset ρ n \ Λ) → Bool) : Set (V → Bool) :=
  { σ | ∀ u : ↥(hG.ballFinset ρ n \ Λ), removeIsolated G σ u.1 = v u }

private lemma condCylinder_eq_restrict {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    condCylinder hG ρ Λ η' n =
      condCylinderRestrict hG ρ Λ n (fun u : ↥(hG.ballFinset ρ n \ Λ) ↦ η'.1 u.1) := by
  ext σ; simp [condCylinder, condCylinderRestrict]

/-- Finite-volume conditional second-layer Markov kernel on `B_n(ρ)`. -/
noncomputable def approxVolKernel {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (n : ℕ) :
    Kernel (secondLayerSpace G) (secondLayerSpace G) where
  toFun η' := (ProbabilityTheory.cond (bernoulliField V p)
    (condCylinder hG ρ Λ η' n)).map (removeIsolatedMap G)
  measurable' := by
    let proj : secondLayerSpace G → (↥(hG.ballFinset ρ n \ Λ) → Bool) :=
      fun η' u ↦ η'.1 u.1
    let g : (↥(hG.ballFinset ρ n \ Λ) → Bool) → Measure (secondLayerSpace G) := fun v ↦
      (ProbabilityTheory.cond (bernoulliField V p)
        (condCylinderRestrict hG ρ Λ n v)).map (removeIsolatedMap G)
    rw [show (fun η' : secondLayerSpace G ↦
        (ProbabilityTheory.cond (bernoulliField V p)
          (condCylinder hG ρ Λ η' n)).map (removeIsolatedMap G)) = g ∘ proj from by
      ext1 η'; dsimp [g, proj]; rw [condCylinder_eq_restrict]]
    exact Measurable.of_discrete.comp
      (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1).comp measurable_subtype_coe)

/-- Pointwise evaluation of `approxVolKernel`. -/
theorem approxVolKernel_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (n : ℕ)
    (η' : secondLayerSpace G) :
    approxVolKernel p hG ρ Λ n η' =
      (ProbabilityTheory.cond (bernoulliField V p)
        (condCylinder hG ρ Λ η' n)).map (removeIsolatedMap G) := by rfl

/-- For `p ∈ (0, 1)`, `approxVolKernel p hG ρ Λ n` is a Markov kernel. -/
theorem isMarkovKernel_approxVolKernel {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V)
    (n : ℕ) : IsMarkovKernel (approxVolKernel p hG ρ Λ n) := by
  refine ⟨fun η' ↦ ?_⟩
  rw [approxVolKernel_apply]
  have : IsProbabilityMeasure
      (ProbabilityTheory.cond (bernoulliField V p) (condCylinder hG ρ Λ η' n)) :=
    ProbabilityTheory.cond_isProbabilityMeasure
      (bernoulliField_condCylinder_pos hG ρ hp Λ η' n).ne'
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_removeIsolatedMap G).aemeasurable).mpr this

/-- Exterior measurability and continuity of `approxVolKernel` evaluated on any event `A`. -/
theorem approxVolKernel_ext_props {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (n : ℕ)
    (A : Set (secondLayerSpace G)) :
    Measurable[cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ]
        (fun η' ↦ approxVolKernel p hG ρ Λ n η' A) ∧
      Continuous (fun η' ↦ (approxVolKernel p hG ρ Λ n η').real A) := by
  let proj : secondLayerSpace G → (↥(hG.ballFinset ρ n \ Λ) → Bool) := fun η' u ↦ η'.1 u.1
  let gA : (↥(hG.ballFinset ρ n \ Λ) → Bool) → ℝ≥0∞ := fun v ↦
    ((ProbabilityTheory.cond (bernoulliField V p)
      (condCylinderRestrict hG ρ Λ n v)).map (removeIsolatedMap G)) A
  have hfun : (fun η' ↦ approxVolKernel p hG ρ Λ n η' A) = gA ∘ proj := by
    ext η'; dsimp [gA, proj]; rw [approxVolKernel_apply, condCylinder_eq_restrict]
  have hproj_ext : @Measurable (secondLayerSpace G) (↥(hG.ballFinset ρ n \ Λ) → Bool)
      (cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ) inferInstance proj := by
    let resExt : secondLayerSpace G → (↥(Λ : Set V)ᶜ → Bool) := fun ω k ↦ ω.1 k.1
    let restr : (↥(Λ : Set V)ᶜ → Bool) → (↥(hG.ballFinset ρ n \ Λ) → Bool) :=
      fun w u ↦ w ⟨u.1, by simpa using (Finset.mem_sdiff.mp u.2).2⟩
    have hproj_comp : proj = restr ∘ resExt := rfl
    rw [cylinderEventsOn_eq_comap_restrict, hproj_comp]
    have hrestr : Measurable restr := measurable_pi_iff.mpr fun u ↦
      measurable_pi_apply (⟨u.1, by simpa using (Finset.mem_sdiff.mp u.2).2⟩ : ↥(Λ : Set V)ᶜ)
    exact @Measurable.comp (secondLayerSpace G) (↥(Λ : Set V)ᶜ → Bool)
      (↥(hG.ballFinset ρ n \ Λ) → Bool)
      (MeasurableSpace.comap resExt inferInstance) inferInstance inferInstance
      restr resExt hrestr
      (@measurable_iff_comap_le (secondLayerSpace G) (↥(Λ : Set V)ᶜ → Bool)
        (MeasurableSpace.comap resExt inferInstance) inferInstance resExt |>.mpr le_rfl)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    have hgA : Measurable gA := Measurable.of_discrete
    exact hgA.comp hproj_ext
  · rw [show (fun η' ↦ (approxVolKernel p hG ρ Λ n η').real A) =
        (fun v ↦ (gA v).toReal) ∘ proj from by
      ext η'; rw [measureReal_def]; exact congrArg ENNReal.toReal (congrFun hfun η')]
    exact (continuous_of_discreteTopology (f := fun v ↦ (gA v).toReal)).comp
      (continuous_pi fun u ↦ (continuous_apply u.1).comp continuous_subtype_val)

private lemma lintegral_cond_eq_measure_inter {α K : Type*} [MeasurableSpace α]
    [Finite K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (μ : Measure α) [IsFiniteMeasure μ] (ψ : α → K) (hψ : Measurable ψ)
    {E : Set α} (hE : MeasurableSet E) (C : Set K) :
    ∫⁻ σ in ψ ⁻¹' C, (μ[E | ψ ⁻¹' {ψ σ}]) ∂μ = μ (E ∩ ψ ⁻¹' C) := by
  classical
  let _ := Fintype.ofFinite K; let G : Finset K := Finset.univ.filter (· ∈ C)
  have hpre : ψ ⁻¹' C = ⋃ k ∈ G, ψ ⁻¹' {k} := by ext σ; simp [G]
  have hmeas_k : ∀ k : K, MeasurableSet (ψ ⁻¹' {k}) := fun k ↦ hψ (measurableSet_singleton k)
  have hdisj : (G : Set K).Pairwise (Function.onFun Disjoint fun k ↦ ψ ⁻¹' {k}) := by
    intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro σ h₁ h₂; exact hne (h₁.symm.trans h₂)
  have hdisj' : (G : Set K).Pairwise (Function.onFun Disjoint fun k ↦ E ∩ ψ ⁻¹' {k}) :=
    fun _ h₁ _ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hterm : ∀ k ∈ G,
      (∫⁻ σ, μ[E | ψ ⁻¹' {ψ σ}] ∂(μ.restrict (ψ ⁻¹' {k}))) = μ (E ∩ ψ ⁻¹' {k}) := fun k _ ↦ by
    have hae : ∀ᵐ σ ∂(μ.restrict (ψ ⁻¹' {k})), μ[E | ψ ⁻¹' {ψ σ}] = μ[E | ψ ⁻¹' {k}] :=
      (ae_restrict_mem (hmeas_k k)).mono fun σ hσ ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hσ; rw [hσ]
    rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ]
    by_cases hμ0 : μ (ψ ⁻¹' {k}) = 0
    · rw [hμ0, mul_zero]
      exact (le_antisymm ((measure_mono Set.inter_subset_right).trans hμ0.le) bot_le).symm
    · rw [ProbabilityTheory.cond_apply (hmeas_k k), mul_comm,
        ENNReal.mul_inv_cancel_left hμ0 (measure_ne_top μ _), Set.inter_comm]
  rw [hpre, Measure.restrict_biUnion_finset hdisj hmeas_k, lintegral_sum_measure, tsum_fintype,
    Finset.sum_coe_sort G (fun k ↦ ∫⁻ σ in ψ ⁻¹' {k}, μ[E | ψ ⁻¹' {ψ σ}] ∂μ),
    Finset.sum_congr rfl hterm, ← measure_biUnion_finset hdisj' fun k _ ↦ hE.inter (hmeas_k k),
    ← Set.inter_iUnion₂, ← hpre]

/-- Properness of `approxVolKernel` on cylinder events supported inside `B_n(ρ) \ Λ`. -/
theorem approxVolKernel_proper_of_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    {Λ W : Finset V} {n : ℕ} (hsub : (W : Set V) ⊆ (hG.ballFinset ρ n \ Λ : Finset V))
    {B : Set (secondLayerSpace G)}
    (hB : MeasurableSet[cylinderEventsOn (secondLayerSpace G) (W : Set V)] B)
    (ω' : secondLayerSpace G) :
    approxVolKernel p hG ρ Λ n ω' B = B.indicator 1 ω' := by
  have hB_amb := cylinderEventsOn_le (secondLayerSpace G) (W : Set V) B hB
  have hpos := bernoulliField_condCylinder_pos hG ρ hp Λ ω' n
  have hmem_iff : ∀ σ ∈ condCylinder hG ρ Λ ω' n, removeIsolatedMap G σ ∈ B ↔ ω' ∈ B :=
    fun σ hσ ↦ mem_iff_of_cylinderEventsOn hB fun k hk ↦ by
      simpa [coe_removeIsolatedMap] using hσ k (Finset.mem_coe.mp (hsub hk))
  rw [approxVolKernel_apply, Measure.map_apply (measurable_removeIsolatedMap G) hB_amb,
    ProbabilityTheory.cond_apply (measurableSet_condCylinder hG ρ Λ ω' n)]
  by_cases hω' : ω' ∈ B
  · rw [Set.inter_eq_left.mpr fun σ hσ ↦ (hmem_iff σ hσ).mpr hω',
      ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), Set.indicator_of_mem hω', Pi.one_apply]
  · have hinter : condCylinder hG ρ Λ ω' n ∩ (removeIsolatedMap G ⁻¹' B) = ∅ := by
      ext σ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hσ, hσB⟩; exact hω' ((hmem_iff σ hσ).mp hσB)
    rw [hinter, measure_empty, mul_zero, Set.indicator_of_notMem hω']

private lemma approxVolKernel_cond_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (n : ℕ) (σ : V → Bool) :
    condCylinder hG ρ Λ (removeIsolatedMap G σ) n =
      (fun τ : V → Bool ↦ fun u : ↥(hG.ballFinset ρ n \ Λ) ↦ removeIsolated G τ u.1) ⁻¹'
        {fun u : ↥(hG.ballFinset ρ n \ Λ) ↦ removeIsolated G σ u.1} := by
  ext τ; simp [mem_condCylinder_iff, funext_iff, Subtype.forall, coe_removeIsolatedMap]

/-- Consistency of `approxVolKernel` for nested finite volumes `Λ ⊆ Δ` at the same radius `n`. -/
theorem approxVolKernel_consistent {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    {Λ Δ : Finset V} (hΛΔ : Λ ⊆ Δ) (n : ℕ) {A : Set (secondLayerSpace G)}
    (hA : MeasurableSet A) (ω' : secondLayerSpace G) :
    ∫⁻ η', approxVolKernel p hG ρ Λ n η' A ∂(approxVolKernel p hG ρ Δ n ω') =
      approxVolKernel p hG ρ Δ n ω' A := by
  let ψ : (V → Bool) → (↥(hG.ballFinset ρ n \ Λ) → Bool) := fun σ u ↦ removeIsolated G σ u.1
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1).comp (measurable_removeIsolated G)
  let E : Set (V → Bool) := removeIsolatedMap G ⁻¹' A
  have hE : MeasurableSet E := (measurable_removeIsolatedMap G) hA
  let CΔ : Set (↥(hG.ballFinset ρ n \ Λ) → Bool) := { k | ∀ u (hu : u ∈ hG.ballFinset ρ n \ Δ),
    k ⟨u, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
      fun huΛ ↦ (Finset.mem_sdiff.mp hu).2 (hΛΔ huΛ)⟩⟩ = ω'.1 u }
  have hFΔ : condCylinder hG ρ Δ ω' n = ψ ⁻¹' CΔ := by ext σ; simp [ψ, CΔ]
  nth_rw 1 [approxVolKernel_apply]
  rw [lintegral_map (Kernel.measurable_coe (approxVolKernel p hG ρ Λ n) hA)
    (measurable_removeIsolatedMap G)]
  simp_rw [show ∀ σ : V → Bool, approxVolKernel p hG ρ Λ n (removeIsolatedMap G σ) A =
      (bernoulliField V p)[E | ψ ⁻¹' {ψ σ}] from fun σ ↦ by
    rw [approxVolKernel_apply, Measure.map_apply (measurable_removeIsolatedMap G) hA,
      approxVolKernel_cond_eq]]
  have _ := bernoulliField_condCylinder_pos hG ρ hp Δ ω' n
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, hFΔ,
    lintegral_cond_eq_measure_inter (bernoulliField V p) ψ hψ hE CΔ, ← hFΔ,
    approxVolKernel_apply, Measure.map_apply (measurable_removeIsolatedMap G) hA,
    ProbabilityTheory.cond_apply (measurableSet_condCylinder hG ρ Δ ω' n), Set.inter_comm]

/-- Finite-volume DLR compatibility of `secondLayerMeasure G p` with `approxVolKernel` on cylinder
events supported inside `B_n(ρ) \ Λ`. -/
theorem approxVolKernel_dlr_of_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : ℝ} (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {Λ W : Finset V} {n : ℕ}
    (hsub : (W : Set V) ⊆ (hG.ballFinset ρ n \ Λ : Finset V))
    {A B : Set (secondLayerSpace G)} (hA : MeasurableSet A)
    (hB : MeasurableSet[cylinderEventsOn (secondLayerSpace G) (W : Set V)] B) :
    secondLayerMeasure G p (A ∩ B) =
      ∫⁻ ω' in B, approxVolKernel p hG ρ Λ n ω' A ∂(secondLayerMeasure G p) := by
  let ψ : (V → Bool) → (↥(hG.ballFinset ρ n \ Λ) → Bool) := fun σ u ↦ removeIsolated G σ u.1
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1).comp (measurable_removeIsolated G)
  let E : Set (V → Bool) := removeIsolatedMap G ⁻¹' A
  have hE : MeasurableSet E := (measurable_removeIsolatedMap G) hA
  let C : Set (↥(hG.ballFinset ρ n \ Λ) → Bool) :=
    { k | ∃ ω' ∈ B, ∀ u : ↥(hG.ballFinset ρ n \ Λ), ω'.1 u.1 = k u }
  have hB_amb := cylinderEventsOn_le (secondLayerSpace G) (W : Set V) B hB
  have hpre_B : removeIsolatedMap G ⁻¹' B = ψ ⁻¹' C := by
    ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, C, ψ]
    refine ⟨fun hσB ↦ ⟨removeIsolatedMap G σ, hσB, fun u ↦ coe_removeIsolatedMap G σ ▸ rfl⟩,
      fun ⟨ω', hω'B, hω'eq⟩ ↦ ?_⟩
    exact (mem_iff_of_cylinderEventsOn hB fun u hu ↦ by
      simpa [coe_removeIsolatedMap] using
        (hω'eq ⟨u, Finset.mem_coe.mp (hsub hu)⟩).symm).mpr hω'B
  rw [secondLayerMeasure_apply G p (hA.inter hB_amb), Set.preimage_inter, hpre_B,
    ← lintegral_indicator hB_amb, secondLayerMeasure_def,
    lintegral_map ((Kernel.measurable_coe (approxVolKernel p hG ρ Λ n) hA).indicator hB_amb)
      (measurable_removeIsolatedMap G)]
  have hind_eq : (fun σ : V → Bool ↦
      B.indicator (fun ω' ↦ approxVolKernel p hG ρ Λ n ω' A) (removeIsolatedMap G σ)) =
      (ψ ⁻¹' C).indicator (fun σ ↦ (bernoulliField V p)[E | ψ ⁻¹' {ψ σ}]) := by
    ext σ; by_cases hσ : σ ∈ ψ ⁻¹' C
    · have hσB : removeIsolatedMap G σ ∈ B := by rwa [← hpre_B] at hσ
      rw [Set.indicator_of_mem hσB, Set.indicator_of_mem hσ, approxVolKernel_apply,
        Measure.map_apply (measurable_removeIsolatedMap G) hA, approxVolKernel_cond_eq]
    · have hσB : removeIsolatedMap G σ ∉ B := by rwa [← hpre_B] at hσ
      rw [Set.indicator_of_notMem hσB, Set.indicator_of_notMem hσ]
  rw [hind_eq, lintegral_indicator (hψ .of_discrete)]
  exact (lintegral_cond_eq_measure_inter (bernoulliField V p) ψ hψ hE C).symm

end FiniteVolumeApproxKernel

end Papers.arxiv_2304_03102
