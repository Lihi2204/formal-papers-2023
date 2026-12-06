module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for Uniformly Random Colourings of Sparse Graphs

This module defines the shared graph-colouring, solution-space geometry, Bernoulli-domination,
free-energy, and conjecture primitives used throughout the formalization of Hurley and Pirot,
*Uniformly Random Colourings of Sparse Graphs* (`arXiv:2303.15367v1`).

## Main declarations

- `listColoringSet`, `kColoringSet`, `uniformListColoringMeasure`, `uniformKColoringMeasure`:
  finite sets and canonical uniform probability measures on proper list- and `k`-colourings.
- `availColors`, `availCount`, `availColorsK`, `availCountK`, `availColorsOn`, `availCountOn`:
  available colour lists `L_σ(v)` and their cardinalities `ℓ_σ(v)`.
- `neighborhoodEdgeCount`, `HasNeighborhoodAvgDegreeAtMost`, `HasNeighborhoodEdgesAtMost`:
  local neighbourhood sparsity conditions.
- `distanceColoringGraph`, `SameCluster`, `IsLoose`, `IsThawed`, `IsRigid`, `IsFrozenAt`:
  distance-`t` `k`-colouring graph `H(G, k, t)` and local solution-space predicates.
- `IsBernoulliDominated`: Bernoulli-domination predicate for `{0, 1}`-valued random variables.
- `freeEnergy`, `treeFreeEnergy`, `relativeFreeEnergy`, `TriangleFreeGiantClusterConjecture`,
  `GrowingGirthFreeEnergyConjecture`: Potts free-energy ratios and the paper's open conjectures.
- Extension-counting identities for single-vertex and independent-set deletion, plus the
  size-biasing inequality `expectation_availCountK_ge_of_delete`.

## Source correspondence

Corresponds to `HuPi23.tex` (`arXiv:2303.15367v1`):
- Section 1 (L161-172): `availColorsK`, `availCountK`, `kColoringSet`,
  `uniformKColoringMeasure`, `expectation_availCountK_ge_of_delete`.
- Section 2.1.1 (L340-367): `distanceColoringGraph`, `distanceColoringGraph_one_eq`,
  `SameCluster`, `IsLoose`, `IsThawed`, `IsRigid`, `IsFrozenAt`, and their implications.
- Section 2.1.2 (L447-449): `TriangleFreeGiantClusterConjecture`.
- Section 2.2 (L454-485): `availColors`, `availCount`, `listColoringSet`,
  `uniformListColoringMeasure`, `neighborhoodEdgeCount`, `HasNeighborhoodAvgDegreeAtMost`.
- Section 2.3 (L560-576): `freeEnergy`, `treeFreeEnergy`, `relativeFreeEnergy`,
  `GrowingGirthFreeEnergyConjecture`.
- Section 3.2 (L675-681): `IsBernoulliDominated`.

## Formalization notes

In Section 1 (L172), the prose display writes `E[ℓ_τ(v)] = E[ℓ_σ(v)^2] ≥ E[ℓ_σ(v)]` (omitting
the denominator `E[ℓ_σ(v)]` from the intermediate equality `E[ℓ_τ(v)] = E[ℓ_σ(v)^2] / E[ℓ_σ(v)]`).
The inequality `E[ℓ_τ(v)] ≥ E[ℓ_σ(v)]` itself holds by Cauchy-Schwarz and is proved in
`expectation_availCountK_ge_of_delete`.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ProbabilityTheory BigOperators

namespace Papers.arxiv_2303_15367

/-! ### Proper List-Colourings and `k`-Colourings as Finite Sets and Uniform Measures -/

section ColoringSets

variable {V : Type*}

/-- The finite set of all proper `L`-colourings `c : V → ℕ` of a finite graph `G`. -/
noncomputable def listColoringSet [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ) :
    Finset (V → ℕ) := by
  have := Fintype.ofFinite V
  classical
  exact (Fintype.piFinset L).filter (fun c ↦ G.IsListColoring L c)

/-- Membership characterization of `listColoringSet`. -/
@[simp]
lemma mem_listColoringSet [Finite V] {G : SimpleGraph V} {L : V → Finset ℕ} {c : V → ℕ} :
    c ∈ listColoringSet G L ↔ G.IsListColoring L c := by
  classical
  simp only [listColoringSet, mem_filter, Fintype.mem_piFinset, SimpleGraph.isListColoring_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- `listColoringSet G L` is nonempty iff `G` is `L`-colourable. -/
@[simp]
lemma listColoringSet_nonempty_iff [Finite V] {G : SimpleGraph V} {L : V → Finset ℕ} :
    (listColoringSet G L).Nonempty ↔ G.IsListColorable L := by
  simp [Finset.Nonempty, SimpleGraph.isListColorable_iff]

/-- The uniform probability measure on proper `L`-colourings of `G`. -/
noncomputable def uniformListColoringMeasure [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ) :
    Measure (V → ℕ) :=
  uniformOn (listColoringSet G L : Set (V → ℕ))

/-- Definitional expansion of `uniformListColoringMeasure`. -/
lemma uniformListColoringMeasure_def [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ) :
    uniformListColoringMeasure G L = uniformOn (listColoringSet G L : Set (V → ℕ)) := by
  rfl

/-- When `G` is `L`-colourable, `uniformListColoringMeasure G L` is a probability measure. -/
lemma isProbabilityMeasure_uniformListColoringMeasure [Finite V] {G : SimpleGraph V}
    {L : V → Finset ℕ} (hcol : G.IsListColorable L) :
    IsProbabilityMeasure (uniformListColoringMeasure G L) := by
  rw [uniformListColoringMeasure_def]
  exact isProbabilityMeasure_uniformOn (listColoringSet G L).finite_toSet
    (Finset.coe_nonempty.mpr (listColoringSet_nonempty_iff.mpr hcol))

/-- The finite set of all proper `k`-colourings `c : V → Fin k` of a finite graph `G`. -/
noncomputable def kColoringSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Finset (V → Fin k) := by
  have := Fintype.ofFinite V
  classical
  exact Finset.univ.filter (fun c : V → Fin k ↦ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)

/-- Membership characterization of `kColoringSet`. -/
@[simp]
lemma mem_kColoringSet [Finite V] {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    c ∈ kColoringSet G k ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  classical simp [kColoringSet]

/-- Canonical equivalence between `G.Coloring (Fin k)` and `kColoringSet G k`. -/
noncomputable def coloringEquivKColoringSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.Coloring (Fin k) ≃ {c : V → Fin k // c ∈ kColoringSet G k} where
  toFun σ := ⟨σ, mem_kColoringSet.mpr fun _ _ h ↦ σ.valid h⟩
  invFun c := SimpleGraph.Coloring.mk c.1 fun h ↦ mem_kColoringSet.mp c.2 h
  left_inv σ := by ext v; rfl
  right_inv c := by ext v; rfl

/-- Evaluation of `coloringEquivKColoringSet`. -/
@[simp]
lemma coloringEquivKColoringSet_apply [Finite V] (G : SimpleGraph V) (k : ℕ)
    (σ : G.Coloring (Fin k)) : (coloringEquivKColoringSet G k σ).1 = (σ : V → Fin k) := by
  rfl

/-- Evaluation of `(coloringEquivKColoringSet G k).symm`. -/
@[simp]
lemma coloringEquivKColoringSet_symm_apply [Finite V] (G : SimpleGraph V) (k : ℕ)
    (c : {c : V → Fin k // c ∈ kColoringSet G k}) (v : V) :
    (coloringEquivKColoringSet G k).symm c v = c.1 v := by
  rfl

/-- Cardinality of `kColoringSet G k` equals `Fintype.card (G.Coloring (Fin k))`. -/
@[simp]
lemma card_kColoringSet [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (kColoringSet G k).card = Fintype.card (G.Coloring (Fin k)) := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (coloringEquivKColoringSet G k)).symm

/-- `kColoringSet G k` is nonempty iff `G.Colorable k`. -/
@[simp]
lemma kColoringSet_nonempty_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    (kColoringSet G k).Nonempty ↔ G.Colorable k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨SimpleGraph.Coloring.mk c fun h ↦ mem_kColoringSet.mp hc h⟩,
    fun ⟨σ⟩ ↦ ⟨σ, mem_kColoringSet.mpr fun _ _ h ↦ σ.valid h⟩⟩

/-- The uniform probability measure on proper `k`-colourings `V → Fin k` of `G`. -/
noncomputable def uniformKColoringMeasure [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Measure (V → Fin k) :=
  uniformOn (kColoringSet G k : Set (V → Fin k))

/-- Definitional expansion of `uniformKColoringMeasure`. -/
lemma uniformKColoringMeasure_def [Finite V] (G : SimpleGraph V) (k : ℕ) :
    uniformKColoringMeasure G k = uniformOn (kColoringSet G k : Set (V → Fin k)) := by
  rfl

/-- When `G.Colorable k`, `uniformKColoringMeasure G k` is a probability measure. -/
lemma isProbabilityMeasure_uniformKColoringMeasure [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcol : G.Colorable k) : IsProbabilityMeasure (uniformKColoringMeasure G k) := by
  rw [uniformKColoringMeasure_def]
  exact isProbabilityMeasure_uniformOn (kColoringSet G k).finite_toSet
    (Finset.coe_nonempty.mpr (kColoringSet_nonempty_iff.mpr hcol))

/-- Real probability of an event under `uniformOn (s : Set α)` on a finite set `s`. -/
lemma uniformOn_finset_real_setOf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (uniformOn (s : Set α)).real {x | P x} = ((s.filter P).card : ℝ) / (s.card : ℝ) := by
  classical
  have hinter : (uniformOn (s : Set α)).real {x | P x} =
      (uniformOn (s : Set α)).real ((s.filter P : Finset α) : Set α) := by
    rw [measureReal_def, measureReal_def, ← uniformOn_inter_self s.finite_toSet]
    congr 2; ext x; simp
  rw [hinter, measureReal_def, uniformOn_apply_finset]
  simp [ENNReal.toReal_div]

/-- Real probability of an event under `uniformKColoringMeasure G k`. -/
lemma uniformKColoringMeasure_real_setOf [Finite V] (G : SimpleGraph V) (k : ℕ)
    (P : (V → Fin k) → Prop) [DecidablePred P] :
    (uniformKColoringMeasure G k).real {c | P c} =
      (((kColoringSet G k).filter P).card : ℝ) / ((kColoringSet G k).card : ℝ) :=
  uniformOn_finset_real_setOf (kColoringSet G k) P

/-- Real probability of an event under `uniformListColoringMeasure G L`. -/
lemma uniformListColoringMeasure_real_setOf [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (P : (V → ℕ) → Prop) [DecidablePred P] :
    (uniformListColoringMeasure G L).real {c | P c} =
      (((listColoringSet G L).filter P).card : ℝ) / ((listColoringSet G L).card : ℝ) :=
  uniformOn_finset_real_setOf (listColoringSet G L) P

end ColoringSets

/-! ### Available Colour Lists `L_σ(v)` and Counts `ℓ_σ(v)` -/

section AvailableColors

variable {V : Type*}

/-- Colours from `L v` not used by `σ` on neighbours of `v` in `G` (for a partial colouring
defined on a vertex set `U ⊆ V`). -/
noncomputable def availColorsOn [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (U : Set V) (σ : U → ℕ) (v : V) : Finset ℕ := by
  have := Fintype.ofFinite U
  classical
  exact L v \ (Finset.univ.filter (fun u : U ↦ G.Adj v u.1)).image σ

/-- Membership characterization of `availColorsOn`. -/
@[simp]
lemma mem_availColorsOn [Finite V] {G : SimpleGraph V} {L : V → Finset ℕ}
    {U : Set V} {σ : U → ℕ} {v : V} {x : ℕ} :
    x ∈ availColorsOn G L U σ v ↔ x ∈ L v ∧ ∀ u : U, G.Adj v u.1 → σ u ≠ x := by
  classical
  simp only [availColorsOn, mem_sdiff, mem_image, mem_filter, mem_univ, true_and, not_exists,
    not_and, Subtype.forall]

/-- Number of available colours `ℓ_σ(v) = |L_σ(v)|` for a partial colouring on `U`. -/
noncomputable def availCountOn [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (U : Set V) (σ : U → ℕ) (v : V) : ℕ :=
  (availColorsOn G L U σ v).card

/-- Definitional expansion of `availCountOn`. -/
lemma availCountOn_def [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (U : Set V) (σ : U → ℕ) (v : V) :
    availCountOn G L U σ v = (availColorsOn G L U σ v).card := by
  rfl

/-- Available colours `L_σ(v) = L(v) \ σ(N_G(v))` for a colouring `σ : V → ℕ` on all of `G`. -/
noncomputable def availColors [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (σ : V → ℕ) (v : V) : Finset ℕ := by
  have := Fintype.ofFinite V
  classical
  exact L v \ (Finset.univ.filter (fun u : V ↦ G.Adj v u)).image σ

/-- Membership characterization of `availColors`. -/
@[simp]
lemma mem_availColors [Finite V] {G : SimpleGraph V} {L : V → Finset ℕ}
    {σ : V → ℕ} {v : V} {x : ℕ} :
    x ∈ availColors G L σ v ↔ x ∈ L v ∧ ∀ u : V, G.Adj v u → σ u ≠ x := by
  classical
  simp [availColors]

/-- Number of available colours `ℓ_σ(v) = |L_σ(v)|` for `σ : V → ℕ`. -/
noncomputable def availCount [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (σ : V → ℕ) (v : V) : ℕ :=
  (availColors G L σ v).card

/-- Definitional expansion of `availCount`. -/
lemma availCount_def [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (σ : V → ℕ) (v : V) :
    availCount G L σ v = (availColors G L σ v).card := by
  rfl

/-- Available colours in `Fin k` for `v` given a partial `k`-colouring `σ : U → Fin k`. -/
noncomputable def availColorsKOn [Finite V] (G : SimpleGraph V) (k : ℕ)
    (U : Set V) (σ : U → Fin k) (v : V) : Finset (Fin k) := by
  have := Fintype.ofFinite U
  classical
  exact Finset.univ \ (Finset.univ.filter (fun u : U ↦ G.Adj v u.1)).image σ

/-- Membership characterization of `availColorsKOn`. -/
@[simp]
lemma mem_availColorsKOn [Finite V] {G : SimpleGraph V} {k : ℕ}
    {U : Set V} {σ : U → Fin k} {v : V} {x : Fin k} :
    x ∈ availColorsKOn G k U σ v ↔ ∀ u : U, G.Adj v u.1 → σ u ≠ x := by
  classical
  simp only [availColorsKOn, mem_sdiff, mem_univ, true_and, mem_image, mem_filter, not_exists,
    not_and, Subtype.forall]

/-- Number of available colours in `Fin k` for `v` given `σ : U → Fin k`. -/
noncomputable def availCountKOn [Finite V] (G : SimpleGraph V) (k : ℕ)
    (U : Set V) (σ : U → Fin k) (v : V) : ℕ :=
  (availColorsKOn G k U σ v).card

/-- Definitional expansion of `availCountKOn`. -/
lemma availCountKOn_def [Finite V] (G : SimpleGraph V) (k : ℕ)
    (U : Set V) (σ : U → Fin k) (v : V) :
    availCountKOn G k U σ v = (availColorsKOn G k U σ v).card := by
  rfl

/-- Available colours in `Fin k` for `v` given a full `k`-colouring `σ : V → Fin k`. -/
noncomputable def availColorsK [Finite V] (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) : Finset (Fin k) := by
  have := Fintype.ofFinite V
  classical
  exact Finset.univ \ (Finset.univ.filter (fun u : V ↦ G.Adj v u)).image σ

/-- Membership characterization of `availColorsK`. -/
@[simp]
lemma mem_availColorsK [Finite V] {G : SimpleGraph V} {k : ℕ}
    {σ : V → Fin k} {v : V} {x : Fin k} :
    x ∈ availColorsK G k σ v ↔ ∀ u : V, G.Adj v u → σ u ≠ x := by
  classical
  simp [availColorsK]

/-- Number of available colours `ℓ_σ(v)` in `Fin k` for `v` given `σ : V → Fin k`. -/
noncomputable def availCountK [Finite V] (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) : ℕ :=
  (availColorsK G k σ v).card

/-- Definitional expansion of `availCountK`. -/
lemma availCountK_def [Finite V] (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) :
    availCountK G k σ v = (availColorsK G k σ v).card := by
  rfl

/-- Restricting a `k`-colouring `σ` to `V \ {v}` does not change `availColorsK` at `v`. -/
lemma availColorsKOn_compl_singleton [Finite V] (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) :
    availColorsKOn G k ({v}ᶜ : Set V) (fun u ↦ σ u.1) v = availColorsK G k σ v := by
  ext x
  simp only [mem_availColorsKOn, mem_availColorsK]
  refine ⟨fun h u hu ↦ h ⟨u, ?_⟩ hu, fun h u hu ↦ h u.1 hu⟩
  intro huv
  exact G.ne_of_adj hu huv.symm

/-- Restricting a `k`-colouring `σ` to `V \ {v}` does not change `availCountK` at `v`. -/
lemma availCountKOn_compl_singleton [Finite V] (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) :
    availCountKOn G k ({v}ᶜ : Set V) (fun u ↦ σ u.1) v = availCountK G k σ v := by
  rw [availCountKOn_def, availCountK_def, availColorsKOn_compl_singleton]

/-- Restricting a list-colouring `σ` to `V \ {v}` does not change `availColors` at `v`. -/
lemma availColorsOn_compl_singleton [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (σ : V → ℕ) (v : V) :
    availColorsOn G L ({v}ᶜ : Set V) (fun u ↦ σ u.1) v = availColors G L σ v := by
  ext x
  simp only [mem_availColorsOn, mem_availColors]
  refine and_congr Iff.rfl ⟨fun h u hu ↦ h ⟨u, ?_⟩ hu, fun h u hu ↦ h u.1 hu⟩
  intro huv
  exact G.ne_of_adj hu huv.symm

/-- Restricting `σ` to a smaller vertex set `U₁ ⊆ U₂` can only enlarge `availColorsOn`. -/
lemma availColorsOn_anti [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    {U₁ U₂ : Set V} (hU : U₁ ⊆ U₂) (σ : U₂ → ℕ) (v : V) :
    availColorsOn G L U₂ σ v ⊆ availColorsOn G L U₁ (fun u ↦ σ ⟨u.1, hU u.2⟩) v := by
  intro x hx
  simp only [mem_availColorsOn] at hx ⊢
  exact ⟨hx.1, fun u hu ↦ hx.2 ⟨u.1, hU u.2⟩ hu⟩

/-- Monotonicity of `availCountOn` under shrinking the coloured vertex set. -/
lemma availCountOn_anti [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    {U₁ U₂ : Set V} (hU : U₁ ⊆ U₂) (σ : U₂ → ℕ) (v : V) :
    availCountOn G L U₂ σ v ≤ availCountOn G L U₁ (fun u ↦ σ ⟨u.1, hU u.2⟩) v :=
  Finset.card_le_card (availColorsOn_anti G L hU σ v)

/-- For an independent set `J`, restricting `σ : V → Fin k` to `Jᶜ` preserves `availColorsK`
at every vertex `v ∈ J`. -/
lemma availColorsKOn_compl_of_isIndepSet [Finite V] {G : SimpleGraph V} {k : ℕ}
    {J : Set V} (hJ : G.IsIndepSet J) (σ : V → Fin k) {v : V} (hv : v ∈ J) :
    availColorsKOn G k Jᶜ (fun u ↦ σ u.1) v = availColorsK G k σ v := by
  ext x
  simp only [mem_availColorsKOn, mem_availColorsK]
  refine ⟨fun h u hu ↦ h ⟨u, ?_⟩ hu, fun h u hu ↦ h u.1 hu⟩
  intro huJ
  exact hJ hv huJ (G.ne_of_adj hu) hu

/-- Counting identity for extending proper list-colourings from `G \ {v}` to `G`:
`|C_L(G)| = ∑ σ ∈ C_L(G \ {v}), ℓ_σ(v)`. -/
theorem card_listColoringSet_eq_sum_delete [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (v : V) :
    (listColoringSet G L).card =
      ∑ σ ∈ listColoringSet (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1),
        availCountOn G L ({v}ᶜ : Set V) σ v := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let L' : ({v}ᶜ : Set V) → Finset ℕ := fun u ↦ L u.1
  let restrict : (V → ℕ) → (({v}ᶜ : Set V) → ℕ) := fun c u ↦ c u.1
  have hmaps : ∀ c ∈ listColoringSet G L, restrict c ∈ listColoringSet H L' := by
    intro c hc
    rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hc ⊢
    exact ⟨fun u ↦ hc.1 u.1, fun u w huw ↦ hc.2 huw⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ
  rw [availCountOn_def]
  refine Finset.card_bij (fun c _ ↦ c v) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff] at hc
    rw [mem_availColorsOn]
    refine ⟨hc.1.1 v, fun u hu ↦ ?_⟩
    rw [← hc.2]
    exact (hc.1.2 hu).symm
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [mem_filter] at hc₁ hc₂
    funext w
    by_cases hw : w = v
    · exact hw ▸ heq
    · exact (congrFun hc₁.2 ⟨w, hw⟩).trans (congrFun hc₂.2 ⟨w, hw⟩).symm
  · intro x hx
    rw [mem_availColorsOn] at hx
    refine ⟨fun w ↦ if hw : w = v then x else σ ⟨w, hw⟩, ?_, by simp⟩
    rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff]
    refine ⟨⟨fun w ↦ ?_, fun u w huw ↦ ?_⟩, ?_⟩
    · by_cases hw : w = v
      · simpa [hw] using hx.1
      · simpa [hw] using hσ.1 ⟨w, hw⟩
    · by_cases hu : u = v <;> by_cases hw : w = v
      · exact (G.ne_of_adj huw (hu.trans hw.symm)).elim
      · simp only [hu, hw, ↓reduceDIte]
        exact (hx.2 ⟨w, hw⟩ (hu ▸ huw)).symm
      · simp only [hu, hw, ↓reduceDIte]
        exact hx.2 ⟨u, hu⟩ (hw ▸ huw.symm)
      · simp only [hu, hw, ↓reduceDIte]
        exact hσ.2 (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw
    · funext u
      have hu : u.1 ≠ v := u.2
      simp [restrict, hu]

/-- Counting identity for extending proper `k`-colourings from `G \ {v}` to `G`:
`|C_k(G)| = ∑ σ ∈ C_k(G \ {v}), ℓ_σ(v)`. -/
theorem card_kColoringSet_eq_sum_delete [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V) :
    (kColoringSet G k).card =
      ∑ σ ∈ kColoringSet (G.induce ({v}ᶜ : Set V)) k,
        availCountKOn G k ({v}ᶜ : Set V) σ v := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let restrict : (V → Fin k) → (({v}ᶜ : Set V) → Fin k) := fun c u ↦ c u.1
  have hmaps : ∀ c ∈ kColoringSet G k, restrict c ∈ kColoringSet H k := by
    intro c hc
    rw [mem_kColoringSet] at hc ⊢
    exact fun u w huw ↦ hc huw
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [mem_kColoringSet] at hσ
  rw [availCountKOn_def]
  refine Finset.card_bij (fun c _ ↦ c v) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter, mem_kColoringSet] at hc
    rw [mem_availColorsKOn]
    intro u hu
    rw [← hc.2]
    exact (hc.1 hu).symm
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [mem_filter] at hc₁ hc₂
    funext w
    by_cases hw : w = v
    · exact hw ▸ heq
    · exact (congrFun hc₁.2 ⟨w, hw⟩).trans (congrFun hc₂.2 ⟨w, hw⟩).symm
  · intro x hx
    rw [mem_availColorsKOn] at hx
    refine ⟨fun w ↦ if hw : w = v then x else σ ⟨w, hw⟩, ?_, by simp⟩
    rw [mem_filter, mem_kColoringSet]
    refine ⟨fun u w huw ↦ ?_, ?_⟩
    · by_cases hu : u = v <;> by_cases hw : w = v
      · exact (G.ne_of_adj huw (hu.trans hw.symm)).elim
      · simp only [hu, hw, ↓reduceDIte]
        exact (hx ⟨w, hw⟩ (hu ▸ huw)).symm
      · simp only [hu, hw, ↓reduceDIte]
        exact hx ⟨u, hu⟩ (hw ▸ huw.symm)
      · simp only [hu, hw, ↓reduceDIte]
        exact hσ (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw
    · funext u
      have hu : u.1 ≠ v := u.2
      simp [restrict, hu]

/-- Counting identity for extending proper `k`-colourings from `G \ J` to `G` when `J` is an
independent set: `|C_k(G)| = ∑ σ₀ ∈ C_k(G \ J), ∏ v ∈ J, ℓ_{σ₀}(v)`. -/
theorem card_kColoringSet_eq_sum_delete_indepSet [Finite V] (G : SimpleGraph V) (k : ℕ)
    {J : Finset V} (hJ : G.IsIndepSet (J : Set V)) :
    (kColoringSet G k).card =
      ∑ σ ∈ kColoringSet (G.induce ((J : Set V)ᶜ)) k,
        ∏ v ∈ J, availCountKOn G k ((J : Set V)ᶜ) σ v := by
  classical
  let JC : Set V := (J : Set V)ᶜ
  let H := G.induce JC
  let restrict : (V → Fin k) → (JC → Fin k) := fun c u ↦ c u.1
  have hmaps : ∀ c ∈ kColoringSet G k, restrict c ∈ kColoringSet H k := by
    intro c hc
    rw [mem_kColoringSet] at hc ⊢
    exact fun u w huw ↦ hc huw
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [mem_kColoringSet] at hσ
  have hprod :
      ∏ v ∈ J, availCountKOn G k JC σ v =
        (Fintype.piFinset fun v : J ↦ availColorsKOn G k JC σ v.1).card := by
    rw [Fintype.card_piFinset]
    simp only [availCountKOn_def]
    exact (Finset.prod_coe_sort J (fun v ↦ (availColorsKOn G k JC σ v).card)).symm
  rw [hprod]
  refine Finset.card_bij (fun c _ (v : J) ↦ c v.1) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter, mem_kColoringSet] at hc
    rw [Fintype.mem_piFinset]
    intro v
    rw [mem_availColorsKOn]
    intro u hu
    rw [← hc.2]
    exact (hc.1 hu).symm
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [mem_filter] at hc₁ hc₂
    funext w
    by_cases hw : w ∈ J
    · exact congrFun heq ⟨w, hw⟩
    · exact (congrFun hc₁.2 ⟨w, hw⟩).trans (congrFun hc₂.2 ⟨w, hw⟩).symm
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    refine ⟨fun w ↦ if hw : w ∈ J then f ⟨w, hw⟩ else σ ⟨w, hw⟩, ?_, by
      funext v; simp [v.2]⟩
    rw [mem_filter, mem_kColoringSet]
    refine ⟨fun u w huw ↦ ?_, ?_⟩
    · by_cases hu : u ∈ J <;> by_cases hw : w ∈ J
      · exact (hJ hu hw (G.ne_of_adj huw) huw).elim
      · simp only [hu, hw, ↓reduceDIte]
        exact ((mem_availColorsKOn.mp (hf ⟨u, hu⟩)) ⟨w, hw⟩ huw).symm
      · simp only [hu, hw, ↓reduceDIte]
        exact (mem_availColorsKOn.mp (hf ⟨w, hw⟩)) ⟨u, hu⟩ huw.symm
      · simp only [hu, hw, ↓reduceDIte]
        exact hσ (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw
    · funext u
      have hu : u.1 ∉ J := u.2
      simp [restrict, hu]

/-- Expected available list size at `v` under the uniform `k`-colouring of `G \ {v}` equals
`|C_k(G)| / |C_k(G \ {v})|`. -/
theorem expectation_availCountKOn_eq_div [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V) :
    ∫ σ, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ)
        ∂(uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k) =
      ((kColoringSet G k).card : ℝ) /
        ((kColoringSet (G.induce ({v}ᶜ : Set V)) k).card : ℝ) := by
  rw [uniformKColoringMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul,
    ← div_eq_inv_mul, card_kColoringSet_eq_sum_delete G k v]
  simp

/-- Expected available list size at `v` under the uniform `L`-colouring of `G \ {v}` equals
`|C_L(G)| / |C_L(G \ {v})|`. -/
theorem expectation_availCountOn_eq_div [Finite V] (G : SimpleGraph V) (L : V → Finset ℕ)
    (v : V) :
    ∫ σ, (availCountOn G L ({v}ᶜ : Set V) σ v : ℝ)
        ∂(uniformListColoringMeasure (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)) =
      ((listColoringSet G L).card : ℝ) /
        ((listColoringSet (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)).card : ℝ) := by
  rw [uniformListColoringMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul,
    ← div_eq_inv_mul, card_listColoringSet_eq_sum_delete G L v]
  simp

/-- Size-biasing observation (Section 1, L172): for a uniformly random proper `k`-colouring `τ`
of `G` and `σ` of `G \ {v}`, `E[ℓ_τ(v)] ≥ E[ℓ_σ(v)]` by Cauchy-Schwarz. -/
theorem expectation_availCountK_ge_of_delete [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V)
    (hcol : G.Colorable k) :
    ∫ σ, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ)
        ∂(uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k) ≤
      ∫ τ, (availCountK G k τ v : ℝ) ∂(uniformKColoringMeasure G k) := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let restrict : (V → Fin k) → (({v}ᶜ : Set V) → Fin k) := fun c u ↦ c u.1
  have hmaps : ∀ c ∈ kColoringSet G k, restrict c ∈ kColoringSet H k := by
    intro c hc
    rw [mem_kColoringSet] at hc ⊢
    exact fun u w huw ↦ hc huw
  have hsum_sq :
      ∑ τ ∈ kColoringSet G k, (availCountK G k τ v : ℝ) =
        ∑ σ ∈ kColoringSet H k, ((availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hconst : ∀ τ ∈ (kColoringSet G k).filter (fun c ↦ restrict c = σ),
        (availCountK G k τ v : ℝ) = (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) := by
      intro τ hτ
      rw [mem_filter] at hτ
      rw [← hτ.2, availCountKOn_compl_singleton]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hfib : ((kColoringSet G k).filter (fun c ↦ restrict c = σ)).card =
        availCountKOn G k ({v}ᶜ : Set V) σ v := by
      rw [mem_kColoringSet] at hσ
      rw [availCountKOn_def]
      refine Finset.card_bij (fun c _ ↦ c v) ?_ ?_ ?_
      · intro c hc
        rw [mem_filter, mem_kColoringSet] at hc
        rw [mem_availColorsKOn]
        intro u hu
        rw [← hc.2]
        exact (hc.1 hu).symm
      · intro c₁ hc₁ c₂ hc₂ heq
        rw [mem_filter] at hc₁ hc₂
        funext w
        by_cases hw : w = v
        · exact hw ▸ heq
        · exact (congrFun hc₁.2 ⟨w, hw⟩).trans (congrFun hc₂.2 ⟨w, hw⟩).symm
      · intro x hx
        rw [mem_availColorsKOn] at hx
        refine ⟨fun w ↦ if hw : w = v then x else σ ⟨w, hw⟩, ?_, by simp⟩
        rw [mem_filter, mem_kColoringSet]
        refine ⟨fun u w huw ↦ ?_, ?_⟩
        · by_cases hu : u = v <;> by_cases hw : w = v
          · exact (G.ne_of_adj huw (hu.trans hw.symm)).elim
          · simp only [hu, hw, ↓reduceDIte]; exact (hx ⟨w, hw⟩ (hu ▸ huw)).symm
          · simp only [hu, hw, ↓reduceDIte]; exact hx ⟨u, hu⟩ (hw ▸ huw.symm)
          · simp only [hu, hw, ↓reduceDIte]; exact hσ (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw
        · funext u
          have hu : u.1 ≠ v := u.2
          simp [restrict, hu]
    rw [hfib, sq]
  have hGpos : (0 : ℝ) < ((kColoringSet G k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hcol).card_pos
  have hHne : (kColoringSet H k).Nonempty := by
    obtain ⟨c, hc⟩ := kColoringSet_nonempty_iff.mpr hcol
    exact ⟨restrict c, hmaps c hc⟩
  have hHpos : (0 : ℝ) < ((kColoringSet H k).card : ℝ) := by
    exact_mod_cast hHne.card_pos
  rw [uniformKColoringMeasure_def, uniformKColoringMeasure_def,
    Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset,
    smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul, ← div_eq_inv_mul, hsum_sq]
  rw [div_le_div_iff₀ hHpos hGpos]
  have hcardG : ((kColoringSet G k).card : ℝ) =
      ∑ σ ∈ kColoringSet H k, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) := by
    exact_mod_cast card_kColoringSet_eq_sum_delete G k v
  rw [hcardG, ← sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (kColoringSet H k)
    (fun σ ↦ (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ)) (fun _ ↦ (1 : ℝ))
  simpa using hcs

end AvailableColors

/-! ### Local Neighbourhood Sparsity Predicates -/

section LocalSparsity

variable {V : Type*}

/-- Classical vertex degree `deg_G(v) = |N_G(v)|` for any graph `G`. -/
noncomputable def vertexDegree (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

/-- `vertexDegree` agrees with `G.degree v` whenever `[Fintype (G.neighborSet v)]` is available. -/
@[simp]
lemma vertexDegree_eq_degree (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    vertexDegree G v = G.degree v := by
  rw [vertexDegree, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

/-- Number of edges in the subgraph induced by the open neighbourhood of `v` in `G`. -/
noncomputable def neighborhoodEdgeCount (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.induce (G.neighborSet v)).edgeSet

/-- Definitional expansion of `neighborhoodEdgeCount`. -/
lemma neighborhoodEdgeCount_def (G : SimpleGraph V) (v : V) :
    neighborhoodEdgeCount G v = Nat.card (G.induce (G.neighborSet v)).edgeSet := by
  rfl

/-- Every neighbourhood induced subgraph `G[N(v)]` has average degree at most `d`, formulated
without division by zero as `2 * |E(G[N(v)])| ≤ d * deg(v)` for every `v`. -/
def HasNeighborhoodAvgDegreeAtMost (G : SimpleGraph V) (d : ℝ) : Prop :=
  ∀ v : V, 2 * (neighborhoodEdgeCount G v : ℝ) ≤ d * (vertexDegree G v : ℝ)

/-- Definitional expansion of `HasNeighborhoodAvgDegreeAtMost`. -/
lemma hasNeighborhoodAvgDegreeAtMost_def (G : SimpleGraph V) (d : ℝ) :
    HasNeighborhoodAvgDegreeAtMost G d =
      ∀ v : V, 2 * (neighborhoodEdgeCount G v : ℝ) ≤ d * (vertexDegree G v : ℝ) := by
  rfl

/-- Characterization of `HasNeighborhoodAvgDegreeAtMost`. -/
@[simp]
lemma hasNeighborhoodAvgDegreeAtMost_iff {G : SimpleGraph V} {d : ℝ} :
    HasNeighborhoodAvgDegreeAtMost G d ↔
      ∀ v : V, 2 * (neighborhoodEdgeCount G v : ℝ) ≤ d * (vertexDegree G v : ℝ) := by
  rfl

/-- Every triangle-free graph has neighbourhood average degree at most `0`. -/
lemma hasNeighborhoodAvgDegreeAtMost_zero_of_cliqueFree_three {G : SimpleGraph V}
    (htf : G.CliqueFree 3) : HasNeighborhoodAvgDegreeAtMost G 0 := by
  intro v
  have hemp : (G.induce (G.neighborSet v)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    induction e using Sym2.ind with
    | _ u w =>
      exact G.isIndepSet_neighborSet_of_triangleFree htf v u.2 w.2 (G.ne_of_adj he) he
  have hzero : neighborhoodEdgeCount G v = 0 := by
    simp [neighborhoodEdgeCount, hemp]
  simp [hzero]

/-- Every neighbourhood of `G` spans at most `m` edges. -/
def HasNeighborhoodEdgesAtMost (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ v : V, (neighborhoodEdgeCount G v : ℝ) ≤ m

/-- Characterization of `HasNeighborhoodEdgesAtMost`. -/
@[simp]
lemma hasNeighborhoodEdgesAtMost_iff {G : SimpleGraph V} {m : ℝ} :
    HasNeighborhoodEdgesAtMost G m ↔ ∀ v : V, (neighborhoodEdgeCount G v : ℝ) ≤ m := by
  rfl

end LocalSparsity

/-! ### Solution Space Geometry: Distance-`t` Colouring Graph, Loose, Thawed, Rigid, Frozen -/

section SolutionSpace

variable {V : Type*}

/-- The distance-`t` `k`-colouring graph `H(G, k, t)` (Definition 2.1, HuPi23.tex:341-345):
vertices are proper `k`-colourings of `G`, and distinct colourings `τ, σ` are adjacent iff
their Hamming distance is at most `t`. -/
noncomputable def distanceColoringGraph [Fintype V] (G : SimpleGraph V) (k t : ℕ) :
    SimpleGraph (G.Coloring (Fin k)) where
  Adj τ σ := τ ≠ σ ∧ hammingDist (τ : V → Fin k) (σ : V → Fin k) ≤ t
  symm := ⟨fun _ _ ⟨hne, hd⟩ ↦ ⟨hne.symm, by rwa [hammingDist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `distanceColoringGraph`. -/
lemma distanceColoringGraph_def [Fintype V] (G : SimpleGraph V) (k t : ℕ) :
    distanceColoringGraph G k t =
      { Adj := fun τ σ ↦ τ ≠ σ ∧ hammingDist (τ : V → Fin k) (σ : V → Fin k) ≤ t
        symm := ⟨fun _ _ ⟨hne, hd⟩ ↦ ⟨hne.symm, by rwa [hammingDist_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

/-- Adjacency characterization of `distanceColoringGraph`. -/
@[simp]
lemma distanceColoringGraph_adj [Fintype V] {G : SimpleGraph V} {k t : ℕ}
    {τ σ : G.Coloring (Fin k)} :
    (distanceColoringGraph G k t).Adj τ σ ↔
      τ ≠ σ ∧ hammingDist (τ : V → Fin k) (σ : V → Fin k) ≤ t := by
  rfl

/-- For `t = 1`, `distanceColoringGraph G k 1` agrees with `SimpleGraph.recoloringGraph`. -/
theorem distanceColoringGraph_one_eq [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    distanceColoringGraph G k 1 = G.recoloringGraph (Fin k) := by
  classical
  ext τ σ
  simp only [distanceColoringGraph_adj, SimpleGraph.recoloringGraph_adj]
  refine ⟨fun ⟨hne, hd⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, v, hv⟩ ↦ ⟨hne, ?_⟩⟩
  · rw [hammingDist, Finset.card_le_one] at hd
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hne
    refine ⟨v, fun w hw ↦ by_contra fun hne' ↦ hw ?_⟩
    exact hd w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne'⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  · rw [hammingDist, Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' : a = v := by_contra fun hne' ↦ ha (hv a hne')
    have hb' : b = v := by_contra fun hne' ↦ hb (hv b hne')
    exact ha'.trans hb'.symm

/-- Two colourings `τ, σ` lie in the same `t`-cluster iff they are reachable in
`distanceColoringGraph G k t`. -/
def SameCluster [Fintype V] (G : SimpleGraph V) (k t : ℕ)
    (τ σ : G.Coloring (Fin k)) : Prop :=
  (distanceColoringGraph G k t).Reachable τ σ

/-- Characterization of `SameCluster`. -/
@[simp]
lemma sameCluster_iff [Fintype V] {G : SimpleGraph V} {k t : ℕ}
    {τ σ : G.Coloring (Fin k)} :
    SameCluster G k t τ σ ↔ (distanceColoringGraph G k t).Reachable τ σ := by
  rfl

/-- Vertex `v` is `t`-loose in `τ` (Definition 2.2, HuPi23.tex:354): for every colour `j`,
there exists a proper `k`-colouring `σ` within Hamming distance `t` of `τ` with `σ v = j`. -/
def IsLoose [Fintype V] (G : SimpleGraph V) (k t : ℕ) (v : V)
    (τ : G.Coloring (Fin k)) : Prop :=
  ∀ j : Fin k, ∃ σ : G.Coloring (Fin k),
    hammingDist (τ : V → Fin k) (σ : V → Fin k) ≤ t ∧ σ v = j

/-- Characterization of `IsLoose`. -/
@[simp]
lemma isLoose_iff [Fintype V] {G : SimpleGraph V} {k t : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} :
    IsLoose G k t v τ ↔
      ∀ j : Fin k, ∃ σ : G.Coloring (Fin k),
        hammingDist (τ : V → Fin k) (σ : V → Fin k) ≤ t ∧ σ v = j := by
  rfl

/-- Equivalent neighbour-based characterization of `IsLoose`: every colour `j ≠ τ v` is achieved
by a neighbour `σ` of `τ` in `distanceColoringGraph G k t`. -/
lemma isLoose_iff_forall_ne_adj [Fintype V] {G : SimpleGraph V} {k t : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} :
    IsLoose G k t v τ ↔
      ∀ j : Fin k, j ≠ τ v → ∃ σ : G.Coloring (Fin k),
        (distanceColoringGraph G k t).Adj τ σ ∧ σ v = j := by
  refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨σ, hd, hσ⟩ := h j
    exact ⟨σ, ⟨fun heq ↦ hj (by rw [← hσ, heq]), hd⟩, hσ⟩
  · by_cases hj : j = τ v
    · exact ⟨τ, by simp, hj.symm⟩
    · obtain ⟨σ, hadj, hσ⟩ := h j hj
      exact ⟨σ, hadj.2, hσ⟩

/-- Vertex `v` is `t`-thawed in `τ` (Definition 2.2, HuPi23.tex:355): every colour `j` is
achieved at `v` by some colouring `σ` in the same `t`-cluster as `τ`. -/
def IsThawed [Fintype V] (G : SimpleGraph V) (k t : ℕ) (v : V)
    (τ : G.Coloring (Fin k)) : Prop :=
  ∀ j : Fin k, ∃ σ : G.Coloring (Fin k), SameCluster G k t τ σ ∧ σ v = j

/-- Characterization of `IsThawed`. -/
@[simp]
lemma isThawed_iff [Fintype V] {G : SimpleGraph V} {k t : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} :
    IsThawed G k t v τ ↔
      ∀ j : Fin k, ∃ σ : G.Coloring (Fin k), SameCluster G k t τ σ ∧ σ v = j := by
  rfl

/-- Vertex `v` is `t`-rigid in `τ` (Definition 2.2, HuPi23.tex:356): every neighbour `σ` of `τ`
in `distanceColoringGraph G k t` satisfies `τ v = σ v`. -/
def IsRigid [Fintype V] (G : SimpleGraph V) (k t : ℕ) (v : V)
    (τ : G.Coloring (Fin k)) : Prop :=
  ∀ σ : G.Coloring (Fin k), (distanceColoringGraph G k t).Adj τ σ → τ v = σ v

/-- Characterization of `IsRigid`. -/
@[simp]
lemma isRigid_iff [Fintype V] {G : SimpleGraph V} {k t : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} :
    IsRigid G k t v τ ↔
      ∀ σ : G.Coloring (Fin k), (distanceColoringGraph G k t).Adj τ σ → τ v = σ v := by
  rfl

/-- Vertex `v` is `t`-frozen in `τ` (Definition 2.2, HuPi23.tex:357): every colouring `σ` in
the same `t`-cluster as `τ` satisfies `τ v = σ v`. -/
def IsFrozenAt [Fintype V] (G : SimpleGraph V) (k t : ℕ) (v : V)
    (τ : G.Coloring (Fin k)) : Prop :=
  ∀ σ : G.Coloring (Fin k), SameCluster G k t τ σ → τ v = σ v

/-- Characterization of `IsFrozenAt`. -/
@[simp]
lemma isFrozenAt_iff [Fintype V] {G : SimpleGraph V} {k t : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} :
    IsFrozenAt G k t v τ ↔
      ∀ σ : G.Coloring (Fin k), SameCluster G k t τ σ → τ v = σ v := by
  rfl

/-- `t`-loose implies `t`-thawed (HuPi23.tex:364). -/
theorem IsLoose.isThawed [Fintype V] {G : SimpleGraph V} {k t : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} (h : IsLoose G k t v τ) : IsThawed G k t v τ := by
  intro j
  obtain ⟨σ, hd, hσ⟩ := h j
  by_cases hts : τ = σ
  · exact ⟨σ, hts ▸ Reachable.refl τ, hσ⟩
  · exact ⟨σ, SimpleGraph.Adj.reachable ⟨hts, hd⟩, hσ⟩

/-- `t`-frozen implies `t`-rigid (HuPi23.tex:364). -/
theorem IsFrozenAt.isRigid [Fintype V] {G : SimpleGraph V} {k t : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} (h : IsFrozenAt G k t v τ) : IsRigid G k t v τ :=
  fun σ hadj ↦ h σ hadj.reachable

/-- A proper `k`-colouring `τ` is frozen (`SimpleGraph.Coloring.IsFrozen`) iff every vertex is
`1`-frozen in `τ`. -/
theorem isFrozen_iff_forall_isFrozenAt_one [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {τ : G.Coloring (Fin k)} :
    τ.IsFrozen ↔ ∀ v : V, IsFrozenAt G k 1 v τ := by
  rw [SimpleGraph.Coloring.isFrozen_iff_forall_not_adj, ← distanceColoringGraph_one_eq]
  refine ⟨fun h v σ hreach ↦ ?_, fun h σ hadj ↦ ?_⟩
  · obtain ⟨w⟩ := hreach
    cases w with
    | nil => rfl
    | cons hadj _ => exact (h _ hadj).elim
  · apply hadj.1
    exact DFunLike.ext _ _ fun v ↦ h v σ hadj.reachable

/-- Monotonicity of `IsLoose` in the distance parameter `t`. -/
lemma IsLoose.mono [Fintype V] {G : SimpleGraph V} {k t₁ t₂ : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} (ht : t₁ ≤ t₂) (h : IsLoose G k t₁ v τ) : IsLoose G k t₂ v τ :=
  fun j ↦ let ⟨σ, hd, hσ⟩ := h j; ⟨σ, hd.trans ht, hσ⟩

/-- A vertex `v` is `1`-loose in `τ` iff `v` is isolated (HuPi23.tex:367; holds for all `k`). -/
theorem isLoose_one_iff_degree_eq_zero [Fintype V] {G : SimpleGraph V} {k : ℕ} {v : V}
    {τ : G.Coloring (Fin k)} :
    IsLoose G k 1 v τ ↔ ∀ u : V, ¬ G.Adj v u := by
  classical
  rw [isLoose_iff_forall_ne_adj]
  refine ⟨fun h u huv ↦ ?_, fun hiso j hj ↦ ?_⟩
  · have hne : τ u ≠ τ v := (τ.valid huv).symm
    obtain ⟨σ, hadj, hσ⟩ := h (τ u) hne
    rw [distanceColoringGraph_one_eq, SimpleGraph.recoloringGraph_adj_iff_existsUnique] at hadj
    obtain ⟨w, hw, huniq⟩ := hadj
    have hneq_v : τ v ≠ σ v := by rw [hσ]; exact hne.symm
    have hwv : w = v := (huniq v hneq_v).symm
    have hσu : σ u = τ u := by_contra fun hne' ↦
      G.ne_of_adj huv (hwv ▸ (huniq u (Ne.symm hne')).symm)
    exact σ.valid huv (hσ.trans hσu.symm)
  · have hvalid : ∀ u : V, G.Adj v u → τ u ≠ j := fun u huv ↦ (hiso u huv).elim
    refine ⟨τ.recolorVertex v j hvalid, ?_, τ.recolorVertex_self v j hvalid⟩
    rw [distanceColoringGraph_one_eq]
    exact τ.recolorVertex_adj_of_ne v hvalid hj

end SolutionSpace

/-! ### Bernoulli-Domination (Definition 3.4, HuPi23.tex:675-681) -/

section BernoulliDomination

/-- A family of `{0, 1}`-valued random variables `X : ι → Ω → ℝ` on `(Ω, P)` is
`Ber(p)`-dominated if `E[∏ i ∈ J, X i] ≤ p ^ |J|` for every finite subset `J` of indices
(Definition 3.4, HuPi23.tex:675-681). -/
def IsBernoulliDominated {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ι → Ω → ℝ) (p : ℝ) : Prop :=
  ∀ J : Finset ι, P[∏ i ∈ J, X i] ≤ p ^ J.card

/-- Definitional expansion of `IsBernoulliDominated`. -/
lemma isBernoulliDominated_def {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ι → Ω → ℝ) (p : ℝ) :
    IsBernoulliDominated P X p = ∀ J : Finset ι, P[∏ i ∈ J, X i] ≤ p ^ J.card := by
  rfl

/-- Characterization of `IsBernoulliDominated`. -/
@[simp]
lemma isBernoulliDominated_iff {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {p : ℝ} :
    IsBernoulliDominated P X p ↔ ∀ J : Finset ι, P[∏ i ∈ J, X i] ≤ p ^ J.card := by
  rfl

/-- Monotonicity of `IsBernoulliDominated` in the parameter `p`. -/
lemma IsBernoulliDominated.mono {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (h : IsBernoulliDominated P X p) : IsBernoulliDominated P X q :=
  fun J ↦ (h J).trans (pow_le_pow_left₀ hp hpq J.card)

/-- Reindexing a `Ber(p)`-dominated family along an injective map preserves `Ber(p)`-domination. -/
lemma IsBernoulliDominated.comp_injective {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {p : ℝ} (h : IsBernoulliDominated P X p)
    {f : κ → ι} (hf : Function.Injective f) :
    IsBernoulliDominated P (fun k ω ↦ X (f k) ω) p := by
  intro J
  let emb : κ ↪ ι := ⟨f, hf⟩
  have hprod : (∏ k ∈ J, fun ω ↦ X (f k) ω) = ∏ i ∈ J.map emb, X i := by
    ext ω; simp [Finset.prod_apply, emb]
  rw [hprod]
  simpa [emb] using h (J.map emb)

end BernoulliDomination

/-! ### Potts Free Energy and Open Conjectures -/

section FreeEnergyAndConjectures

/-- Free energy per variable `f(G, k) = (1 / |V|) ln |C_k(G)|` (Section 2.3, HuPi23.tex:559). -/
noncomputable def freeEnergy {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  Real.log ((kColoringSet G k).card : ℝ) / (Nat.card V : ℝ)

/-- Definitional expansion of `freeEnergy`. -/
lemma freeEnergy_def {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    freeEnergy G k = Real.log ((kColoringSet G k).card : ℝ) / (Nat.card V : ℝ) := by
  rfl

/-- Free energy per variable of the infinite `Δ`-regular tree `T_Δ`:
`f(T_Δ, k) = ln (k * (1 - 1 / k) ^ (Δ / 2))` (Section 2.3, HuPi23.tex:562). -/
noncomputable def treeFreeEnergy (Δ k : ℕ) : ℝ :=
  Real.log ((k : ℝ) * (1 - 1 / (k : ℝ)) ^ ((Δ : ℝ) / 2))

/-- Definitional expansion of `treeFreeEnergy`. -/
lemma treeFreeEnergy_def (Δ k : ℕ) :
    treeFreeEnergy Δ k = Real.log ((k : ℝ) * (1 - 1 / (k : ℝ)) ^ ((Δ : ℝ) / 2)) := by
  rfl

/-- Relative free energy `h(G, k) = f(G, k) / f(T_Δ, k)` (Section 2.3, HuPi23.tex:564). -/
noncomputable def relativeFreeEnergy {V : Type*} [Finite V] (G : SimpleGraph V) (Δ k : ℕ) : ℝ :=
  freeEnergy G k / treeFreeEnergy Δ k

/-- Definitional expansion of `relativeFreeEnergy`. -/
lemma relativeFreeEnergy_def {V : Type*} [Finite V] (G : SimpleGraph V) (Δ k : ℕ) :
    relativeFreeEnergy G Δ k = freeEnergy G k / treeFreeEnergy Δ k := by
  rfl

/-- Open conjecture from Section 2.1.2 (HuPi23.tex:447-449): for every `ε ∈ (0, 1)`, as `Δ → ∞`,
every triangle-free graph `G` of maximum degree at most `Δ` with `(1 - ε) k ln k ≥ Δ` has a
`1`-cluster of `H(G, k, 1)` containing at least a `(1 - o_Δ(1))`-proportion of `C_k(G)`. -/
def TriangleFreeGiantClusterConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ η : ℝ, 0 < η → ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ,
      (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.CliqueFree 3 → (∀ v : Fin n, vertexDegree G v ≤ Δ) →
        ∃ τ₀ : G.Coloring (Fin k),
          (1 - η) * (Fintype.card (G.Coloring (Fin k)) : ℝ) ≤
            (Nat.card {τ : G.Coloring (Fin k) | SameCluster G k 1 τ₀ τ} : ℝ)

/-- Open conjecture from Section 2.3 (HuPi23.tex:570-576): for any family of sequences
`(G_i^Δ)_i` of `Δ`-regular graphs with girth tending to `∞` and any `k(Δ) > (1 + ε) Δ / ln Δ`,
`sup_Δ limsup_{i→∞} h(G_i^Δ, k(Δ)) ≤ lim_{Δ→∞} liminf_{i→∞} h(G_i^Δ, k(Δ)) = 1`. -/
def GrowingGirthFreeEnergyConjecture : Prop :=
  ∀ (n : ℕ → ℕ → ℕ) (G : ∀ Δ i : ℕ, SimpleGraph (Fin (n Δ i))),
    (∀ Δ i, 1 ≤ n Δ i) →
    (∀ Δ i (v : Fin (n Δ i)), vertexDegree (G Δ i) v = Δ) →
    (∀ Δ : ℕ, Filter.Tendsto (fun i ↦ (G Δ i).egirth) Filter.atTop Filter.atTop) →
    ∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ → ℕ),
      (∀ Δ : ℕ, 2 ≤ Δ → (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) < (k Δ : ℝ)) →
      (∀ η : ℝ, 0 < η → ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀,
        ∀ᶠ i in Filter.atTop, 1 - η ≤ relativeFreeEnergy (G Δ i) Δ (k Δ)) ∧
      (∀ Δ : ℕ, 2 ≤ Δ →
        ∀ η : ℝ, 0 < η →
          ∀ᶠ i in Filter.atTop, relativeFreeEnergy (G Δ i) Δ (k Δ) ≤ 1 + η)

end FreeEnergyAndConjectures

end Papers.arxiv_2303_15367
