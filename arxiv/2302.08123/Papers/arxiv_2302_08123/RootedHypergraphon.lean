module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v1,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08123.HypergraphonCodegree

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partially `ℓ`-Labelled Hypergraphs and Rooted Hypergraphon Densities

Formalizes the partially vertex-labelled hypergraph operations and rooted homomorphism density
identities from Section 4 (lines 487–526) of Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **`ℓ`-labelled `k`-graphs (`LabelledHypergraph`, `edgeLabelled`, `unlabel`, `rootedProd`,
   `rootedPow`)**: `F = (V, E, ℓ)` with `V = Fin (ℓ + m)` and roots `0, ..., ℓ - 1`, the single
   labelled `k`-edge `Edge_{k,ℓ}`, the unlabelled hypergraph `⟦F⟧`, the root-glued product `FF'`,
   and the `m`-fold product `F^m`.
2. **Rooted density (`rootedHomDensity`)**: `t_x(F, W)` for `x ∈ [0,1]^{r([ℓ])}`, satisfying:
   - `t_x(Edge_{k,ℓ}, W) = deg_W(x)` (`rootedHomDensity_edgeLabelled`),
   - `t(⟦F⟧, W) = ∫ t_x(F, W) dx` (`homDensity_unlabel`, eq. (17)),
   - `t_x(FF', W) = t_x(F, W) t_x(F', W)` (`rootedHomDensity_rootedProd`, eq. (18)),
   - `t_x(F^m, W) = (t_x(F, W))^m` (`rootedHomDensity_rootedPow`, eq. (19)).

## Main declarations

* `Papers.arxiv_2302_08123.LabelledHypergraph`
* `Papers.arxiv_2302_08123.edgeLabelled`, `Papers.arxiv_2302_08123.unlabel`
* `Papers.arxiv_2302_08123.rootedProd`, `Papers.arxiv_2302_08123.rootedPow`
* `Papers.arxiv_2302_08123.rootedHomDensity`
* `Papers.arxiv_2302_08123.rootedHomDensity_edgeLabelled`
* `Papers.arxiv_2302_08123.homDensity_unlabel`
* `Papers.arxiv_2302_08123.rootedHomDensity_rootedProd`
* `Papers.arxiv_2302_08123.rootedHomDensity_rootedPow`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 4 (lines 488–526), eqs. (16)–(19).
-/

@[expose] public section

open Filter Finset MeasureTheory Set TauCeti TauCeti.UniformHypergraph UniformHypergraphon
open scoped ENNReal Topology

namespace Papers.arxiv_2302_08123

/-! ### Partially `ℓ`-labelled `k`-graphs and algebraic operations -/

section LabelledGraphs

/-- An **`ℓ`-labelled `k`-uniform hypergraph** `F = (V, E, ℓ)` with vertex set
`Fin (ℓ + numUnlabelled)`, where `0, ..., ℓ - 1` are the `ℓ` labelled root vertices. -/
structure LabelledHypergraph (k ℓ : ℕ) where
  /-- Number of unlabelled vertices beyond the `ℓ` roots. -/
  numUnlabelled : ℕ
  /-- Underlying `k`-uniform hypergraph on `Fin (ℓ + numUnlabelled)`. -/
  graph : UniformHypergraph k (Fin (ℓ + numUnlabelled))

/-- Forget the root labels of an `ℓ`-labelled `k`-graph (`⟦F⟧` in eq. (17)). -/
def unlabel {k ℓ : ℕ} (F : LabelledHypergraph k ℓ) :
    UniformHypergraph k (Fin (ℓ + F.numUnlabelled)) :=
  F.graph

/-- Definitional unfolding of `unlabel`. -/
lemma unlabel_def {k ℓ : ℕ} (F : LabelledHypergraph k ℓ) :
    unlabel F = F.graph := rfl

/-- The `ℓ`-labelled single `k`-edge `Edge_{k,ℓ} := ([k], {[k]}, ℓ)` for `ℓ ≤ k`. -/
def edgeLabelled (k ℓ : ℕ) (hℓk : ℓ ≤ k) : LabelledHypergraph k ℓ where
  numUnlabelled := k - ℓ
  graph :=
    { edges := {Finset.univ}
      edge_card := fun e he ↦ by
        rw [Finset.mem_singleton.mp he, Finset.card_univ, Fintype.card_fin]
        exact Nat.add_sub_of_le hℓk }

/-- Definitional unfolding of `edgeLabelled` edge set. -/
lemma edgeLabelled_edges (k ℓ : ℕ) (hℓk : ℓ ≤ k) :
    (edgeLabelled k ℓ hℓk).graph.edges = {Finset.univ} := rfl

/-- Left-factor vertex embedding `Fin (ℓ + m₁) ↪ Fin (ℓ + (m₁ + m₂))` preserving the `ℓ` roots. -/
def leftProdEmb (ℓ m₁ m₂ : ℕ) : Fin (ℓ + m₁) ↪ Fin (ℓ + (m₁ + m₂)) where
  toFun i := ⟨i.1, by omega⟩
  inj' i j h := Fin.ext (Fin.mk.inj h)

/-- Right-factor vertex embedding `Fin (ℓ + m₂) ↪ Fin (ℓ + (m₁ + m₂))` preserving the `ℓ` roots
and shifting unlabelled vertices past `ℓ + m₁`. -/
def rightProdEmb (ℓ m₁ m₂ : ℕ) : Fin (ℓ + m₂) ↪ Fin (ℓ + (m₁ + m₂)) where
  toFun i := if hi : i.1 < ℓ then ⟨i.1, by omega⟩ else ⟨m₁ + i.1, by omega⟩
  inj' i j h := by
    dsimp only at h
    split_ifs at h with hi hj hj
    · exact Fin.ext (Fin.mk.inj h)
    · have := Fin.mk.inj h; omega
    · have := Fin.mk.inj h; omega
    · have := Fin.mk.inj h; exact Fin.ext (by omega)

/-- Root-glued product `FF'` of two `ℓ`-labelled `k`-graphs: identifies their `ℓ` roots and takes
the disjoint union of their unlabelled vertices and the union of their edge sets. -/
def rootedProd {k ℓ : ℕ} (F₁ F₂ : LabelledHypergraph k ℓ) : LabelledHypergraph k ℓ where
  numUnlabelled := F₁.numUnlabelled + F₂.numUnlabelled
  graph :=
    { edges :=
        F₁.graph.edges.map
            (Finset.mapEmbedding (leftProdEmb ℓ F₁.numUnlabelled F₂.numUnlabelled)).toEmbedding ∪
          F₂.graph.edges.map
            (Finset.mapEmbedding (rightProdEmb ℓ F₁.numUnlabelled F₂.numUnlabelled)).toEmbedding
      edge_card := fun e he ↦ by
        rcases Finset.mem_union.mp he with he₁ | he₂
        · rcases Finset.mem_map.mp he₁ with ⟨e₁, he₁', rfl⟩
          simp [F₁.graph.edge_card e₁ he₁']
        · rcases Finset.mem_map.mp he₂ with ⟨e₂, he₂', rfl⟩
          simp [F₂.graph.edge_card e₂ he₂'] }

/-- `m`-fold root-glued product `F^m` of an `ℓ`-labelled `k`-graph `F` (`F^0` is the edgeless
`ℓ`-labelled `k`-graph on the `ℓ` roots). -/
def rootedPow {k ℓ : ℕ} (F : LabelledHypergraph k ℓ) : ℕ → LabelledHypergraph k ℓ
  | 0 => ⟨0, UniformHypergraph.empty k (Fin (ℓ + 0))⟩
  | m + 1 => rootedProd (rootedPow F m) F

end LabelledGraphs

/-! ### Rooted homomorphism density `t_x(F, W)` and Fubini identities -/

section RootedDensity

private lemma prod_Icc_le_one_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    have hprod_le : ∏ i ∈ s, f i ≤ 1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ha'.1, ha'.2]

/-- Embedding `r([ℓ])` into `r(Fin (ℓ + m), k - 1)` when `ℓ < k`. -/
def embedVertexRootIdx {k ℓ : ℕ} (m : ℕ) (hℓk : ℓ < k) (T : BoundedSubIdx (Fin ℓ) ℓ) :
    BoundedSubIdx (Fin (ℓ + m)) (k - 1) :=
  ⟨T.1.map ⟨Fin.castAdd m, Fin.castAdd_injective ℓ m⟩,
    by simp [T.2.1],
    by
      have h1 : #(T.1.map ⟨Fin.castAdd m, Fin.castAdd_injective ℓ m⟩) = #T.1 := Finset.card_map _
      have h2 := T.2.2
      omega⟩

lemma embedVertexRootIdx_injective {k ℓ : ℕ} (m : ℕ) (hℓk : ℓ < k) :
    Function.Injective (embedVertexRootIdx m hℓk) := by
  intro T₁ T₂ h
  apply Subtype.ext
  exact Finset.map_injective ⟨Fin.castAdd m, Fin.castAdd_injective ℓ m⟩ (congrArg Subtype.val h)

/-- Merge `x ∈ [0,1]^{r([ℓ])}` with `y ∈ [0,1]^{r(Fin (ℓ + m), k - 1)}`. -/
noncomputable def mergeVertexRootCoord {k ℓ : ℕ} (m : ℕ) (hℓk : ℓ < k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ)
    (y : BoundedSubIdx (Fin (ℓ + m)) (k - 1) → ℝ) :
    BoundedSubIdx (Fin (ℓ + m)) (k - 1) → ℝ :=
  fun S ↦
    if h : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m hℓk T = S then x (Classical.choose h)
    else y S

lemma mergeVertexRootCoord_embedVertexRootIdx {k ℓ : ℕ} (m : ℕ) (hℓk : ℓ < k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ)
    (y : BoundedSubIdx (Fin (ℓ + m)) (k - 1) → ℝ)
    (T : BoundedSubIdx (Fin ℓ) ℓ) :
    mergeVertexRootCoord m hℓk x y (embedVertexRootIdx m hℓk T) = x T := by
  have hex : ∃ T', embedVertexRootIdx m hℓk T' = embedVertexRootIdx m hℓk T := ⟨T, rfl⟩
  simp only [mergeVertexRootCoord, hex, ↓reduceDIte]
  rw [embedVertexRootIdx_injective m hℓk (Classical.choose_spec hex)]

lemma measurable_mergeVertexRootCoord {k ℓ : ℕ} (m : ℕ) (hℓk : ℓ < k) :
    Measurable (fun p : (BoundedSubIdx (Fin ℓ) ℓ → ℝ) ×
        (BoundedSubIdx (Fin (ℓ + m)) (k - 1) → ℝ) ↦
      mergeVertexRootCoord m hℓk p.1 p.2) := by
  refine measurable_pi_iff.mpr fun S ↦ ?_
  dsimp only [mergeVertexRootCoord]
  split_ifs with h
  · exact (measurable_pi_apply (Classical.choose h)).comp measurable_fst
  · exact (measurable_pi_apply S).comp measurable_snd

/-- Product Lebesgue measure on `[0,1]^{r(Fin (ℓ + m), k - 1)}`. -/
noncomputable abbrev vertexCubeMeasure (k ℓ m : ℕ) :
    Measure (BoundedSubIdx (Fin (ℓ + m)) (k - 1) → ℝ) :=
  Measure.pi fun _ : BoundedSubIdx (Fin (ℓ + m)) (k - 1) ↦ unitIntervalMeasure

lemma measurePreserving_mergeVertexRootCoord {k ℓ : ℕ} (m : ℕ) (hℓk : ℓ < k) :
    MeasurePreserving
      (fun p : (BoundedSubIdx (Fin ℓ) ℓ → ℝ) ×
          (BoundedSubIdx (Fin (ℓ + m)) (k - 1) → ℝ) ↦
        mergeVertexRootCoord m hℓk p.1 p.2)
      ((rootCubeMeasure ℓ).prod (vertexCubeMeasure k ℓ m))
      (vertexCubeMeasure k ℓ m) := by
  refine ⟨measurable_mergeVertexRootCoord m hℓk, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_mergeVertexRootCoord m hℓk) (MeasurableSet.univ_pi hs)]
  let emb := embedVertexRootIdx (k := k) (ℓ := ℓ) m hℓk
  let sR : BoundedSubIdx (Fin ℓ) ℓ → Set ℝ := fun T ↦ s (emb T)
  let sY : BoundedSubIdx (Fin (ℓ + m)) (k - 1) → Set ℝ := fun S ↦
    if ∃ T, emb T = S then Set.univ else s S
  have hpre :
      (fun p : (BoundedSubIdx (Fin ℓ) ℓ → ℝ) ×
          (BoundedSubIdx (Fin (ℓ + m)) (k - 1) → ℝ) ↦
        mergeVertexRootCoord m hℓk p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi sR) ×ˢ (Set.univ.pi sY) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mergeVertexRootCoord, sR, sY, emb]
    constructor
    · intro h
      refine ⟨fun T ↦ ?_, fun S ↦ ?_⟩
      · have hT := h (embedVertexRootIdx m hℓk T)
        have hex : ∃ T', embedVertexRootIdx m hℓk T' = embedVertexRootIdx m hℓk T := ⟨T, rfl⟩
        simp only [hex, ↓reduceDIte] at hT
        rwa [embedVertexRootIdx_injective m hℓk (Classical.choose_spec hex)] at hT
      · by_cases hex : ∃ T, embedVertexRootIdx m hℓk T = S
        · simp [hex]
        · have hS := h S
          simp only [hex, ↓reduceDIte] at hS
          simp [hex, hS]
    · rintro ⟨hx, hy⟩ S
      by_cases hex : ∃ T, embedVertexRootIdx m hℓk T = S
      · obtain ⟨T, rfl⟩ := hex
        split_ifs with h'
        · rw [embedVertexRootIdx_injective m hℓk (Classical.choose_spec h')]
          exact hx T
        · exact absurd ⟨T, rfl⟩ h'
      · have hS := hy S
        simp only [hex, ↓reduceIte] at hS
        simpa only [hex, ↓reduceDIte] using hS
  rw [hpre, Measure.prod_prod, Measure.pi_pi _ sR, Measure.pi_pi _ sY]
  have hprodY : (∏ S : BoundedSubIdx (Fin (ℓ + m)) (k - 1), unitIntervalMeasure (sY S)) =
      ∏ S ∈ Finset.univ \ (Finset.univ.image emb), unitIntervalMeasure (s S) := by
    rw [← Finset.prod_subset Finset.sdiff_subset]
    · refine Finset.prod_congr rfl fun S hS ↦ ?_
      have hnot : ¬ ∃ T, emb T = S := fun ⟨T, hT⟩ ↦
        (Finset.mem_sdiff.mp hS).2 (Finset.mem_image.mpr ⟨T, Finset.mem_univ T, hT⟩)
      simp only [sY, hnot, ↓reduceIte]
    · intro S _ hnot
      have hex : ∃ T, emb T = S := by
        by_contra hno
        exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ S, fun him ↦ by
          rcases Finset.mem_image.mp him with ⟨T, _, hT⟩
          exact hno ⟨T, hT⟩⟩)
      simp only [sY, hex, ↓reduceIte, measure_univ]
  rw [hprodY]
  have hprodR : (∏ T : BoundedSubIdx (Fin ℓ) ℓ, unitIntervalMeasure (sR T)) =
      ∏ S ∈ Finset.univ.image emb, unitIntervalMeasure (s S) := by
    rw [Finset.prod_image fun a _ b _ h ↦ embedVertexRootIdx_injective m hℓk h]
  rw [hprodR, mul_comm, Finset.prod_sdiff (Finset.subset_univ _)]

/-- The **(`x`-rooted) density** `t_x(F, W)` of an `ℓ`-labelled `k`-graph `F` in a `k`-hypergraphon
`W` at `x ∈ [0,1]^{r([ℓ])}` (eq. (16)). -/
noncomputable def rootedHomDensity {k ℓ : ℕ} (F : LabelledHypergraph k ℓ)
    (W : Hypergraphon k) (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) : ℝ :=
  if hℓk : ℓ < k then
    ∫ y : BoundedSubIdx (Fin (ℓ + F.numUnlabelled)) (k - 1) → ℝ,
      (∏ e ∈ F.graph.edges.attach,
        W.edgeEval e.1 (F.graph.edge_card e.1 e.2) (mergeVertexRootCoord F.numUnlabelled hℓk x y))
      ∂vertexCubeMeasure k ℓ F.numUnlabelled
  else 0

lemma measurable_rootedHomDensity {k ℓ : ℕ} (F : LabelledHypergraph k ℓ) (W : Hypergraphon k) :
    Measurable (rootedHomDensity F W) := by
  change Measurable fun x ↦ rootedHomDensity F W x
  simp_rw [rootedHomDensity]
  split_ifs with hℓk
  · have hmeas_p : Measurable
        (fun p : (BoundedSubIdx (Fin ℓ) ℓ → ℝ) ×
            (BoundedSubIdx (Fin (ℓ + F.numUnlabelled)) (k - 1) → ℝ) ↦
          ∏ e ∈ F.graph.edges.attach,
            W.edgeEval e.1 (F.graph.edge_card e.1 e.2)
              (mergeVertexRootCoord F.numUnlabelled hℓk p.1 p.2)) :=
      Finset.measurable_fun_prod Finset.univ fun e _ ↦
        (W.measurable_edgeEval e.1 (F.graph.edge_card e.1 e.2)).comp
          (measurable_mergeVertexRootCoord F.numUnlabelled hℓk)
    exact hmeas_p.stronglyMeasurable.integral_prod_right'.measurable
  · exact measurable_const

lemma rootedHomDensity_nonneg {k ℓ : ℕ} (F : LabelledHypergraph k ℓ)
    (W : Hypergraphon k) (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    0 ≤ rootedHomDensity F W x := by
  dsimp only [rootedHomDensity]
  split_ifs with hℓk
  · refine integral_nonneg fun y ↦ Finset.prod_nonneg fun e _ ↦ ?_
    exact (W.edgeEval_mem_Icc e.1 _ _).1
  · exact le_rfl

lemma rootedHomDensity_le_one {k ℓ : ℕ} (F : LabelledHypergraph k ℓ)
    (W : Hypergraphon k) (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    rootedHomDensity F W x ≤ 1 := by
  dsimp only [rootedHomDensity]
  split_ifs with hℓk
  · calc ∫ y : BoundedSubIdx (Fin (ℓ + F.numUnlabelled)) (k - 1) → ℝ,
            (∏ e ∈ F.graph.edges.attach,
              W.edgeEval e.1 (F.graph.edge_card e.1 e.2)
                (mergeVertexRootCoord F.numUnlabelled hℓk x y))
            ∂vertexCubeMeasure k ℓ F.numUnlabelled
        ≤ ∫ _y : BoundedSubIdx (Fin (ℓ + F.numUnlabelled)) (k - 1) → ℝ,
            (1 : ℝ) ∂vertexCubeMeasure k ℓ F.numUnlabelled := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun y ↦ Finset.prod_nonneg fun e _ ↦
              (W.edgeEval_mem_Icc e.1 _ _).1)
            (integrable_const (1 : ℝ))
            (Eventually.of_forall fun y ↦
              prod_Icc_le_one_aux _ _ fun e _ ↦ W.edgeEval_mem_Icc e.1 _ _)
      _ = 1 := by simp [vertexCubeMeasure]
  · exact zero_le_one

/-- **Average of rooted density (eq. (17))**: for `ℓ < k` and every
`ℓ`-labelled `k`-graph `F`, `t(⟦F⟧, W) = ∫ t_x(F, W) dx`. -/
theorem homDensity_unlabel {k ℓ : ℕ} (hℓk : ℓ < k) (F : LabelledHypergraph k ℓ)
    (W : Hypergraphon k) :
    W.homDensity (unlabel F) = ∫ x, rootedHomDensity F W x ∂rootCubeMeasure ℓ := by
  rw [Hypergraphon.homDensity_def]
  let g : (BoundedSubIdx (Fin (ℓ + F.numUnlabelled)) (k - 1) → ℝ) → ℝ := fun z ↦
    ∏ e ∈ F.graph.edges.attach, W.edgeEval e.1 (F.graph.edge_card e.1 e.2) z
  have hg_meas : Measurable g :=
    Finset.measurable_fun_prod Finset.univ fun e _ ↦
      W.measurable_edgeEval e.1 (F.graph.edge_card e.1 e.2)
  have hg_int : Integrable g (vertexCubeMeasure k ℓ F.numUnlabelled) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ ↦
        (W.edgeEval_mem_Icc e.1 _ z).1)]
      exact prod_Icc_le_one_aux _ _ fun e _ ↦ W.edgeEval_mem_Icc e.1 _ z)
  have hmp := measurePreserving_mergeVertexRootCoord (k := k) (ℓ := ℓ) F.numUnlabelled hℓk
  change (∫ z, g z ∂vertexCubeMeasure k ℓ F.numUnlabelled) =
    ∫ x, rootedHomDensity F W x ∂rootCubeMeasure ℓ
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hg_int.aestronglyMeasurable)]
  have hg_int_prod : Integrable
      (fun p : (BoundedSubIdx (Fin ℓ) ℓ → ℝ) ×
          (BoundedSubIdx (Fin (ℓ + F.numUnlabelled)) (k - 1) → ℝ) ↦
        g (mergeVertexRootCoord F.numUnlabelled hℓk p.1 p.2))
      ((rootCubeMeasure ℓ).prod (vertexCubeMeasure k ℓ F.numUnlabelled)) :=
    hmp.integrable_comp_of_integrable hg_int
  rw [MeasureTheory.integral_prod _ hg_int_prod]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [rootedHomDensity, hℓk, g]

/-- **Rooted density of a single labelled edge**: for `ℓ < k`,
`t_x(Edge_{k,ℓ}, W) = deg_W(x)`. -/
theorem rootedHomDensity_edgeLabelled {k ℓ : ℕ} (hℓk : ℓ < k) (W : Hypergraphon k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    rootedHomDensity (edgeLabelled k ℓ hℓk.le) W x = hypergraphonSubDegree k ℓ W x := by
  simp only [rootedHomDensity, hypergraphonSubDegree_def, hℓk, ↓reduceDIte]
  let eqV : Fin (ℓ + (k - ℓ)) ≃ Fin k := finCongr (Nat.add_sub_of_le hℓk.le)
  let eqIdx : BoundedSubIdx (Fin (ℓ + (k - ℓ))) (k - 1) ≃ ProperSubIdx k :=
    { toFun := fun S ↦ ⟨S.1.map eqV.toEmbedding, by simp [S.2.1], by simp [S.2.2]⟩
      invFun := fun S ↦ ⟨S.1.map eqV.symm.toEmbedding, by simp [S.2.1], by simp [S.2.2]⟩
      left_inv := fun S ↦ Subtype.ext (by ext v; simp)
      right_inv := fun S ↦ Subtype.ext (by ext v; simp) }
  have hmp : MeasurePreserving (fun y S ↦ y (eqIdx.symm S))
      (vertexCubeMeasure k ℓ (k - ℓ)) (edgeCubeMeasure k) := by
    change MeasurePreserving (fun y S ↦ y (eqIdx.symm S))
      (Measure.pi fun _ ↦ unitIntervalMeasure) (Measure.pi fun _ ↦ unitIntervalMeasure)
    exact measurePreserving_pi_comp_emb unitIntervalMeasure eqIdx.symm.injective
  have hmeas_W : Measurable (fun z : ProperSubIdx k → ℝ ↦ W.toFun (mergeRootCoord hℓk x z)) :=
    W.measurable_toFun.comp ((measurable_mergeRootCoord hℓk).comp
      (measurable_const.prodMk measurable_id))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hmeas_W.aestronglyMeasurable)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hcard1 : (edgeLabelled k ℓ hℓk.le).graph.edges =
      ({Finset.univ} : Finset (Finset (Fin (ℓ + (edgeLabelled k ℓ hℓk.le).numUnlabelled)))) :=
    rfl
  have hsingleton : (edgeLabelled k ℓ hℓk.le).graph.edges.attach =
      {⟨Finset.univ, by rw [hcard1]; exact Finset.mem_singleton_self _⟩} := by
    ext e
    simp only [Finset.mem_attach, true_iff, Finset.mem_singleton]
    have he : e.1 ∈ ({Finset.univ} : Finset (Finset (Fin (ℓ + (k - ℓ))))) := e.2
    exact Subtype.ext (Finset.mem_singleton.mp he)
  rw [hsingleton, Finset.prod_singleton]
  let φ : Fin k ≃ (Finset.univ : Finset (Fin (ℓ + (k - ℓ)))) :=
    { toFun := fun i ↦ ⟨eqV.symm i, Finset.mem_univ _⟩
      invFun := fun v ↦ eqV v.1
      left_inv := fun i ↦ by simp
      right_inv := fun v ↦ Subtype.ext (by simp) }
  have hecard : #(Finset.univ : Finset (Fin (ℓ + (k - ℓ)))) = k := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.add_sub_of_le hℓk.le
  change W.edgeEval (Finset.univ : Finset (Fin (ℓ + (k - ℓ)))) hecard
      (mergeVertexRootCoord (k - ℓ) hℓk x y) =
    W.toFun (mergeRootCoord hℓk x fun S ↦ y (eqIdx.symm S))
  rw [W.edgeEval_eq_of_equiv Finset.univ hecard φ (mergeVertexRootCoord (k - ℓ) hℓk x y)]
  congr 1
  ext S
  rw [restrictEdge_apply, mergeRootCoord_apply]
  dsimp only [mergeVertexRootCoord]
  let S' : BoundedSubIdx (Fin (ℓ + (k - ℓ))) (k - 1) :=
    ⟨S.1.map (φ.toEmbedding.trans (Function.Embedding.subtype _)),
      by simp [S.2.1], by simp [S.2.2]⟩
  have hmem_iff (T : BoundedSubIdx (Fin ℓ) ℓ) :
      embedRootIdx hℓk T = S ↔ embedVertexRootIdx (k - ℓ) hℓk T = S' := by
    constructor
    · rintro rfl
      refine Subtype.ext ?_
      ext v
      simp only [embedVertexRootIdx, embedRootIdx_def, S', Finset.mem_map,
        Function.Embedding.coeFn_mk, Function.Embedding.trans_apply,
        Function.Embedding.coe_subtype, φ]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j.1, by omega⟩, ⟨j, hj, rfl⟩, Fin.ext rfl⟩
      · rintro ⟨i, ⟨j, hj, rfl⟩, hv⟩
        exact ⟨j, hj, Fin.ext (by simpa [eqV] using congrArg Fin.val hv)⟩
    · intro hT
      refine Subtype.ext ?_
      have hT' := congrArg (Finset.map eqV.toEmbedding ∘ Subtype.val) hT
      have hS'_map : S'.1.map eqV.toEmbedding = S.1 := by
        ext i
        simp only [S', Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Function.Embedding.coe_subtype, φ]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, ha'⟩ ↦ by simpa [eqV] using ha' ▸ ha,
          fun hi ↦ ⟨eqV.symm i, ⟨i, hi, rfl⟩, eqV.apply_symm_apply i⟩⟩
      rw [Function.comp_apply, Function.comp_apply, hS'_map] at hT'
      rw [← hT']
      ext i
      simp only [embedRootIdx_def, embedVertexRootIdx, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨j, hj, hjEq⟩ ↦
          ⟨Fin.castAdd (k - ℓ) j, ⟨j, hj, rfl⟩, Fin.ext (by subst hjEq; rfl)⟩,
        fun ⟨_, ⟨j, hj, rfl⟩, hv⟩ ↦
          ⟨j, hj, Fin.ext (by simpa [eqV] using congrArg Fin.val hv)⟩⟩
  have hex_iff :
      (∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = S) ↔
      (∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx (k - ℓ) hℓk T = S') :=
    exists_congr hmem_iff
  by_cases hex : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = S
  · have hex2 := hex_iff.mp hex
    dsimp only [S'] at hex2
    simp only [hex, hex2, ↓reduceDIte]
    congr 1
    apply embedRootIdx_injective hℓk
    rw [Classical.choose_spec hex, (hmem_iff _).mpr (Classical.choose_spec hex2)]
  · have hnot2 : ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx (k - ℓ) hℓk T = S' :=
      fun h ↦ hex (hex_iff.mpr h)
    dsimp only [S'] at hnot2
    simp only [hex, hnot2, ↓reduceDIte]
    congr 1

private lemma leftProdEmb_val (ℓ m₁ m₂ : ℕ) (i : Fin (ℓ + m₁)) :
    (leftProdEmb ℓ m₁ m₂ i).1 = i.1 := rfl

private lemma rightProdEmb_apply (ℓ m₁ m₂ : ℕ) (i : Fin (ℓ + m₂)) :
    rightProdEmb ℓ m₁ m₂ i =
      if i.1 < ℓ then ⟨i.1, by omega⟩ else ⟨m₁ + i.1, by omega⟩ :=
  rfl

private lemma rightProdEmb_lt {ℓ m₁ m₂ : ℕ} (i : Fin (ℓ + m₂)) (hi : i.1 < ℓ) :
    rightProdEmb ℓ m₁ m₂ i = ⟨i.1, by omega⟩ := by
  rw [rightProdEmb_apply]
  simp only [hi, ↓reduceIte]

private lemma rightProdEmb_val (ℓ m₁ m₂ : ℕ) (i : Fin (ℓ + m₂)) :
    (rightProdEmb ℓ m₁ m₂ i).1 = if i.1 < ℓ then i.1 else m₁ + i.1 := by
  rw [rightProdEmb_apply]
  split_ifs <;> rfl

private def liftLeftIdx {k ℓ : ℕ} (m₁ m₂ : ℕ) (S : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1)) :
    BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) :=
  ⟨S.1.map (leftProdEmb ℓ m₁ m₂), by simp [S.2.1], by simp [S.2.2]⟩

private def liftRightIdx {k ℓ : ℕ} (m₁ m₂ : ℕ) (S : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1)) :
    BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) :=
  ⟨S.1.map (rightProdEmb ℓ m₁ m₂), by simp [S.2.1], by simp [S.2.2]⟩

private lemma liftLeftIdx_injective {k ℓ : ℕ} (m₁ m₂ : ℕ) :
    Function.Injective (liftLeftIdx (k := k) (ℓ := ℓ) m₁ m₂) := fun _ _ h ↦
  Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

private lemma liftRightIdx_injective {k ℓ : ℕ} (m₁ m₂ : ℕ) :
    Function.Injective (liftRightIdx (k := k) (ℓ := ℓ) m₁ m₂) := fun _ _ h ↦
  Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

private lemma liftLeftIdx_embedVertexRootIdx {k ℓ : ℕ} (m₁ m₂ : ℕ) (hℓk : ℓ < k)
    (T : BoundedSubIdx (Fin ℓ) ℓ) :
    liftLeftIdx m₁ m₂ (embedVertexRootIdx m₁ hℓk T) = embedVertexRootIdx (m₁ + m₂) hℓk T := by
  apply Subtype.ext
  ext v
  simp only [liftLeftIdx, embedVertexRootIdx, leftProdEmb, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, Fin.ext rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Fin.castAdd m₁ j, ⟨j, hj, rfl⟩, Fin.ext rfl⟩

private lemma liftRightIdx_embedVertexRootIdx {k ℓ : ℕ} (m₁ m₂ : ℕ) (hℓk : ℓ < k)
    (T : BoundedSubIdx (Fin ℓ) ℓ) :
    liftRightIdx m₁ m₂ (embedVertexRootIdx m₂ hℓk T) = embedVertexRootIdx (m₁ + m₂) hℓk T := by
  apply Subtype.ext
  ext v
  simp only [liftRightIdx, embedVertexRootIdx, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
    rw [rightProdEmb_lt (Fin.castAdd m₂ j) j.2]
    exact ⟨j, hj, Fin.ext rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Fin.castAdd m₂ j, ⟨j, hj, rfl⟩, ?_⟩
    rw [rightProdEmb_lt (Fin.castAdd m₂ j) j.2]
    exact Fin.ext rfl

private lemma liftLeftIdx_ne_liftRightIdx {k ℓ : ℕ} (m₁ m₂ : ℕ) (hℓk : ℓ < k)
    {S₁ : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1)}
    (hS₁ : ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₁ hℓk T = S₁)
    {S₂ : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1)} :
    liftLeftIdx m₁ m₂ S₁ ≠ liftRightIdx m₁ m₂ S₂ := by
  intro hEq
  apply hS₁
  have hS₁_sub : ∀ u ∈ S₁.1, u.1 < ℓ := by
    intro u hu
    have huL : leftProdEmb ℓ m₁ m₂ u ∈ (liftLeftIdx m₁ m₂ S₁).1 :=
      Finset.mem_map_of_mem _ hu
    rw [hEq] at huL
    rcases Finset.mem_map.mp huL with ⟨v, _, hv⟩
    have hval := congrArg Fin.val hv
    change (rightProdEmb ℓ m₁ m₂ v).1 = (leftProdEmb ℓ m₁ m₂ u).1 at hval
    rw [rightProdEmb_val, leftProdEmb_val] at hval
    split_ifs at hval <;> omega
  let Tset : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦ Fin.castAdd m₁ j ∈ S₁.1
  have hTmap : Tset.map ⟨Fin.castAdd m₁, Fin.castAdd_injective ℓ m₁⟩ = S₁.1 := by
    ext u
    simp only [Tset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hu
      have hcast : Fin.castAdd m₁ ⟨u.1, hS₁_sub u hu⟩ = u := Fin.ext rfl
      exact ⟨⟨u.1, hS₁_sub u hu⟩, hcast.symm ▸ hu, hcast⟩
  have hTcard : #Tset = #S₁.1 := by
    rw [← hTmap, Finset.card_map]
  refine ⟨⟨Tset, by rw [hTcard]; exact S₁.2.1,
    (Finset.card_le_univ Tset).trans_eq (Fintype.card_fin ℓ)⟩, Subtype.ext hTmap⟩

/-- **Product identity for rooted homomorphism density (eq. (18))**:
for `ℓ < k`, `t_x(FF', W) = t_x(F, W) · t_x(F', W)`. -/
theorem rootedHomDensity_rootedProd {k ℓ : ℕ} (hℓk : ℓ < k)
    (F₁ F₂ : LabelledHypergraph k ℓ) (W : Hypergraphon k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    rootedHomDensity (rootedProd F₁ F₂) W x =
      rootedHomDensity F₁ W x * rootedHomDensity F₂ W x := by
  let m₁ := F₁.numUnlabelled
  let m₂ := F₂.numUnlabelled
  change rootedHomDensity (rootedProd F₁ F₂) W x =
    rootedHomDensity F₁ W x * rootedHomDensity F₂ W x
  simp only [rootedHomDensity, hℓk, ↓reduceDIte]
  let nonRoot₁ := {S : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1) //
    ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₁ hℓk T = S}
  let nonRoot₂ := {S : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1) //
    ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₂ hℓk T = S}
  let embSum : nonRoot₁ ⊕ nonRoot₂ → BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1)
    | Sum.inl S => liftLeftIdx m₁ m₂ S.1
    | Sum.inr S => liftRightIdx m₁ m₂ S.1
  have hemb_inj : Function.Injective embSum := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (liftLeftIdx_injective m₁ m₂ hab))
      | inr b => exact absurd hab (liftLeftIdx_ne_liftRightIdx m₁ m₂ hℓk a.2)
    | inr a =>
      cases b with
      | inl b => exact absurd hab.symm (liftLeftIdx_ne_liftRightIdx m₁ m₂ hℓk b.2)
      | inr b => exact congrArg Sum.inr (Subtype.ext (liftRightIdx_injective m₁ m₂ hab))
  let μ₁ := Measure.pi fun _ : nonRoot₁ ↦ unitIntervalMeasure
  let μ₂ := Measure.pi fun _ : nonRoot₂ ↦ unitIntervalMeasure
  let proj : (BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) → ℝ) →
      (nonRoot₁ → ℝ) × (nonRoot₂ → ℝ) :=
    fun y ↦ (fun S ↦ y (liftLeftIdx m₁ m₂ S.1), fun S ↦ y (liftRightIdx m₁ m₂ S.1))
  have hmp_sum : MeasurePreserving
      (fun (y : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) → ℝ) p ↦ y (embSum p))
      (vertexCubeMeasure k ℓ (m₁ + m₂))
      (Measure.pi fun _ : nonRoot₁ ⊕ nonRoot₂ ↦ unitIntervalMeasure) :=
    measurePreserving_pi_comp_emb unitIntervalMeasure hemb_inj
  have hmp_split : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : nonRoot₁ ⊕ nonRoot₂ ↦ ℝ))
      (Measure.pi fun _ : nonRoot₁ ⊕ nonRoot₂ ↦ unitIntervalMeasure) (μ₁.prod μ₂) :=
    measurePreserving_sumPiEquivProdPi (fun _ : nonRoot₁ ⊕ nonRoot₂ ↦ unitIntervalMeasure)
  have hmp_proj : MeasurePreserving proj (vertexCubeMeasure k ℓ (m₁ + m₂)) (μ₁.prod μ₂) :=
    hmp_split.comp hmp_sum
  let merge₁ (u₁ : nonRoot₁ → ℝ) : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1) → ℝ := fun S ↦
    if h : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₁ hℓk T = S then
      x (Classical.choose h)
    else u₁ ⟨S, h⟩
  let merge₂ (u₂ : nonRoot₂ → ℝ) : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1) → ℝ := fun S ↦
    if h : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₂ hℓk T = S then
      x (Classical.choose h)
    else u₂ ⟨S, h⟩
  let f₁ (u₁ : nonRoot₁ → ℝ) : ℝ :=
    ∏ e ∈ F₁.graph.edges.attach, W.edgeEval e.1 (F₁.graph.edge_card e.1 e.2) (merge₁ u₁)
  let f₂ (u₂ : nonRoot₂ → ℝ) : ℝ :=
    ∏ e ∈ F₂.graph.edges.attach, W.edgeEval e.1 (F₂.graph.edge_card e.1 e.2) (merge₂ u₂)
  have hprod_split : ∀ y : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) → ℝ,
      (∏ e ∈ (rootedProd F₁ F₂).graph.edges.attach,
        W.edgeEval e.1 ((rootedProd F₁ F₂).graph.edge_card e.1 e.2)
          (mergeVertexRootCoord (m₁ + m₂) hℓk x y)) =
      f₁ (proj y).1 * f₂ (proj y).2 := by
    intro y
    let embL := Finset.mapEmbedding (leftProdEmb ℓ m₁ m₂)
    let embR := Finset.mapEmbedding (rightProdEmb ℓ m₁ m₂)
    have hdisj : Disjoint (F₁.graph.edges.map embL.toEmbedding)
        (F₂.graph.edges.map embR.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro e heL heR
      rcases Finset.mem_map.mp heL with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_map.mp heR with ⟨e₂, _, hEq⟩
      have he₁_card : #e₁ = k := F₁.graph.edge_card e₁ he₁
      have hex_ge : ∃ v ∈ e₁, ℓ ≤ v.1 := by
        by_contra hall
        push Not at hall
        have hsub : e₁ ⊆ Finset.univ.filter fun v : Fin (ℓ + m₁) ↦ v.1 < ℓ := fun v hv ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v hv⟩
        have hcard_le := Finset.card_le_card hsub
        have hcard_flt : #(Finset.univ.filter fun v : Fin (ℓ + m₁) ↦ v.1 < ℓ) ≤ ℓ := by
          refine (Finset.card_le_card_of_injOn (fun v : Fin (ℓ + m₁) ↦ v.1)
            (fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hv).2))
            (fun _ _ _ _ h ↦ Fin.ext h)).trans (by simp)
        omega
      rcases hex_ge with ⟨v, hv, hvge⟩
      have hv_mem : leftProdEmb ℓ m₁ m₂ v ∈ embR e₂ := hEq ▸ Finset.mem_map_of_mem _ hv
      dsimp only [embR, Finset.mapEmbedding_apply] at hv_mem
      rcases Finset.mem_map.mp hv_mem with ⟨w, _, hw⟩
      have hval := congrArg Fin.val hw
      rw [rightProdEmb_val, leftProdEmb_val] at hval
      split_ifs at hval <;> omega
    have hunion_prod :
        (∏ e ∈ (rootedProd F₁ F₂).graph.edges.attach,
          W.edgeEval e.1 ((rootedProd F₁ F₂).graph.edge_card e.1 e.2)
            (mergeVertexRootCoord (m₁ + m₂) hℓk x y)) =
        (∏ e ∈ F₁.graph.edges.attach,
          W.edgeEval (embL e.1) ((rootedProd F₁ F₂).graph.edge_card (embL e.1)
            (Finset.mem_union_left _ (Finset.mem_map_of_mem _ e.2)))
            (mergeVertexRootCoord (m₁ + m₂) hℓk x y)) *
        (∏ e ∈ F₂.graph.edges.attach,
          W.edgeEval (embR e.1) ((rootedProd F₁ F₂).graph.edge_card (embR e.1)
            (Finset.mem_union_right _ (Finset.mem_map_of_mem _ e.2)))
            (mergeVertexRootCoord (m₁ + m₂) hℓk x y)) := by
      classical
      let term : Finset (Fin (ℓ + (m₁ + m₂))) → ℝ := fun e ↦
        if he : e ∈ (rootedProd F₁ F₂).graph.edges then
          W.edgeEval e ((rootedProd F₁ F₂).graph.edge_card e he)
            (mergeVertexRootCoord (m₁ + m₂) hℓk x y)
        else 0
      have h1 :
          (∏ e ∈ (rootedProd F₁ F₂).graph.edges.attach,
            W.edgeEval e.1 ((rootedProd F₁ F₂).graph.edge_card e.1 e.2)
              (mergeVertexRootCoord (m₁ + m₂) hℓk x y)) =
          ∏ e ∈ (rootedProd F₁ F₂).graph.edges, term e := by
        rw [← Finset.prod_attach (rootedProd F₁ F₂).graph.edges term]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        have he := e.2
        dsimp only [term]
        split_ifs
        · rfl
        · contradiction
      rw [h1]
      change (∏ e ∈ (F₁.graph.edges.map embL.toEmbedding ∪
        F₂.graph.edges.map embR.toEmbedding), term e) = _
      rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map,
        ← Finset.prod_attach F₁.graph.edges, ← Finset.prod_attach F₂.graph.edges]
      congr 1
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        have hm : embL.toEmbedding e.1 ∈ (rootedProd F₁ F₂).graph.edges :=
          Finset.mem_union_left _ (Finset.mem_map_of_mem _ e.2)
        dsimp only [term]
        split_ifs
        rfl
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        have hm : embR.toEmbedding e.1 ∈ (rootedProd F₁ F₂).graph.edges :=
          Finset.mem_union_right _ (Finset.mem_map_of_mem _ e.2)
        dsimp only [term]
        split_ifs
        rfl
    rw [hunion_prod]
    congr 1
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      let φ₁ : Fin k ≃ e.1 :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe e.1).trans (F₁.graph.edge_card e.1 e.2))).symm
      let φL : Fin k ≃ embL e.1 :=
        { toFun := fun i ↦ ⟨leftProdEmb ℓ m₁ m₂ (φ₁ i).1,
            Finset.mem_map_of_mem _ (φ₁ i).2⟩
          invFun := fun v ↦
            φ₁.symm ⟨Classical.choose (Finset.mem_map.mp v.2),
              (Classical.choose_spec (Finset.mem_map.mp v.2)).1⟩
          left_inv := fun i ↦ by
            have hspec := Classical.choose_spec (Finset.mem_map.mp
              (Finset.mem_map_of_mem (leftProdEmb ℓ m₁ m₂) (φ₁ i).2))
            have hch : Classical.choose (Finset.mem_map.mp
                (Finset.mem_map_of_mem (leftProdEmb ℓ m₁ m₂) (φ₁ i).2)) = (φ₁ i).1 :=
              (leftProdEmb ℓ m₁ m₂).injective hspec.2
            rw [Equiv.symm_apply_eq]
            exact Subtype.ext hch
          right_inv := fun v ↦ by
            apply Subtype.ext
            have h1 := congrArg Subtype.val (φ₁.apply_symm_apply
              ⟨Classical.choose (Finset.mem_map.mp v.2),
                (Classical.choose_spec (Finset.mem_map.mp v.2)).1⟩)
            dsimp only at h1 ⊢
            rw [h1]
            exact (Classical.choose_spec (Finset.mem_map.mp v.2)).2 }
      rw [W.edgeEval_eq_of_equiv e.1 (F₁.graph.edge_card e.1 e.2) φ₁,
        W.edgeEval_eq_of_equiv (embL e.1)
          ((rootedProd F₁ F₂).graph.edge_card (embL e.1)
            (Finset.mem_union_left _ (Finset.mem_map_of_mem _ e.2))) φL]
      congr 1
      ext A
      let S : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1) :=
        ⟨A.1.map (φ₁.toEmbedding.trans (Function.Embedding.subtype _)),
          by simp [A.2.1], by simp [A.2.2]⟩
      have hSL : (⟨A.1.map (φL.toEmbedding.trans (Function.Embedding.subtype _)),
          by simp [A.2.1], by simp [A.2.2]⟩ : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1)) =
          liftLeftIdx m₁ m₂ S := by
        apply Subtype.ext
        ext v
        simp [S, liftLeftIdx, φL]
      rw [restrictEdge_apply, restrictEdge_apply, hSL]
      change mergeVertexRootCoord (m₁ + m₂) hℓk x y (liftLeftIdx m₁ m₂ S) = merge₁ (proj y).1 S
      have hex_iff :
          (∃ T : BoundedSubIdx (Fin ℓ) ℓ,
            embedVertexRootIdx (m₁ + m₂) hℓk T = liftLeftIdx m₁ m₂ S) ↔
          (∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₁ hℓk T = S) := by
        constructor
        · rintro ⟨T, hT⟩
          refine ⟨T, liftLeftIdx_injective m₁ m₂ ?_⟩
          rw [liftLeftIdx_embedVertexRootIdx, hT]
        · rintro ⟨T, hT⟩
          exact ⟨T, by rw [← hT, liftLeftIdx_embedVertexRootIdx]⟩
      dsimp only [mergeVertexRootCoord, merge₁]
      by_cases h1 :
          ∃ T : BoundedSubIdx (Fin ℓ) ℓ,
            embedVertexRootIdx (m₁ + m₂) hℓk T = liftLeftIdx m₁ m₂ S
      · have h2 := hex_iff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        apply embedVertexRootIdx_injective (m₁ + m₂) hℓk
        rw [Classical.choose_spec h1, ← liftLeftIdx_embedVertexRootIdx, Classical.choose_spec h2]
      · have h2 : ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₁ hℓk T = S :=
          fun h ↦ h1 (hex_iff.mpr h)
        simp only [h1, h2, ↓reduceDIte]
        rfl
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      let φ₂ : Fin k ≃ e.1 :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe e.1).trans (F₂.graph.edge_card e.1 e.2))).symm
      let φR : Fin k ≃ embR e.1 :=
        { toFun := fun i ↦ ⟨rightProdEmb ℓ m₁ m₂ (φ₂ i).1,
            Finset.mem_map_of_mem _ (φ₂ i).2⟩
          invFun := fun v ↦
            φ₂.symm ⟨Classical.choose (Finset.mem_map.mp v.2),
              (Classical.choose_spec (Finset.mem_map.mp v.2)).1⟩
          left_inv := fun i ↦ by
            have hspec := Classical.choose_spec (Finset.mem_map.mp
              (Finset.mem_map_of_mem (rightProdEmb ℓ m₁ m₂) (φ₂ i).2))
            have hch : Classical.choose (Finset.mem_map.mp
                (Finset.mem_map_of_mem (rightProdEmb ℓ m₁ m₂) (φ₂ i).2)) = (φ₂ i).1 :=
              (rightProdEmb ℓ m₁ m₂).injective hspec.2
            rw [Equiv.symm_apply_eq]
            exact Subtype.ext hch
          right_inv := fun v ↦ by
            apply Subtype.ext
            have h1 := congrArg Subtype.val (φ₂.apply_symm_apply
              ⟨Classical.choose (Finset.mem_map.mp v.2),
                (Classical.choose_spec (Finset.mem_map.mp v.2)).1⟩)
            dsimp only at h1 ⊢
            rw [h1]
            exact (Classical.choose_spec (Finset.mem_map.mp v.2)).2 }
      rw [W.edgeEval_eq_of_equiv e.1 (F₂.graph.edge_card e.1 e.2) φ₂,
        W.edgeEval_eq_of_equiv (embR e.1)
          ((rootedProd F₁ F₂).graph.edge_card (embR e.1)
            (Finset.mem_union_right _ (Finset.mem_map_of_mem _ e.2))) φR]
      congr 1
      ext A
      let S : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1) :=
        ⟨A.1.map (φ₂.toEmbedding.trans (Function.Embedding.subtype _)),
          by simp [A.2.1], by simp [A.2.2]⟩
      have hSR : (⟨A.1.map (φR.toEmbedding.trans (Function.Embedding.subtype _)),
          by simp [A.2.1], by simp [A.2.2]⟩ : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1)) =
          liftRightIdx m₁ m₂ S := by
        apply Subtype.ext
        ext v
        simp [S, liftRightIdx, φR]
      rw [restrictEdge_apply, restrictEdge_apply, hSR]
      change mergeVertexRootCoord (m₁ + m₂) hℓk x y (liftRightIdx m₁ m₂ S) = merge₂ (proj y).2 S
      have hex_iff :
          (∃ T : BoundedSubIdx (Fin ℓ) ℓ,
            embedVertexRootIdx (m₁ + m₂) hℓk T = liftRightIdx m₁ m₂ S) ↔
          (∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₂ hℓk T = S) := by
        constructor
        · rintro ⟨T, hT⟩
          refine ⟨T, liftRightIdx_injective m₁ m₂ ?_⟩
          rw [liftRightIdx_embedVertexRootIdx, hT]
        · rintro ⟨T, hT⟩
          exact ⟨T, by rw [← hT, liftRightIdx_embedVertexRootIdx]⟩
      dsimp only [mergeVertexRootCoord, merge₂]
      by_cases h1 :
          ∃ T : BoundedSubIdx (Fin ℓ) ℓ,
            embedVertexRootIdx (m₁ + m₂) hℓk T = liftRightIdx m₁ m₂ S
      · have h2 := hex_iff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        apply embedVertexRootIdx_injective (m₁ + m₂) hℓk
        rw [Classical.choose_spec h1, ← liftRightIdx_embedVertexRootIdx, Classical.choose_spec h2]
      · have h2 : ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedVertexRootIdx m₂ hℓk T = S :=
          fun h ↦ h1 (hex_iff.mpr h)
        simp only [h1, h2, ↓reduceDIte]
        rfl
  -- Evaluate LHS via `hmp_proj` and Fubini (`integral_prod`)
  have hf₁_meas : Measurable f₁ :=
    Finset.measurable_fun_prod Finset.univ fun e _ ↦
      (W.measurable_edgeEval e.1 _).comp (measurable_pi_iff.mpr fun S ↦ by
        dsimp only [merge₁]; split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply (⟨S, h⟩ : nonRoot₁))
  have hf₂_meas : Measurable f₂ :=
    Finset.measurable_fun_prod Finset.univ fun e _ ↦
      (W.measurable_edgeEval e.1 _).comp (measurable_pi_iff.mpr fun S ↦ by
        dsimp only [merge₂]; split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply (⟨S, h⟩ : nonRoot₂))
  have hf₁_int : Integrable f₁ μ₁ :=
    Integrable.of_bound hf₁_meas.aestronglyMeasurable 1 (Eventually.of_forall fun u₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ ↦
        (W.edgeEval_mem_Icc e.1 _ _).1)]
      exact prod_Icc_le_one_aux _ _ fun e _ ↦ W.edgeEval_mem_Icc e.1 _ _)
  have hf₂_int : Integrable f₂ μ₂ :=
    Integrable.of_bound hf₂_meas.aestronglyMeasurable 1 (Eventually.of_forall fun u₂ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ ↦
        (W.edgeEval_mem_Icc e.1 _ _).1)]
      exact prod_Icc_le_one_aux _ _ fun e _ ↦ W.edgeEval_mem_Icc e.1 _ _)
  have hlhs :
      (∫ y : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) → ℝ,
        ∏ e ∈ (rootedProd F₁ F₂).graph.edges.attach,
          W.edgeEval e.1 ((rootedProd F₁ F₂).graph.edge_card e.1 e.2)
            (mergeVertexRootCoord (m₁ + m₂) hℓk x y)
        ∂vertexCubeMeasure k ℓ (m₁ + m₂)) =
      (∫ u₁, f₁ u₁ ∂μ₁) * (∫ u₂, f₂ u₂ ∂μ₂) := by
    simp_rw [hprod_split]
    have hprod_int : Integrable (fun p : (nonRoot₁ → ℝ) × (nonRoot₂ → ℝ) ↦ f₁ p.1 * f₂ p.2)
        (μ₁.prod μ₂) :=
      hf₁_int.mul_prod hf₂_int
    have hmap_int :
        (∫ p : (nonRoot₁ → ℝ) × (nonRoot₂ → ℝ), f₁ p.1 * f₂ p.2 ∂(μ₁.prod μ₂)) =
        ∫ y : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) → ℝ,
          f₁ (proj y).1 * f₂ (proj y).2 ∂vertexCubeMeasure k ℓ (m₁ + m₂) := by
      rw [← hmp_proj.map_eq, integral_map hmp_proj.measurable.aemeasurable
        (hmp_proj.map_eq.symm ▸ hprod_int.aestronglyMeasurable)]
    change (∫ y : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) → ℝ,
      f₁ (proj y).1 * f₂ (proj y).2 ∂vertexCubeMeasure k ℓ (m₁ + m₂)) =
      (∫ u₁, f₁ u₁ ∂μ₁) * (∫ u₂, f₂ u₂ ∂μ₂)
    rw [← hmap_int, MeasureTheory.integral_prod _ hprod_int]
    simp_rw [integral_const_mul, integral_mul_const]
  -- Evaluate the two RHS factors by projecting `vertexCubeMeasure` onto `nonRoot₁` and `nonRoot₂`
  let proj₁ : (BoundedSubIdx (Fin (ℓ + m₁)) (k - 1) → ℝ) → (nonRoot₁ → ℝ) := fun y S ↦ y S.1
  let proj₂ : (BoundedSubIdx (Fin (ℓ + m₂)) (k - 1) → ℝ) → (nonRoot₂ → ℝ) := fun y S ↦ y S.1
  have hmp₁ : MeasurePreserving proj₁ (vertexCubeMeasure k ℓ m₁) μ₁ :=
    measurePreserving_pi_comp_emb unitIntervalMeasure Subtype.val_injective
  have hmp₂ : MeasurePreserving proj₂ (vertexCubeMeasure k ℓ m₂) μ₂ :=
    measurePreserving_pi_comp_emb unitIntervalMeasure Subtype.val_injective
  have hrhs₁ :
      (∫ y : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1) → ℝ,
        ∏ e ∈ F₁.graph.edges.attach,
          W.edgeEval e.1 (F₁.graph.edge_card e.1 e.2) (mergeVertexRootCoord m₁ hℓk x y)
        ∂vertexCubeMeasure k ℓ m₁) =
      ∫ u₁, f₁ u₁ ∂μ₁ := by
    have heq : ∀ y,
        (∏ e ∈ F₁.graph.edges.attach,
          W.edgeEval e.1 (F₁.graph.edge_card e.1 e.2) (mergeVertexRootCoord m₁ hℓk x y)) =
        f₁ (proj₁ y) := fun _ ↦ rfl
    simp_rw [heq]
    change (∫ y : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1) → ℝ,
      f₁ (proj₁ y) ∂vertexCubeMeasure k ℓ m₁) = ∫ u₁, f₁ u₁ ∂μ₁
    rw [← hmp₁.map_eq, integral_map hmp₁.measurable.aemeasurable
      (hmp₁.map_eq.symm ▸ hf₁_int.aestronglyMeasurable)]
  have hrhs₂ :
      (∫ y : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1) → ℝ,
        ∏ e ∈ F₂.graph.edges.attach,
          W.edgeEval e.1 (F₂.graph.edge_card e.1 e.2) (mergeVertexRootCoord m₂ hℓk x y)
        ∂vertexCubeMeasure k ℓ m₂) =
      ∫ u₂, f₂ u₂ ∂μ₂ := by
    have heq : ∀ y,
        (∏ e ∈ F₂.graph.edges.attach,
          W.edgeEval e.1 (F₂.graph.edge_card e.1 e.2) (mergeVertexRootCoord m₂ hℓk x y)) =
        f₂ (proj₂ y) := fun _ ↦ rfl
    simp_rw [heq]
    change (∫ y : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1) → ℝ,
      f₂ (proj₂ y) ∂vertexCubeMeasure k ℓ m₂) = ∫ u₂, f₂ u₂ ∂μ₂
    rw [← hmp₂.map_eq, integral_map hmp₂.measurable.aemeasurable
      (hmp₂.map_eq.symm ▸ hf₂_int.aestronglyMeasurable)]
  change (∫ y : BoundedSubIdx (Fin (ℓ + (m₁ + m₂))) (k - 1) → ℝ,
        ∏ e ∈ (rootedProd F₁ F₂).graph.edges.attach,
          W.edgeEval e.1 ((rootedProd F₁ F₂).graph.edge_card e.1 e.2)
            (mergeVertexRootCoord (m₁ + m₂) hℓk x y)
        ∂vertexCubeMeasure k ℓ (m₁ + m₂)) =
      (∫ y : BoundedSubIdx (Fin (ℓ + m₁)) (k - 1) → ℝ,
        ∏ e ∈ F₁.graph.edges.attach,
          W.edgeEval e.1 (F₁.graph.edge_card e.1 e.2) (mergeVertexRootCoord m₁ hℓk x y)
        ∂vertexCubeMeasure k ℓ m₁) *
      (∫ y : BoundedSubIdx (Fin (ℓ + m₂)) (k - 1) → ℝ,
        ∏ e ∈ F₂.graph.edges.attach,
          W.edgeEval e.1 (F₂.graph.edge_card e.1 e.2) (mergeVertexRootCoord m₂ hℓk x y)
        ∂vertexCubeMeasure k ℓ m₂)
  rw [hlhs, hrhs₁, hrhs₂]

/-- **Power identity for rooted homomorphism density (eq. (19))**:
for `ℓ < k` and `m : ℕ`, `t_x(F^m, W) = (t_x(F, W))^m`. -/
theorem rootedHomDensity_rootedPow {k ℓ : ℕ} (hℓk : ℓ < k)
    (F : LabelledHypergraph k ℓ) (m : ℕ) (W : Hypergraphon k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    rootedHomDensity (rootedPow F m) W x = (rootedHomDensity F W x) ^ m := by
  induction m with
  | zero =>
    simp only [rootedHomDensity, hℓk, ↓reduceDIte, pow_zero]
    have hemp : (rootedPow F 0).graph.edges.attach = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e _ ↦ by
        have he := e.2
        simp only [rootedPow, UniformHypergraph.edges_empty] at he
        exact Finset.notMem_empty _ he
    simp [hemp, vertexCubeMeasure]
  | succ m ih =>
    rw [rootedPow, rootedHomDensity_rootedProd hℓk, ih, pow_succ]

end RootedDensity

end Papers.arxiv_2302_08123
