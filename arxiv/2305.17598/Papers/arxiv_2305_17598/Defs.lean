module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Edge-Colored Hypergraphs and Overlapping / Robust ECC Objectives

Core mathematical definitions and computational encodings for *Overlapping and Robust Edge-Colored
Clustering in Hypergraphs* (`arXiv:2305.17598`, Section 2 and Section 5).

## Main definitions

- `EdgeColoredHypergraph`: an edge-indexed finite multi-hypergraph (`MultiHypergraph V E`) equipped
  with a finite color palette `colors : Finset C` and an edge-color labeling `color : E → C`.
- `EdgeColoredHypergraph.edgesOfColor`, `EdgeColoredHypergraph.colorCount`,
  `EdgeColoredHypergraph.incColors`, `EdgeColoredHypergraph.chromaticDegree`,
  `EdgeColoredHypergraph.maxRank`, `EdgeColoredHypergraph.nonDominantDegree`: per-color edge sets
  `E_c`, color incidences `η_v(c)`, chromatic degree `d_v^χ`, rank `r`, and non-dominant degree
  `d_v^{nd}`.
- `EdgeColoredHypergraph.IsSatisfied`, `EdgeColoredHypergraph.IsMistake`,
  `EdgeColoredHypergraph.mistakes`, `EdgeColoredHypergraph.mistakeCount`: edge satisfaction and
  mistake objective `|M_λ|`.
- `EdgeColoredHypergraph.IsLocalColoring`, `EdgeColoredHypergraph.IsGlobalColoring`,
  `EdgeColoredHypergraph.IsRobustColoring`, `EdgeColoredHypergraph.IsStandardECCColoring`:
  feasible node-color maps for Local ECC, Global ECC, Robust ECC, and standard ECC.
- `EdgeColoredHypergraph.optLocalMistakes`, `EdgeColoredHypergraph.optGlobalMistakes`,
  `EdgeColoredHypergraph.optRobustMistakes`: minimum mistake counts for the three objectives.
- `EncodedHypergraph`, `ECCInstance`, `encEncodedHypergraph`, `encECCInstance`, `LocalECC`,
  `GlobalECC`, `RobustECC`: binary-encoded computational instances and decision languages bridged
  directly to `EdgeColoredHypergraph`.

## Main results

- `EdgeColoredHypergraph.canSatisfyLocal_iff`, `EdgeColoredHypergraph.canSatisfyGlobal_iff`,
  `EdgeColoredHypergraph.canSatisfyRobust_iff`: chromatic-degree characterizations of zero-mistake
  satisfiability.
- `EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges`,
  `EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges`,
  `EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges`: equivalence between mistake
  minimization and edge deletion (Section 2).
- `EdgeColoredHypergraph.isGlobalColoring_zero_iff_standardECC`,
  `EdgeColoredHypergraph.isRobustColoring_zero_iff_standardECC`,
  `EdgeColoredHypergraph.optLocalMistakes_one_eq_optGlobalMistakes_zero`: equivalence with standard
  ECC at `b = 1` (Local) and `b = 0` (Global, Robust).
-/

public section

namespace Papers.arxiv_2305_17598

open Turing.MultiTapeTM

/-! ### Edge-colored hypergraphs -/

/-- An edge-colored finite multi-hypergraph `H = (V, E, ℓ)` with finite color palette `colors`,
built on `MultiHypergraph V E`. Allowing edge indices permits parallel hyperedges of the same or
different colors, as arise when contracting or removing easy vertices. -/
@[ext]
structure EdgeColoredHypergraph (V E C : Type*) where
  /-- The underlying edge-indexed finite multi-hypergraph. -/
  toMultiHypergraph : MultiHypergraph V E
  /-- The finite palette of available colors `[k]`. -/
  colors : Finset C
  /-- The edge-color labeling `ℓ : E → C`. -/
  color : E → C
  /-- Every active hyperedge has a color in the palette. -/
  color_mem : ∀ ⦃e⦄, e ∈ toMultiHypergraph.edges → color e ∈ colors

namespace EdgeColoredHypergraph

section Combinatorics

variable {V E C : Type*}

/-- The finite vertex set `V(H)`. -/
@[expose] def verts (H : EdgeColoredHypergraph V E C) : Finset V :=
  H.toMultiHypergraph.verts

/-- The finite hyperedge index set `E(H)`. -/
@[expose] def edges (H : EdgeColoredHypergraph V E C) : Finset E :=
  H.toMultiHypergraph.edges

/-- The incident vertex set of hyperedge `e`. -/
@[expose] def inc (H : EdgeColoredHypergraph V E C) (e : E) : Finset V :=
  H.toMultiHypergraph.inc e

/-- Every vertex incident to an active hyperedge belongs to `H.verts`. -/
theorem inc_subset_verts (H : EdgeColoredHypergraph V E C) {e : E} (he : e ∈ H.edges) :
    H.inc e ⊆ H.verts :=
  H.toMultiHypergraph.inc_subset_verts he

/-- Every inactive edge index has empty vertex set. -/
theorem inc_eq_empty_of_notMem (H : EdgeColoredHypergraph V E C) {e : E} (he : e ∉ H.edges) :
    H.inc e = ∅ :=
  H.toMultiHypergraph.inc_eq_empty_of_notMem he

/-- If `v ∈ H.inc e`, then `e ∈ H.edges`. -/
theorem mem_edges_of_mem_inc (H : EdgeColoredHypergraph V E C) {e : E} {v : V}
    (hv : v ∈ H.inc e) : e ∈ H.edges :=
  H.toMultiHypergraph.mem_edges_of_mem_inc hv

/-- If `v ∈ H.inc e`, then `v ∈ H.verts`. -/
theorem mem_verts_of_mem_inc (H : EdgeColoredHypergraph V E C) {e : E} {v : V}
    (hv : v ∈ H.inc e) : v ∈ H.verts :=
  H.toMultiHypergraph.mem_verts_of_mem_inc hv

/-- The incident hyperedges `E(v)` of a vertex `v`. -/
noncomputable def incEdges (H : EdgeColoredHypergraph V E C) (v : V) : Finset E :=
  H.toMultiHypergraph.incEdges v

/-- Membership in `H.incEdges v`. -/
theorem mem_incEdges_iff (H : EdgeColoredHypergraph V E C) {v : V} {e : E} :
    e ∈ H.incEdges v ↔ e ∈ H.edges ∧ v ∈ H.inc e :=
  MultiHypergraph.mem_incEdges_iff

/-- The degree `d_v = |E(v)|` of a vertex `v`. -/
noncomputable def degree (H : EdgeColoredHypergraph V E C) (v : V) : ℕ :=
  H.toMultiHypergraph.degree v

/-- `H.degree v` equals the cardinality of `H.incEdges v`. -/
theorem degree_eq_card_incEdges (H : EdgeColoredHypergraph V E C) (v : V) :
    H.degree v = (H.incEdges v).card := by
  rfl

/-- The set `E_c` of hyperedges of color `c`. -/
noncomputable def edgesOfColor (H : EdgeColoredHypergraph V E C) (c : C) : Finset E :=
  @Finset.filter E (fun e ↦ H.color e = c) (Classical.decPred _) H.edges

/-- Membership in `H.edgesOfColor c`. -/
theorem mem_edgesOfColor_iff (H : EdgeColoredHypergraph V E C) {c : C} {e : E} :
    e ∈ H.edgesOfColor c ↔ e ∈ H.edges ∧ H.color e = c :=
  @Finset.mem_filter E (fun e ↦ H.color e = c) (Classical.decPred _) H.edges e

/-- The number `η_v(c) = |E(v) ∩ E_c|` of hyperedges of color `c` incident to `v`. -/
noncomputable def colorCount (H : EdgeColoredHypergraph V E C) (v : V) (c : C) : ℕ :=
  (@Finset.filter E (fun e ↦ H.color e = c) (Classical.decPred _) (H.incEdges v)).card

/-- `colorCount` equals the cardinality of `E(v) ∩ E_c`. -/
theorem colorCount_eq_card_inter [DecidableEq E] (H : EdgeColoredHypergraph V E C)
    (v : V) (c : C) :
    H.colorCount v c = (H.incEdges v ∩ H.edgesOfColor c).card := by
  classical
  unfold colorCount
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_inter, mem_incEdges_iff, mem_edgesOfColor_iff]
  tauto

/-- The sum of `η_v(c)` over all palette colors equals `d_v`. -/
theorem sum_colorCount_eq_degree (H : EdgeColoredHypergraph V E C) (v : V) :
    ∑ c ∈ H.colors, H.colorCount v c = H.degree v := by
  classical
  have hpart :
      ∑ c ∈ H.colors, (H.incEdges v |>.filter fun e ↦ H.color e = c).card =
        (H.incEdges v).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_incEdges_iff]
      exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨H.color e, H.color_mem he.1, he, rfl⟩⟩
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
  rw [degree_eq_card_incEdges, ← hpart]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold colorCount
  congr 1

/-- The set of colors incident to `v`. -/
noncomputable def incColors (H : EdgeColoredHypergraph V E C) (v : V) : Finset C :=
  @Finset.image E C (Classical.decEq C) H.color (H.incEdges v)

/-- Membership in `H.incColors v`. -/
theorem mem_incColors_iff (H : EdgeColoredHypergraph V E C) {v : V} {c : C} :
    c ∈ H.incColors v ↔ ∃ e ∈ H.edges, v ∈ H.inc e ∧ H.color e = c := by
  classical
  unfold incColors
  simp only [Finset.mem_image, mem_incEdges_iff, and_assoc]

/-- Every color incident to `v` belongs to `H.colors`. -/
theorem incColors_subset_colors (H : EdgeColoredHypergraph V E C) (v : V) :
    H.incColors v ⊆ H.colors := by
  intro c hc
  obtain ⟨e, he, -, rfl⟩ := (H.mem_incColors_iff).1 hc
  exact H.color_mem he

/-- The chromatic degree `d_v^χ`, i.e., the number of colors incident to `v`. -/
noncomputable def chromaticDegree (H : EdgeColoredHypergraph V E C) (v : V) : ℕ :=
  (H.incColors v).card

/-- `chromaticDegree v` equals `(H.incColors v).card`. -/
theorem chromaticDegree_eq_card_incColors (H : EdgeColoredHypergraph V E C) (v : V) :
    H.chromaticDegree v = (H.incColors v).card := by
  rfl

/-- The rank `r` of `H`: the maximum cardinality of a hyperedge in `E(H)` (`0` if `E(H) = ∅`). -/
def maxRank (H : EdgeColoredHypergraph V E C) : ℕ :=
  H.edges.sup fun e ↦ (H.inc e).card

/-- Every active hyperedge has cardinality at most `H.maxRank`. -/
theorem card_inc_le_maxRank (H : EdgeColoredHypergraph V E C) {e : E} (he : e ∈ H.edges) :
    (H.inc e).card ≤ H.maxRank :=
  Finset.le_sup (f := fun e ↦ (H.inc e).card) he

/-- `H.maxRank ≤ k` iff every active hyperedge has cardinality at most `k`. -/
theorem maxRank_le_iff (H : EdgeColoredHypergraph V E C) {k : ℕ} :
    H.maxRank ≤ k ↔ ∀ e ∈ H.edges, (H.inc e).card ≤ k := by
  unfold maxRank
  exact Finset.sup_le_iff

/-- The maximum color frequency `max_{c ∈ [k]} η_v(c)` at vertex `v`. -/
noncomputable def maxColorCount (H : EdgeColoredHypergraph V E C) (v : V) : ℕ :=
  H.colors.sup fun c ↦ H.colorCount v c

/-- For every color `c ∈ H.colors`, `η_v(c) ≤ H.maxColorCount v`. -/
theorem colorCount_le_maxColorCount (H : EdgeColoredHypergraph V E C) (v : V) {c : C}
    (hc : c ∈ H.colors) : H.colorCount v c ≤ H.maxColorCount v :=
  Finset.le_sup (f := fun c ↦ H.colorCount v c) hc

/-- The maximum color frequency at `v` does not exceed the degree `d_v`. -/
theorem maxColorCount_le_degree (H : EdgeColoredHypergraph V E C) (v : V) :
    H.maxColorCount v ≤ H.degree v := by
  classical
  unfold maxColorCount
  refine Finset.sup_le fun c _ ↦ ?_
  rw [degree_eq_card_incEdges]
  unfold colorCount
  exact @Finset.card_filter_le E (H.incEdges v) (fun e ↦ H.color e = c) (Classical.decPred _)

/-- `H.maxColorCount v ≤ k` iff every palette color has frequency at most `k` at `v`. -/
theorem maxColorCount_le_iff (H : EdgeColoredHypergraph V E C) (v : V) {k : ℕ} :
    H.maxColorCount v ≤ k ↔ ∀ c ∈ H.colors, H.colorCount v c ≤ k := by
  unfold maxColorCount
  exact Finset.sup_le_iff

/-- The sum of `η_v(c)` over a set `S` of colors equals the number of edges incident to `v` whose
color lies in `S`. -/
theorem sum_colorCount_eq_card_filter (H : EdgeColoredHypergraph V E C) (v : V) (S : Finset C) :
    ∑ c ∈ S, H.colorCount v c =
      (@Finset.filter E (fun e ↦ H.color e ∈ S) (Classical.decPred _) (H.incEdges v)).card := by
  classical
  have hdisj : (S : Set C).PairwiseDisjoint
      (fun c ↦ @Finset.filter E (fun e ↦ H.color e = c) (Classical.decPred _) (H.incEdges v)) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact hne (((@Finset.mem_filter E _ (Classical.decPred _) _ _).1 he₁).2.symm.trans
      ((@Finset.mem_filter E _ (Classical.decPred _) _ _).1 he₂).2)
  have hbi : ∑ c ∈ S, H.colorCount v c =
      (S.biUnion fun c ↦
        @Finset.filter E (fun e ↦ H.color e = c) (Classical.decPred _) (H.incEdges v)).card := by
    rw [Finset.card_biUnion hdisj]
    rfl
  rw [hbi]
  congr 1
  ext e
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hcS, he⟩
    have he' := (@Finset.mem_filter E _ (Classical.decPred _) _ _).1 he
    exact (@Finset.mem_filter E _ (Classical.decPred _) _ _).2 ⟨he'.1, he'.2.symm ▸ hcS⟩
  · intro he
    have he' := (@Finset.mem_filter E _ (Classical.decPred _) _ _).1 he
    exact ⟨H.color e, he'.2, (@Finset.mem_filter E _ (Classical.decPred _) _ _).2 ⟨he'.1, rfl⟩⟩

/-- The non-dominant degree `d_v^{nd} = d_v - max_c η_v(c)` (Section 6.2). -/
noncomputable def nonDominantDegree (H : EdgeColoredHypergraph V E C) (v : V) : ℕ :=
  H.degree v - H.maxColorCount v

/-- Characterization of `H.nonDominantDegree v`. -/
theorem nonDominantDegree_eq (H : EdgeColoredHypergraph V E C) (v : V) :
    H.nonDominantDegree v = H.degree v - H.maxColorCount v := by
  rfl

/-! ### Mistakes and satisfaction -/

/-- A node-color map `λ : V → Finset C` *satisfies* hyperedge `e` if every vertex in `e` receives
the color `ℓ(e)`. -/
def IsSatisfied (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) (e : E) : Prop :=
  ∀ v ∈ H.inc e, H.color e ∈ lam v

/-- Characterization of `H.IsSatisfied lam e`. -/
theorem isSatisfied_iff (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) (e : E) :
    H.IsSatisfied lam e ↔ ∀ v ∈ H.inc e, H.color e ∈ lam v :=
  Iff.rfl

/-- A node-color map `λ` makes a *mistake* at hyperedge `e` if some vertex `v ∈ e` does not
receive `ℓ(e)`. -/
def IsMistake (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) (e : E) : Prop :=
  ∃ v ∈ H.inc e, H.color e ∉ lam v

/-- Characterization of `H.IsMistake lam e`. -/
theorem isMistake_iff (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) (e : E) :
    H.IsMistake lam e ↔ ∃ v ∈ H.inc e, H.color e ∉ lam v :=
  Iff.rfl

/-- Making a mistake at `e` is the negation of satisfying `e`. -/
theorem isMistake_iff_not_isSatisfied (H : EdgeColoredHypergraph V E C) (lam : V → Finset C)
    (e : E) : H.IsMistake lam e ↔ ¬ H.IsSatisfied lam e := by
  unfold IsMistake IsSatisfied
  push Not
  rfl

/-- Adding colors to nodes preserves edge satisfaction. -/
theorem IsSatisfied.mono {H : EdgeColoredHypergraph V E C} {lam₁ lam₂ : V → Finset C} {e : E}
    (hsub : ∀ v ∈ H.verts, lam₁ v ⊆ lam₂ v) (he : e ∈ H.edges) (hsat : H.IsSatisfied lam₁ e) :
    H.IsSatisfied lam₂ e :=
  fun v hv ↦ hsub v (H.inc_subset_verts he hv) (hsat v hv)

/-- The set `M_λ ⊆ E(H)` of hyperedges at which `λ` makes a mistake. -/
noncomputable def mistakes (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) : Finset E :=
  @Finset.filter E (fun e ↦ H.IsMistake lam e) (Classical.decPred _) H.edges

/-- Membership in `H.mistakes lam`. -/
theorem mem_mistakes_iff (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) {e : E} :
    e ∈ H.mistakes lam ↔ e ∈ H.edges ∧ H.IsMistake lam e :=
  @Finset.mem_filter E (fun e ↦ H.IsMistake lam e) (Classical.decPred _) H.edges e

/-- The mistake count `|M_λ|` minimized by all ECC objectives (Eq. (1)). -/
noncomputable def mistakeCount (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) : ℕ :=
  (H.mistakes lam).card

/-- `mistakeCount` equals the sum of mistake indicators over `H.edges`. -/
theorem mistakeCount_eq_sum (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) :
    H.mistakeCount lam =
      ∑ e ∈ H.edges, @ite ℕ (H.IsMistake lam e) (Classical.dec _) 1 0 := by
  classical
  unfold mistakeCount mistakes
  rw [Finset.card_filter]

/-- Adding colors to nodes cannot increase `mistakeCount`. -/
theorem mistakeCount_anti {H : EdgeColoredHypergraph V E C} {lam₁ lam₂ : V → Finset C}
    (hsub : ∀ v ∈ H.verts, lam₁ v ⊆ lam₂ v) :
    H.mistakeCount lam₂ ≤ H.mistakeCount lam₁ := by
  classical
  unfold mistakeCount
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_mistakes_iff] at he ⊢
  refine ⟨he.1, ?_⟩
  rw [isMistake_iff_not_isSatisfied] at he ⊢
  exact fun hsat ↦ he.2 (hsat.mono hsub he.1)

/-- `mistakeCount lam = 0` iff every active hyperedge is satisfied. -/
theorem mistakeCount_eq_zero_iff (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) :
    H.mistakeCount lam = 0 ↔ ∀ e ∈ H.edges, H.IsSatisfied lam e := by
  unfold mistakeCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e he
    have hnot := h e
    rw [mem_mistakes_iff, isMistake_iff_not_isSatisfied] at hnot
    push Not at hnot
    exact hnot he
  · intro h e he
    rw [mem_mistakes_iff, isMistake_iff_not_isSatisfied] at he
    exact he.2 (h e he.1)

/-- Every hyperedge is satisfied iff every vertex receives all its incident colors. -/
theorem forall_isSatisfied_iff_incColors_subset (H : EdgeColoredHypergraph V E C)
    (lam : V → Finset C) :
    (∀ e ∈ H.edges, H.IsSatisfied lam e) ↔ ∀ v ∈ H.verts, H.incColors v ⊆ lam v := by
  constructor
  · intro hsat v _ c hc
    obtain ⟨e, he, hv, rfl⟩ := (H.mem_incColors_iff).1 hc
    exact hsat e he v hv
  · intro hsub e he v hv
    exact hsub v (H.inc_subset_verts he hv) ((H.mem_incColors_iff).2 ⟨e, he, hv, rfl⟩)

/-- The set of hyperedges satisfied by `λ`. -/
noncomputable def satisfiedEdges (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) :
    Finset E :=
  @Finset.filter E (fun e ↦ H.IsSatisfied lam e) (Classical.decPred _) H.edges

/-- A vertex `v` is *unused* by `λ` if it participates in zero satisfied hyperedges
(Section 6.2). -/
def IsUnused (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) (v : V) : Prop :=
  ∀ e ∈ H.incEdges v, ¬ H.IsSatisfied lam e

/-- Mistake count plus satisfied edge count equals `|E(H)|`. -/
theorem mistakeCount_add_card_satisfiedEdges (H : EdgeColoredHypergraph V E C)
    (lam : V → Finset C) :
    H.mistakeCount lam + (H.satisfiedEdges lam).card = H.edges.card := by
  classical
  have hdisj : Disjoint (H.mistakes lam) (H.satisfiedEdges lam) := by
    rw [Finset.disjoint_left]
    intro e hm hs
    have h1 := (H.mem_mistakes_iff lam).1 hm
    have h2 : H.IsSatisfied lam e := by
      unfold satisfiedEdges at hs
      exact (Finset.mem_filter.1 hs).2
    exact (H.isMistake_iff_not_isSatisfied lam e).1 h1.2 h2
  have hunion : H.mistakes lam ∪ H.satisfiedEdges lam = H.edges := by
    ext e
    simp only [Finset.mem_union, mem_mistakes_iff, satisfiedEdges, Finset.mem_filter,
      isMistake_iff_not_isSatisfied]
    tauto
  rw [mistakeCount, ← Finset.card_union_of_disjoint hdisj, hunion]

/-! ### Feasible colorings and optimal objective values -/

/-- `λ` assigns only palette colors to vertices of `H`. -/
def IsColorAssignment (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) : Prop :=
  ∀ v ∈ H.verts, lam v ⊆ H.colors

/-- Characterization of `H.IsColorAssignment lam`. -/
theorem isColorAssignment_iff (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) :
    H.IsColorAssignment lam ↔ ∀ v ∈ H.verts, lam v ⊆ H.colors :=
  Iff.rfl

/-- Feasibility for **Local ECC** with local budget `b`: every vertex receives at most `b` colors
from `H.colors`. -/
def IsLocalColoring (H : EdgeColoredHypergraph V E C) (b : ℕ) (lam : V → Finset C) : Prop :=
  H.IsColorAssignment lam ∧ ∀ v ∈ H.verts, (lam v).card ≤ b

/-- Characterization of `H.IsLocalColoring b lam`. -/
theorem isLocalColoring_iff (H : EdgeColoredHypergraph V E C) (b : ℕ) (lam : V → Finset C) :
    H.IsLocalColoring b lam ↔ H.IsColorAssignment lam ∧ ∀ v ∈ H.verts, (lam v).card ≤ b :=
  Iff.rfl

/-- Feasibility for **Global ECC** with global budget `b`: every vertex receives at least one color,
and the total number of extra color assignments `∑_{v ∈ V} (|λ(v)| - 1)` is at most `b`. -/
def IsGlobalColoring (H : EdgeColoredHypergraph V E C) (b : ℕ) (lam : V → Finset C) : Prop :=
  H.IsColorAssignment lam ∧ (∀ v ∈ H.verts, 1 ≤ (lam v).card) ∧
    ∑ v ∈ H.verts, ((lam v).card - 1) ≤ b

/-- Characterization of `H.IsGlobalColoring b lam`. -/
theorem isGlobalColoring_iff (H : EdgeColoredHypergraph V E C) (b : ℕ) (lam : V → Finset C) :
    H.IsGlobalColoring b lam ↔
      H.IsColorAssignment lam ∧ (∀ v ∈ H.verts, 1 ≤ (lam v).card) ∧
        ∑ v ∈ H.verts, ((lam v).card - 1) ≤ b :=
  Iff.rfl

/-- Feasibility for **Robust ECC** with deletion budget `b`: at most `b` vertices are deleted
(assigned all colors `H.colors`), while every remaining vertex receives exactly one color. -/
def IsRobustColoring (H : EdgeColoredHypergraph V E C) (b : ℕ) (lam : V → Finset C) : Prop :=
  H.IsColorAssignment lam ∧
    ∃ D ⊆ H.verts, D.card ≤ b ∧
      (∀ v ∈ D, lam v = H.colors) ∧
      (∀ v ∈ H.verts, v ∉ D → (lam v).card = 1)

/-- Characterization of `H.IsRobustColoring b lam`. -/
theorem isRobustColoring_iff (H : EdgeColoredHypergraph V E C) (b : ℕ) (lam : V → Finset C) :
    H.IsRobustColoring b lam ↔
      H.IsColorAssignment lam ∧
        ∃ D ⊆ H.verts, D.card ≤ b ∧
          (∀ v ∈ D, lam v = H.colors) ∧
          (∀ v ∈ H.verts, v ∉ D → (lam v).card = 1) :=
  Iff.rfl

/-- Feasibility for **standard ECC**: every vertex receives exactly one color. -/
def IsStandardECCColoring (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) : Prop :=
  H.IsColorAssignment lam ∧ ∀ v ∈ H.verts, (lam v).card = 1

/-- Characterization of `H.IsStandardECCColoring lam`. -/
theorem isStandardECCColoring_iff (H : EdgeColoredHypergraph V E C) (lam : V → Finset C) :
    H.IsStandardECCColoring lam ↔ H.IsColorAssignment lam ∧ ∀ v ∈ H.verts, (lam v).card = 1 :=
  Iff.rfl

/-- For `k ≥ 2`, `IsRobustColoring` is equivalent to every vertex receiving either all colors or
exactly one color, with at most `b` vertices receiving all colors. -/
theorem isRobustColoring_iff_card_eq_colors (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (lam : V → Finset C) (hk : 2 ≤ H.colors.card) :
    H.IsRobustColoring b lam ↔
      H.IsColorAssignment lam ∧
        (∀ v ∈ H.verts, lam v = H.colors ∨ (lam v).card = 1) ∧
        (@Finset.filter V (fun v ↦ lam v = H.colors) (Classical.decPred _) H.verts).card ≤ b := by
  classical
  constructor
  · rintro ⟨hca, D, hDV, hDb, hDall, hDrem⟩
    refine ⟨hca, fun v hv ↦ ?_, ?_⟩
    · by_cases hvD : v ∈ D
      · exact Or.inl (hDall v hvD)
      · exact Or.inr (hDrem v hv hvD)
    · refine (Finset.card_le_card fun v hv ↦ ?_).trans hDb
      have hv' : v ∈ H.verts ∧ lam v = H.colors := by
        simpa only [Finset.mem_filter] using hv
      by_contra hvD
      have h1 := hDrem v hv'.1 hvD
      rw [hv'.2] at h1
      omega
  · rintro ⟨hca, hcases, hcard⟩
    refine ⟨hca, @Finset.filter V (fun v ↦ lam v = H.colors) (Classical.decPred _) H.verts,
      fun v hv ↦ ((@Finset.mem_filter V _ (Classical.decPred _) _ _).1 hv).1, hcard, ?_, ?_⟩
    · intro v hv
      exact (@Finset.mem_filter V _ (Classical.decPred _) _ _).1 hv |>.2
    · intro v hvV hvnot
      have hne : lam v ≠ H.colors := fun heq ↦
        hvnot ((@Finset.mem_filter V _ (Classical.decPred _) _ _).2 ⟨hvV, heq⟩)
      exact (hcases v hvV).resolve_left hne

/-- Global ECC with `b = 0` coincides with standard ECC. -/
theorem isGlobalColoring_zero_iff_standardECC (H : EdgeColoredHypergraph V E C)
    (lam : V → Finset C) :
    H.IsGlobalColoring 0 lam ↔ H.IsStandardECCColoring lam := by
  constructor
  · rintro ⟨hca, hge, hsum⟩
    refine ⟨hca, fun v hv ↦ ?_⟩
    have hzero : (lam v).card - 1 = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv).trans hsum)
    have h1 := hge v hv
    omega
  · rintro ⟨hca, heq⟩
    refine ⟨hca, fun v hv ↦ (heq v hv).ge, ?_⟩
    have h0 : ∑ v ∈ H.verts, ((lam v).card - 1) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [heq v hv]; rfl
    exact h0.le

/-- Robust ECC with `b = 0` coincides with standard ECC. -/
theorem isRobustColoring_zero_iff_standardECC (H : EdgeColoredHypergraph V E C)
    (lam : V → Finset C) :
    H.IsRobustColoring 0 lam ↔ H.IsStandardECCColoring lam := by
  constructor
  · rintro ⟨hca, D, -, hD0, -, hDrem⟩
    have hDe : D = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hD0)
    exact ⟨hca, fun v hv ↦ hDrem v hv (hDe ▸ Finset.notMem_empty v)⟩
  · rintro ⟨hca, heq⟩
    exact ⟨hca, ∅, Finset.empty_subset _, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun v hv _ ↦ heq v hv⟩

/-- Every Local ECC coloring with budget `b` (and at least one color per node) is feasible for
Global ECC with budget `(b - 1) * |V|` (Section 6.2). -/
theorem isGlobalColoring_of_isLocalColoring (H : EdgeColoredHypergraph V E C) {b : ℕ}
    {lam : V → Finset C} (hloc : H.IsLocalColoring b lam) (hge : ∀ v ∈ H.verts, 1 ≤ (lam v).card) :
    H.IsGlobalColoring ((b - 1) * H.verts.card) lam := by
  refine ⟨hloc.1, hge, ?_⟩
  calc ∑ v ∈ H.verts, ((lam v).card - 1)
      ≤ ∑ _v ∈ H.verts, (b - 1) := Finset.sum_le_sum fun v hv ↦ Nat.sub_le_sub_right (hloc.2 v hv) 1
    _ = (b - 1) * H.verts.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Local ECC always admits at least one feasible coloring (the empty assignment). -/
theorem exists_isLocalColoring (H : EdgeColoredHypergraph V E C) (b : ℕ) :
    ∃ lam, H.IsLocalColoring b lam :=
  ⟨fun _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _, fun _ _ ↦ Nat.zero_le _⟩

/-- Whenever `H.colors` is nonempty, Global ECC admits a feasible coloring. -/
theorem exists_isGlobalColoring (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) : ∃ lam, H.IsGlobalColoring b lam := by
  obtain ⟨c₀, hc₀⟩ := hc
  refine ⟨fun _ ↦ {c₀}, fun _ _ ↦ Finset.singleton_subset_iff.2 hc₀, fun _ _ ↦ by simp, ?_⟩
  simp

/-- Whenever `H.colors` is nonempty, Robust ECC admits a feasible coloring. -/
theorem exists_isRobustColoring (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) : ∃ lam, H.IsRobustColoring b lam := by
  obtain ⟨c₀, hc₀⟩ := hc
  refine ⟨fun _ ↦ {c₀}, fun _ _ ↦ Finset.singleton_subset_iff.2 hc₀, ∅, Finset.empty_subset _,
    Nat.zero_le _, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ _ ↦ by simp⟩

/-- Optimal mistake count for Local ECC with budget `b`. -/
noncomputable def optLocalMistakes (H : EdgeColoredHypergraph V E C) (b : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨H.edges.card, fun _ ↦ ∅,
    ⟨fun _ _ ↦ Finset.empty_subset _, fun _ _ ↦ Nat.zero_le _⟩, Finset.card_filter_le _ _⟩ :
    ∃ n, ∃ lam, H.IsLocalColoring b lam ∧ H.mistakeCount lam ≤ n)

/-- Optimal mistake count for Global ECC with budget `b` (defined as `0` when `H.colors = ∅`). -/
noncomputable def optGlobalMistakes (H : EdgeColoredHypergraph V E C) (b : ℕ) : ℕ := by
  classical
  exact if h : ∃ lam, H.IsGlobalColoring b lam then
    Nat.find (⟨H.mistakeCount h.choose, h.choose, h.choose_spec, le_rfl⟩ :
      ∃ n, ∃ lam, H.IsGlobalColoring b lam ∧ H.mistakeCount lam ≤ n)
  else 0

/-- Optimal mistake count for Robust ECC with budget `b` (defined as `0` when `H.colors = ∅`). -/
noncomputable def optRobustMistakes (H : EdgeColoredHypergraph V E C) (b : ℕ) : ℕ := by
  classical
  exact if h : ∃ lam, H.IsRobustColoring b lam then
    Nat.find (⟨H.mistakeCount h.choose, h.choose, h.choose_spec, le_rfl⟩ :
      ∃ n, ∃ lam, H.IsRobustColoring b lam ∧ H.mistakeCount lam ≤ n)
  else 0

/-- Every feasible Local ECC coloring makes at least `optLocalMistakes H b` mistakes. -/
theorem optLocalMistakes_le {H : EdgeColoredHypergraph V E C} {b : ℕ} {lam : V → Finset C}
    (hlam : H.IsLocalColoring b lam) : H.optLocalMistakes b ≤ H.mistakeCount lam := by
  classical
  unfold optLocalMistakes
  exact Nat.find_min' _ ⟨lam, hlam, le_rfl⟩

/-- Some feasible Local ECC coloring attains `optLocalMistakes H b`. -/
theorem exists_isLocalColoring_opt (H : EdgeColoredHypergraph V E C) (b : ℕ) :
    ∃ lam, H.IsLocalColoring b lam ∧ H.mistakeCount lam = H.optLocalMistakes b := by
  classical
  unfold optLocalMistakes
  generalize_proofs h
  obtain ⟨lam, hlam, hle⟩ := Nat.find_spec h
  exact ⟨lam, hlam, le_antisymm hle (Nat.find_min' h ⟨lam, hlam, le_rfl⟩)⟩

/-- Every feasible Global ECC coloring makes at least `optGlobalMistakes H b` mistakes. -/
theorem optGlobalMistakes_le {H : EdgeColoredHypergraph V E C} {b : ℕ} {lam : V → Finset C}
    (hlam : H.IsGlobalColoring b lam) : H.optGlobalMistakes b ≤ H.mistakeCount lam := by
  classical
  have hex : ∃ lam, H.IsGlobalColoring b lam := ⟨lam, hlam⟩
  unfold optGlobalMistakes
  rw [dite_eq_left hex]
  exact Nat.find_min' _ ⟨lam, hlam, le_rfl⟩

/-- Whenever `H.colors` is nonempty, some feasible Global ECC coloring attains
`optGlobalMistakes H b`. -/
theorem exists_isGlobalColoring_opt (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) :
    ∃ lam, H.IsGlobalColoring b lam ∧ H.mistakeCount lam = H.optGlobalMistakes b := by
  classical
  have hex := H.exists_isGlobalColoring b hc
  unfold optGlobalMistakes
  rw [dite_eq_left hex]
  generalize_proofs h
  obtain ⟨lam, hlam, hle⟩ := Nat.find_spec h
  exact ⟨lam, hlam, le_antisymm hle (Nat.find_min' h ⟨lam, hlam, le_rfl⟩)⟩

/-- Every feasible Robust ECC coloring makes at least `optRobustMistakes H b` mistakes. -/
theorem optRobustMistakes_le {H : EdgeColoredHypergraph V E C} {b : ℕ} {lam : V → Finset C}
    (hlam : H.IsRobustColoring b lam) : H.optRobustMistakes b ≤ H.mistakeCount lam := by
  classical
  have hex : ∃ lam, H.IsRobustColoring b lam := ⟨lam, hlam⟩
  unfold optRobustMistakes
  rw [dite_eq_left hex]
  exact Nat.find_min' _ ⟨lam, hlam, le_rfl⟩

/-- Whenever `H.colors` is nonempty, some feasible Robust ECC coloring attains
`optRobustMistakes H b`. -/
theorem exists_isRobustColoring_opt (H : EdgeColoredHypergraph V E C) (b : ℕ)
    (hc : H.colors.Nonempty) :
    ∃ lam, H.IsRobustColoring b lam ∧ H.mistakeCount lam = H.optRobustMistakes b := by
  classical
  have hex := H.exists_isRobustColoring b hc
  unfold optRobustMistakes
  rw [dite_eq_left hex]
  generalize_proofs h
  obtain ⟨lam, hlam, hle⟩ := Nat.find_spec h
  exact ⟨lam, hlam, le_antisymm hle (Nat.find_min' h ⟨lam, hlam, le_rfl⟩)⟩

/-- For nonempty color palette, Local ECC with `b = 1` has the same optimal mistake count as
Global ECC with `b = 0` (standard ECC). -/
theorem optLocalMistakes_one_eq_optGlobalMistakes_zero (H : EdgeColoredHypergraph V E C)
    (hc : H.colors.Nonempty) :
    H.optLocalMistakes 1 = H.optGlobalMistakes 0 := by
  classical
  obtain ⟨c₀, hc₀⟩ := hc
  apply le_antisymm
  · obtain ⟨lam, hlam, heq⟩ := H.exists_isGlobalColoring_opt 0 ⟨c₀, hc₀⟩
    rw [isGlobalColoring_zero_iff_standardECC] at hlam
    exact heq ▸ H.optLocalMistakes_le ⟨hlam.1, fun v hv ↦ (hlam.2 v hv).le⟩
  · obtain ⟨lam, hlam, heq⟩ := H.exists_isLocalColoring_opt 1
    let lam' : V → Finset C := fun v ↦ if (lam v).Nonempty then lam v else {c₀}
    have hsub : ∀ v ∈ H.verts, lam v ⊆ lam' v := fun v _ ↦ by
      dsimp only [lam']
      split_ifs with hne
      · exact Finset.Subset.rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        exact Finset.empty_subset _
    have hstd : H.IsStandardECCColoring lam' := by
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · dsimp only [lam']
        split_ifs
        · exact hlam.1 v hv
        · exact Finset.singleton_subset_iff.2 hc₀
      · dsimp only [lam']
        split_ifs with hne
        · have h1 := Finset.one_le_card.2 hne
          have h2 := hlam.2 v hv
          omega
        · simp
    have hglob : H.IsGlobalColoring 0 lam' :=
      (H.isGlobalColoring_zero_iff_standardECC lam').2 hstd
    exact (H.optGlobalMistakes_le hglob).trans ((H.mistakeCount_anti hsub).trans heq.le)

/-- For nonempty color palette, Global ECC with `b = 0` and Robust ECC with `b = 0` have the same
optimal mistake count. -/
theorem optGlobalMistakes_zero_eq_optRobustMistakes_zero (H : EdgeColoredHypergraph V E C)
    (hc : H.colors.Nonempty) :
    H.optGlobalMistakes 0 = H.optRobustMistakes 0 := by
  apply le_antisymm
  · obtain ⟨lam, hlam, heq⟩ := H.exists_isRobustColoring_opt 0 hc
    rw [isRobustColoring_zero_iff_standardECC, ← isGlobalColoring_zero_iff_standardECC] at hlam
    exact heq ▸ H.optGlobalMistakes_le hlam
  · obtain ⟨lam, hlam, heq⟩ := H.exists_isGlobalColoring_opt 0 hc
    rw [isGlobalColoring_zero_iff_standardECC, ← isRobustColoring_zero_iff_standardECC] at hlam
    exact heq ▸ H.optRobustMistakes_le hlam

/-! ### Edge deletion and zero-mistake satisfiability -/

/-- Deleting a finite set `X` of hyperedges from `H`. -/
noncomputable def deleteEdges (H : EdgeColoredHypergraph V E C) (X : Finset E) :
    EdgeColoredHypergraph V E C := by
  classical
  exact
    { toMultiHypergraph :=
        { verts := H.verts
          edges := H.edges.filter (· ∉ X)
          inc := fun e ↦ if e ∈ H.edges.filter (· ∉ X) then H.inc e else ∅
          inc_subset_verts := fun e he ↦ by
            simp only [he, ↓reduceIte]
            exact H.inc_subset_verts (Finset.mem_filter.1 he).1
          inc_eq_empty_of_notMem := fun e he ↦ by simp only [he, ↓reduceIte] }
      colors := H.colors
      color := H.color
      color_mem := fun e he ↦ H.color_mem (Finset.mem_filter.1 he).1 }

/-- `H.deleteEdges X` has the same vertices as `H`. -/
@[simp]
theorem deleteEdges_verts (H : EdgeColoredHypergraph V E C) (X : Finset E) :
    (H.deleteEdges X).verts = H.verts := by
  rfl

/-- Membership in `(H.deleteEdges X).edges`. -/
theorem mem_deleteEdges_edges_iff (H : EdgeColoredHypergraph V E C) (X : Finset E) {e : E} :
    e ∈ (H.deleteEdges X).edges ↔ e ∈ H.edges ∧ e ∉ X := by
  classical
  unfold deleteEdges edges
  simp only [Finset.mem_filter]

/-- `H.deleteEdges X` has edge set `H.edges \ X`. -/
theorem deleteEdges_edges [DecidableEq E] (H : EdgeColoredHypergraph V E C) (X : Finset E) :
    (H.deleteEdges X).edges = H.edges \ X := by
  ext e
  rw [mem_deleteEdges_edges_iff, Finset.mem_sdiff]

/-- Active edges of `H.deleteEdges X` retain their incident vertex sets. -/
theorem deleteEdges_inc_of_mem (H : EdgeColoredHypergraph V E C) (X : Finset E) {e : E}
    (he : e ∈ (H.deleteEdges X).edges) : (H.deleteEdges X).inc e = H.inc e := by
  classical
  have hmem : e ∈ H.edges ∧ e ∉ X := (H.mem_deleteEdges_edges_iff X).1 he
  unfold deleteEdges inc
  simp only [Finset.mem_filter, hmem.1, hmem.2, not_false_eq_true, and_self, ↓reduceIte]

/-- `H.deleteEdges X` has the same color palette as `H`. -/
@[simp]
theorem deleteEdges_colors (H : EdgeColoredHypergraph V E C) (X : Finset E) :
    (H.deleteEdges X).colors = H.colors := by
  rfl

/-- `H.deleteEdges X` has the same edge-color function as `H`. -/
@[simp]
theorem deleteEdges_color (H : EdgeColoredHypergraph V E C) (X : Finset E) :
    (H.deleteEdges X).color = H.color := by
  rfl

/-- Zero-mistake satisfiability for Local ECC with budget `b`. -/
def CanSatisfyLocal (H : EdgeColoredHypergraph V E C) (b : ℕ) : Prop :=
  ∃ lam, H.IsLocalColoring b lam ∧ H.mistakeCount lam = 0

/-- Zero-mistake satisfiability for Global ECC with budget `b`. -/
def CanSatisfyGlobal (H : EdgeColoredHypergraph V E C) (b : ℕ) : Prop :=
  ∃ lam, H.IsGlobalColoring b lam ∧ H.mistakeCount lam = 0

/-- Zero-mistake satisfiability for Robust ECC with budget `b`. -/
def CanSatisfyRobust (H : EdgeColoredHypergraph V E C) (b : ℕ) : Prop :=
  ∃ lam, H.IsRobustColoring b lam ∧ H.mistakeCount lam = 0

/-- **Zero-mistake Local ECC characterization**: all edges can be satisfied with at most `b` colors
per node iff every vertex has chromatic degree at most `b`. -/
theorem canSatisfyLocal_iff (H : EdgeColoredHypergraph V E C) (b : ℕ) :
    H.CanSatisfyLocal b ↔ ∀ v ∈ H.verts, H.chromaticDegree v ≤ b := by
  constructor
  · rintro ⟨lam, hlam, h0⟩ v hv
    have hsub := (H.forall_isSatisfied_iff_incColors_subset lam).1
      ((H.mistakeCount_eq_zero_iff lam).1 h0) v hv
    exact (Finset.card_le_card hsub).trans (hlam.2 v hv)
  · intro hdeg
    refine ⟨fun v ↦ H.incColors v, ⟨fun v _ ↦ H.incColors_subset_colors v, hdeg⟩, ?_⟩
    rw [H.mistakeCount_eq_zero_iff, H.forall_isSatisfied_iff_incColors_subset]
    exact fun _ _ ↦ Finset.Subset.rfl

/-- **Zero-mistake Global ECC characterization**: for nonempty color palette, all edges can be
satisfied with global extra budget `b` iff `∑_{v ∈ V} (d_v^χ - 1) ≤ b`. -/
theorem canSatisfyGlobal_iff (H : EdgeColoredHypergraph V E C) (b : ℕ) (hc : H.colors.Nonempty) :
    H.CanSatisfyGlobal b ↔ ∑ v ∈ H.verts, (H.chromaticDegree v - 1) ≤ b := by
  classical
  obtain ⟨c₀, hc₀⟩ := hc
  constructor
  · rintro ⟨lam, hlam, h0⟩
    have hsub := (H.forall_isSatisfied_iff_incColors_subset lam).1
      ((H.mistakeCount_eq_zero_iff lam).1 h0)
    calc ∑ v ∈ H.verts, (H.chromaticDegree v - 1)
        ≤ ∑ v ∈ H.verts, ((lam v).card - 1) :=
          Finset.sum_le_sum fun v hv ↦ Nat.sub_le_sub_right (Finset.card_le_card (hsub v hv)) 1
      _ ≤ b := hlam.2.2
  · intro hsum
    let lam : V → Finset C := fun v ↦
      if (H.incColors v).Nonempty then H.incColors v else {c₀}
    refine ⟨lam, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v _
      dsimp only [lam]
      split_ifs
      · exact H.incColors_subset_colors v
      · exact Finset.singleton_subset_iff.2 hc₀
    · intro v _
      dsimp only [lam]
      split_ifs with hne
      · exact Finset.one_le_card.2 hne
      · simp
    · calc ∑ v ∈ H.verts, ((lam v).card - 1)
          = ∑ v ∈ H.verts, (H.chromaticDegree v - 1) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            dsimp only [lam]
            split_ifs with hne
            · rfl
            · have h0 : H.chromaticDegree v = 0 := by
                rw [chromaticDegree_eq_card_incColors, Finset.not_nonempty_iff_eq_empty.1 hne,
                  Finset.card_empty]
              simp [h0]
        _ ≤ b := hsum
    · rw [H.mistakeCount_eq_zero_iff, H.forall_isSatisfied_iff_incColors_subset]
      intro v _
      dsimp only [lam]
      split_ifs with hne
      · exact Finset.Subset.rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        exact Finset.empty_subset _

/-- **Zero-mistake Robust ECC characterization**: for nonempty color palette, all edges can be
satisfied by deleting at most `b` nodes iff at most `b` vertices have chromatic degree `≥ 2`. -/
theorem canSatisfyRobust_iff (H : EdgeColoredHypergraph V E C) (b : ℕ) (hc : H.colors.Nonempty) :
    H.CanSatisfyRobust b ↔
      (@Finset.filter V (fun v ↦ 2 ≤ H.chromaticDegree v) (Classical.decPred _) H.verts).card ≤
        b := by
  classical
  obtain ⟨c₀, hc₀⟩ := hc
  constructor
  · rintro ⟨lam, ⟨-, D, hDV, hDb, -, hDrem⟩, h0⟩
    have hsub := (H.forall_isSatisfied_iff_incColors_subset lam).1
      ((H.mistakeCount_eq_zero_iff lam).1 h0)
    refine (Finset.card_le_card fun v hv ↦ ?_).trans hDb
    have hv' : v ∈ H.verts ∧ 2 ≤ H.chromaticDegree v := by
      simpa only [Finset.mem_filter] using hv
    by_contra hvD
    have h1 := hDrem v hv'.1 hvD
    have h2 : H.chromaticDegree v ≤ (lam v).card := Finset.card_le_card (hsub v hv'.1)
    omega
  · intro hcard
    let D : Finset V :=
      @Finset.filter V (fun v ↦ 2 ≤ H.chromaticDegree v) (Classical.decPred _) H.verts
    let lam : V → Finset C := fun v ↦
      if v ∈ D then H.colors
      else if (H.incColors v).Nonempty then H.incColors v else {c₀}
    refine ⟨lam, ⟨?_, D, fun v hv ↦ ((@Finset.mem_filter V _ (Classical.decPred _) _ _).1 hv).1,
      hcard, ?_, ?_⟩, ?_⟩
    · intro v _
      dsimp only [lam]
      split_ifs
      · exact Finset.Subset.rfl
      · exact H.incColors_subset_colors v
      · exact Finset.singleton_subset_iff.2 hc₀
    · intro v hv
      simp only [lam, hv, ↓reduceIte]
    · intro v hvV hvD
      have hlt : H.chromaticDegree v < 2 := by
        by_contra hge
        push Not at hge
        exact hvD ((@Finset.mem_filter V _ (Classical.decPred _) _ _).2 ⟨hvV, hge⟩)
      simp only [lam, hvD, ↓reduceIte]
      split_ifs with hne
      · have hpos := Finset.one_le_card.2 hne
        rw [chromaticDegree_eq_card_incColors] at hlt
        omega
      · simp
    · rw [H.mistakeCount_eq_zero_iff, H.forall_isSatisfied_iff_incColors_subset]
      intro v _
      dsimp only [lam]
      split_ifs with hvD hne
      · exact H.incColors_subset_colors v
      · exact Finset.Subset.rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        exact Finset.empty_subset _

/-- Local ECC decision predicate: does there exist a feasible Local ECC coloring making at most `t`
mistakes? -/
def HasLocalSolution (H : EdgeColoredHypergraph V E C) (t b : ℕ) : Prop :=
  ∃ lam, H.IsLocalColoring b lam ∧ H.mistakeCount lam ≤ t

/-- Characterization of `H.HasLocalSolution t b`. -/
theorem hasLocalSolution_iff (H : EdgeColoredHypergraph V E C) (t b : ℕ) :
    H.HasLocalSolution t b ↔ ∃ lam, H.IsLocalColoring b lam ∧ H.mistakeCount lam ≤ t :=
  Iff.rfl

/-- Global ECC decision predicate: does there exist a feasible Global ECC coloring making at most
`t` mistakes? -/
def HasGlobalSolution (H : EdgeColoredHypergraph V E C) (t b : ℕ) : Prop :=
  ∃ lam, H.IsGlobalColoring b lam ∧ H.mistakeCount lam ≤ t

/-- Characterization of `H.HasGlobalSolution t b`. -/
theorem hasGlobalSolution_iff (H : EdgeColoredHypergraph V E C) (t b : ℕ) :
    H.HasGlobalSolution t b ↔ ∃ lam, H.IsGlobalColoring b lam ∧ H.mistakeCount lam ≤ t :=
  Iff.rfl

/-- Robust ECC decision predicate: does there exist a feasible Robust ECC coloring making at most
`t` mistakes? -/
def HasRobustSolution (H : EdgeColoredHypergraph V E C) (t b : ℕ) : Prop :=
  ∃ lam, H.IsRobustColoring b lam ∧ H.mistakeCount lam ≤ t

/-- Characterization of `H.HasRobustSolution t b`. -/
theorem hasRobustSolution_iff (H : EdgeColoredHypergraph V E C) (t b : ℕ) :
    H.HasRobustSolution t b ↔ ∃ lam, H.IsRobustColoring b lam ∧ H.mistakeCount lam ≤ t :=
  Iff.rfl

/-- Deleting a set `X` of edges satisfies all remaining edges under `lam` iff
`H.mistakes lam ⊆ X`. -/
private theorem mistakeCount_deleteEdges_eq_zero_iff (H : EdgeColoredHypergraph V E C)
    (X : Finset E) (lam : V → Finset C) :
    (H.deleteEdges X).mistakeCount lam = 0 ↔ H.mistakes lam ⊆ X := by
  classical
  rw [mistakeCount_eq_zero_iff]
  constructor
  · intro h e he
    rw [mem_mistakes_iff] at he
    by_contra heX
    have he' : e ∈ (H.deleteEdges X).edges := (H.mem_deleteEdges_edges_iff X).2 ⟨he.1, heX⟩
    have hsat := h e he'
    have hmis := (isMistake_iff_not_isSatisfied H lam e).1 he.2
    apply hmis
    intro v hv
    have hv' : v ∈ (H.deleteEdges X).inc e := by rwa [deleteEdges_inc_of_mem H X he']
    exact hsat v hv'
  · intro hsub e he v hv
    obtain ⟨heE, heX⟩ := (H.mem_deleteEdges_edges_iff X).1 he
    have hv' : v ∈ H.inc e := by rwa [deleteEdges_inc_of_mem H X he] at hv
    by_contra hnot
    exact heX (hsub ((mem_mistakes_iff H lam).2 ⟨heE, v, hv', hnot⟩))

/-- **Edge-deletion equivalence for Local ECC** (Section 2): `H` admits a Local ECC coloring with at
most `t` mistakes iff some `X ⊆ E(H)` with `|X| ≤ t` makes `H \ X` zero-mistake satisfiable. -/
theorem hasLocalSolution_iff_exists_deleteEdges (H : EdgeColoredHypergraph V E C) (t b : ℕ) :
    H.HasLocalSolution t b ↔
      ∃ X ⊆ H.edges, X.card ≤ t ∧ (H.deleteEdges X).CanSatisfyLocal b := by
  classical
  constructor
  · rintro ⟨lam, hlam, hcard⟩
    refine ⟨H.mistakes lam, Finset.filter_subset _ _, hcard, lam, hlam, ?_⟩
    exact (H.mistakeCount_deleteEdges_eq_zero_iff _ _).2 Finset.Subset.rfl
  · rintro ⟨X, -, hXt, lam, hlam, h0⟩
    have hsub := (H.mistakeCount_deleteEdges_eq_zero_iff X lam).1 h0
    exact ⟨lam, hlam, (Finset.card_le_card hsub).trans hXt⟩

/-- **Edge-deletion equivalence for Global ECC** (Section 2). -/
theorem hasGlobalSolution_iff_exists_deleteEdges (H : EdgeColoredHypergraph V E C) (t b : ℕ) :
    H.HasGlobalSolution t b ↔
      ∃ X ⊆ H.edges, X.card ≤ t ∧ (H.deleteEdges X).CanSatisfyGlobal b := by
  classical
  constructor
  · rintro ⟨lam, hlam, hcard⟩
    refine ⟨H.mistakes lam, Finset.filter_subset _ _, hcard, lam, hlam, ?_⟩
    exact (H.mistakeCount_deleteEdges_eq_zero_iff _ _).2 Finset.Subset.rfl
  · rintro ⟨X, -, hXt, lam, hlam, h0⟩
    have hsub := (H.mistakeCount_deleteEdges_eq_zero_iff X lam).1 h0
    exact ⟨lam, hlam, (Finset.card_le_card hsub).trans hXt⟩

/-- **Edge-deletion equivalence for Robust ECC** (Section 2). -/
theorem hasRobustSolution_iff_exists_deleteEdges (H : EdgeColoredHypergraph V E C) (t b : ℕ) :
    H.HasRobustSolution t b ↔
      ∃ X ⊆ H.edges, X.card ≤ t ∧ (H.deleteEdges X).CanSatisfyRobust b := by
  classical
  constructor
  · rintro ⟨lam, hlam, hcard⟩
    refine ⟨H.mistakes lam, Finset.filter_subset _ _, hcard, lam, hlam, ?_⟩
    exact (H.mistakeCount_deleteEdges_eq_zero_iff _ _).2 Finset.Subset.rfl
  · rintro ⟨X, -, hXt, lam, hlam, h0⟩
    have hsub := (H.mistakeCount_deleteEdges_eq_zero_iff X lam).1 h0
    exact ⟨lam, hlam, (Finset.card_le_card hsub).trans hXt⟩

end Combinatorics

end EdgeColoredHypergraph

/-! ### Encoded computational instances and decision problems -/

/-- A concrete finite edge-colored hypergraph encoded by a list of declared natural-number vertices
and a list of colored hyperedges `(verts, color)`. Following `Cslib.Complexity.Graph`, duplicate
vertices in `vertices` or inside a hyperedge are deduplicated and undeclared vertices in a hyperedge
are ignored, while distinct entries of `edges` represent distinct edge indices. -/
@[ext]
structure EncodedHypergraph where
  /-- The declared vertices of the hypergraph. -/
  vertices : List ℕ
  /-- The list of colored hyperedges `(incident vertex list, color label)`. -/
  edges : List (List ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of a single colored hyperedge `(vertex list, color)`. -/
abbrev encColoredEdge : List ℕ × ℕ ↪ List Bool :=
  encPair (encList encNat) encNat

/-- Binary encoding of `EncodedHypergraph`: framed pair of vertex list and colored edge list. -/
@[expose] def encEncodedHypergraph : EncodedHypergraph ↪ List Bool :=
  ⟨fun H ↦ encPair (encList encNat) (encList encColoredEdge) (H.vertices, H.edges),
    fun H₁ H₂ h ↦ by
      have h' := (encPair (encList encNat) (encList encColoredEdge)).injective h
      cases H₁; cases H₂; simp_all⟩

/-- Unfolding of `encEncodedHypergraph`. -/
theorem encEncodedHypergraph_apply (H : EncodedHypergraph) :
    encEncodedHypergraph H =
      encPair (encList encNat) (encList encColoredEdge) (H.vertices, H.edges) := by
  rfl

private theorem computableInDegree_encodedHypergraphFields :
    ComputableInDegree (fun H : EncodedHypergraph ↦ (H.vertices, H.edges))
      encEncodedHypergraph (encPair (encList encNat) (encList encColoredEdge)) 1 1 :=
  ComputableInDegree.of_eq fun _ ↦ rfl

/-- Projecting `EncodedHypergraph.vertices` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_encodedHypergraph_vertices {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → EncodedHypergraph} (h : ComputableInPolyTime g encIn encEncodedHypergraph) :
    ComputableInPolyTime (fun a ↦ (g a).vertices) encIn (encList encNat) :=
  (ComputableInDegree.fst' computableInDegree_encodedHypergraphFields).computableInPolyTime.comp h

/-- Projecting `EncodedHypergraph.edges` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_encodedHypergraph_edges {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → EncodedHypergraph} (h : ComputableInPolyTime g encIn encEncodedHypergraph) :
    ComputableInPolyTime (fun a ↦ (g a).edges) encIn (encList encColoredEdge) :=
  (ComputableInDegree.snd' computableInDegree_encodedHypergraphFields).computableInPolyTime.comp h

/-- Constructing an `EncodedHypergraph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_encodedHypergraph_mk {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {es : γ → List (List ℕ × ℕ)}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hes : ComputableInPolyTime es encIn (encList encColoredEdge)) :
    ComputableInPolyTime (fun a ↦ EncodedHypergraph.mk (vs a) (es a)) encIn encEncodedHypergraph :=
  (hvs.prod hes).of_enc_eq fun _ ↦ rfl

/-- Canonical bridge from `EncodedHypergraph` to `EdgeColoredHypergraph ℕ (Fin H.edges.length) ℕ`.
The color palette is `insert 0 (H.edges.map Prod.snd).toFinset`, which is always nonempty and
contains every edge color. -/
def EncodedHypergraph.toEdgeColoredHypergraph (H : EncodedHypergraph) :
    EdgeColoredHypergraph ℕ (Fin H.edges.length) ℕ where
  toMultiHypergraph :=
    { verts := H.vertices.toFinset
      edges := Finset.univ
      inc := fun e ↦ H.edges[e].1.toFinset ∩ H.vertices.toFinset
      inc_subset_verts := fun _ _ ↦ Finset.inter_subset_right
      inc_eq_empty_of_notMem := fun _ h ↦ (h (Finset.mem_univ _)).elim }
  colors := insert 0 (H.edges.map Prod.snd).toFinset
  color := fun e ↦ H.edges[e].2
  color_mem := fun e _ ↦
    Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨H.edges[e], List.getElem_mem _,
      rfl⟩))

/-- The color palette of `H.toEdgeColoredHypergraph` is always nonempty. -/
theorem EncodedHypergraph.colors_nonempty (H : EncodedHypergraph) :
    H.toEdgeColoredHypergraph.colors.Nonempty :=
  ⟨0, Finset.mem_insert_self 0 _⟩

/-- The vertex set of `H.toEdgeColoredHypergraph` is `H.vertices.toFinset`. -/
@[simp]
theorem EncodedHypergraph.toEdgeColoredHypergraph_verts (H : EncodedHypergraph) :
    H.toEdgeColoredHypergraph.verts = H.vertices.toFinset := by
  rfl

/-- The edge set of `H.toEdgeColoredHypergraph` is `Finset.univ`. -/
@[simp]
theorem EncodedHypergraph.toEdgeColoredHypergraph_edges (H : EncodedHypergraph) :
    H.toEdgeColoredHypergraph.edges = Finset.univ := by
  rfl

/-- Incidence in `H.toEdgeColoredHypergraph`. -/
theorem EncodedHypergraph.mem_toEdgeColoredHypergraph_inc (H : EncodedHypergraph)
    {e : Fin H.edges.length} {v : ℕ} :
    v ∈ H.toEdgeColoredHypergraph.inc e ↔ v ∈ H.edges[e].1 ∧ v ∈ H.vertices := by
  simp only [toEdgeColoredHypergraph, EdgeColoredHypergraph.inc, Finset.mem_inter,
    List.mem_toFinset]

/-- Edge color in `H.toEdgeColoredHypergraph`. -/
@[simp]
theorem EncodedHypergraph.toEdgeColoredHypergraph_color (H : EncodedHypergraph)
    (e : Fin H.edges.length) :
    H.toEdgeColoredHypergraph.color e = H.edges[e].2 := by
  rfl

/-- A decision instance `(H, t, b)` for Local ECC, Global ECC, or Robust ECC (Section 5). -/
@[ext]
structure ECCInstance where
  /-- The encoded edge-colored hypergraph `H`. -/
  graph : EncodedHypergraph
  /-- The maximum number `t` of allowed edge mistakes. -/
  t : ℕ
  /-- The overlap or node-deletion budget `b`. -/
  b : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ECCInstance`: framed `(graph, (t, b))` with `t` and `b` in binary. -/
@[expose] def encECCInstance : ECCInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encEncodedHypergraph (encPair encNat encNat) (x.graph, (x.t, x.b)),
    fun x₁ x₂ h ↦ by
      have h' := (encPair encEncodedHypergraph (encPair encNat encNat)).injective h
      cases x₁; cases x₂; simp_all⟩

/-- Unfolding of `encECCInstance`. -/
theorem encECCInstance_apply (x : ECCInstance) :
    encECCInstance x =
      encPair encEncodedHypergraph (encPair encNat encNat) (x.graph, (x.t, x.b)) := by
  rfl

private theorem computableInDegree_eccInstanceFields :
    ComputableInDegree (fun x : ECCInstance ↦ (x.graph, (x.t, x.b)))
      encECCInstance (encPair encEncodedHypergraph (encPair encNat encNat)) 1 1 :=
  ComputableInDegree.of_eq fun _ ↦ rfl

/-- Projecting `ECCInstance.graph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_eccInstance_graph {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ECCInstance} (h : ComputableInPolyTime g encIn encECCInstance) :
    ComputableInPolyTime (fun a ↦ (g a).graph) encIn encEncodedHypergraph :=
  (ComputableInDegree.fst' computableInDegree_eccInstanceFields).computableInPolyTime.comp h

/-- Projecting `ECCInstance.t` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_eccInstance_t {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ECCInstance} (h : ComputableInPolyTime g encIn encECCInstance) :
    ComputableInPolyTime (fun a ↦ (g a).t) encIn encNat :=
  ((ComputableInDegree.fst' (ComputableInDegree.snd'
    computableInDegree_eccInstanceFields)).computableInPolyTime).comp h

/-- Projecting `ECCInstance.b` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_eccInstance_b {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ECCInstance} (h : ComputableInPolyTime g encIn encECCInstance) :
    ComputableInPolyTime (fun a ↦ (g a).b) encIn encNat :=
  ((ComputableInDegree.snd' (ComputableInDegree.snd'
    computableInDegree_eccInstanceFields)).computableInPolyTime).comp h

/-- Constructing an `ECCInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_eccInstance_mk {γ : Type} {encIn : γ ↪ List Bool}
    {H : γ → EncodedHypergraph} {t b : γ → ℕ}
    (hH : ComputableInPolyTime H encIn encEncodedHypergraph)
    (ht : ComputableInPolyTime t encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a ↦ ECCInstance.mk (H a) (t a) (b a)) encIn encECCInstance :=
  (hH.prod (ht.prod hb)).of_enc_eq fun _ ↦ rfl

/-- The decision problem **Local ECC** (`Locally-Budgeted Overlapping-ECC`, Section 5): instances
`(H, t, b)` admitting a node coloring with at most `b` colors per vertex and at most `t`
mistakes. -/
def LocalECC : Set ECCInstance :=
  {x | x.graph.toEdgeColoredHypergraph.HasLocalSolution x.t x.b}

/-- The decision problem **Global ECC** (`Globally-Budgeted Overlapping-ECC`, Section 5): instances
`(H, t, b)` admitting a node coloring with at least one color per vertex, at most `b` extra color
assignments in total, and at most `t` mistakes. -/
def GlobalECC : Set ECCInstance :=
  {x | x.graph.toEdgeColoredHypergraph.HasGlobalSolution x.t x.b}

/-- The decision problem **Robust ECC** (Section 5): instances `(H, t, b)` admitting a node coloring
deleting at most `b` vertices (giving them all colors) with one color on remaining vertices and at
most `t` mistakes. -/
def RobustECC : Set ECCInstance :=
  {x | x.graph.toEdgeColoredHypergraph.HasRobustSolution x.t x.b}

/-- Membership characterization of `LocalECC`. -/
theorem mem_LocalECC_iff {x : ECCInstance} :
    x ∈ LocalECC ↔ x.graph.toEdgeColoredHypergraph.HasLocalSolution x.t x.b :=
  Iff.rfl

/-- Membership characterization of `GlobalECC`. -/
theorem mem_GlobalECC_iff {x : ECCInstance} :
    x ∈ GlobalECC ↔ x.graph.toEdgeColoredHypergraph.HasGlobalSolution x.t x.b :=
  Iff.rfl

/-- Membership characterization of `RobustECC`. -/
theorem mem_RobustECC_iff {x : ECCInstance} :
    x ∈ RobustECC ↔ x.graph.toEdgeColoredHypergraph.HasRobustSolution x.t x.b :=
  Iff.rfl

end Papers.arxiv_2305_17598
