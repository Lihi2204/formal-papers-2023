module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13014.Defs

/-!
# Unlabeled Subgraphs and Zero-Regular Vanishing

This module develops the theory of non-empty unlabeled subgraphs of $K_V$ without isolated vertices
(`UnlabeledSubgraph V`) for *The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`)
under standard Lean axioms:

1. **Support graphs**: properties of `supportGraph E` (pushforward to `fromEdgeSet E`, absence of
   isolated vertices, edge cardinality, nonemptiness, and `supportGraph E ≠ ⊥`).
2. **Unlabeled subgraph invariants**: unique representation of finite isolated-vertex-free graphs
   (`UnlabeledSubgraph.existsUnique_mk_iso`), edge count, vertex count, minimum degree, clique
   predicate (`UnlabeledSubgraph.IsClique`), and symmetric-kernel homomorphism density
   (`UnlabeledSubgraph.homDensity`).
3. **Zero-regular vanishing at degree-one vertices**: if `K` is `0`-regular (`K.IsRegularOf 0`) and
   `H.minDegree < 2`, then `H.homDensity K = 0`
   (`UnlabeledSubgraph.homDensity_eq_zero_of_minDegree_lt_two`).
4. **Canonical cliques**: `UnlabeledSubgraph.cliqueSubgraph` ($K_z$ for $2 \le z \le |V|$) and
   `UnlabeledSubgraph.topClique` ($K_{|V|}$), with exact classification of
   `UnlabeledSubgraph.IsClique`.

## Main declarations

- `Papers.arxiv_2306_13014.map_subtype_supportGraph`,
  `Papers.arxiv_2306_13014.supportGraph_not_isIsolated`,
  `Papers.arxiv_2306_13014.natCard_edgeSet_supportGraph`,
  `Papers.arxiv_2306_13014.nonempty_edgeSupport`,
  `Papers.arxiv_2306_13014.supportGraph_ne_bot`
- `Papers.arxiv_2306_13014.UnlabeledSubgraph.existsUnique_mk_iso`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.edgeCount`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.vertexCount`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.minDegree`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.IsClique`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.homDensity`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.homDensity_eq_zero_of_minDegree_lt_two`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.cliqueSubgraph`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.topClique`

## Source correspondence

- Section 2 (`main.tex`, lines 259–289):
  - $t(H, \Delta)$ -> `UnlabeledSubgraph.homDensity`
  - Non-empty unlabeled subgraphs of $K_m$ without isolated vertices ->
    `UnlabeledSubgraph`, `UnlabeledSubgraph.cliqueSubgraph`, `UnlabeledSubgraph.topClique`
  - Degree-1 vanishing ->
    `UnlabeledSubgraph.homDensity_eq_zero_of_minDegree_lt_two`

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits

open scoped Topology unitInterval

namespace Papers.arxiv_2306_13014

section UnlabeledSubgraphs

variable {V : Type*}

private theorem card_edgeFinset_eq_natCard {U : Type*} (G : SimpleGraph U) [Fintype G.edgeSet] :
    #G.edgeFinset = Nat.card G.edgeSet := by
  rw [G.edgeFinset_card, Nat.card_eq_fintype_card]

/-- Pushing `supportGraph E` into `V` along `Subtype.val` recovers `SimpleGraph.fromEdgeSet E`. -/
theorem map_subtype_supportGraph (E : Finset (Sym2 V)) :
    (supportGraph E).map (Function.Embedding.subtype _) =
      SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) := by
  ext a b
  rw [SimpleGraph.map_adj, SimpleGraph.fromEdgeSet_adj]
  simp only [Function.Embedding.coe_subtype, supportGraph_adj, Finset.mem_coe]
  exact ⟨by rintro ⟨⟨a', _⟩, ⟨b', _⟩, ⟨he, hne⟩, rfl, rfl⟩; exact ⟨he, hne⟩,
    fun ⟨he, hne⟩ ↦ ⟨⟨a, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩,
      ⟨b, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩, ⟨he, hne⟩, rfl, rfl⟩⟩

private theorem edgeSet_fromEdgeSet_of_nonDiag {E : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet = (E : Set (Sym2 V)) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun e he hmem ↦ hdiag e he hmem

/-- When `E` contains no diagonal loops, `supportGraph E` has no isolated vertices. -/
theorem supportGraph_not_isIsolated {E : Finset (Sym2 V)} (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (u : edgeSupport E) : ¬ (supportGraph E).IsIsolated u := by
  obtain ⟨e, he, hue⟩ := mem_edgeSupport.mp u.2
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := fun h ↦ hdiag s(a, b) he (by simpa using h)
    rcases Sym2.mem_iff.mp hue with ha | hb
    · refine fun hIso ↦ hIso ⟨b, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩ ?_
      rw [supportGraph_adj, ha]
      exact ⟨he, hne⟩
    · refine fun hIso ↦ hIso ⟨a, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩ ?_
      rw [supportGraph_adj, hb, Sym2.eq_swap]
      exact ⟨he, hne.symm⟩

/-- For non-diagonal `E`, `Nat.card (supportGraph E).edgeSet = E.card`. -/
theorem natCard_edgeSet_supportGraph {E : Finset (Sym2 V)} (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    Nat.card (supportGraph E).edgeSet = E.card := by
  classical
  let f : edgeSupport E ↪ V := Function.Embedding.subtype _
  have hset : f.sym2Map '' (supportGraph E).edgeSet = (E : Set (Sym2 V)) := by
    rw [← SimpleGraph.edgeSet_map, map_subtype_supportGraph, edgeSet_fromEdgeSet_of_nonDiag hdiag]
  rw [Nat.card_congr (Equiv.Set.image f.sym2Map (supportGraph E).edgeSet f.sym2Map.injective),
    hset, Nat.card_eq_fintype_card]
  simp

/-- When `E` is non-empty, `edgeSupport E` is nonempty. -/
theorem nonempty_edgeSupport {E : Finset (Sym2 V)} (hne : E.Nonempty) :
    Nonempty (edgeSupport E) := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b => exact ⟨⟨a, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩⟩

/-- When `E` is non-empty and loop-free, `supportGraph E` is non-empty (`≠ ⊥`). -/
theorem supportGraph_ne_bot {E : Finset (Sym2 V)} (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hne : E.Nonempty) : supportGraph E ≠ ⊥ := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    intro hbot
    have hadj : (supportGraph E).Adj ⟨a, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩
        ⟨b, mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩⟩ :=
      (supportGraph_adj _ _).mpr ⟨he, fun h ↦ hdiag s(a, b) he (by simpa using h)⟩
    rw [hbot] at hadj
    exact hadj

namespace UnlabeledSubgraph

/-- Any finite non-empty simple graph `H₀` without isolated vertices and with at most `|V|`
vertices is represented by a unique `H : UnlabeledSubgraph V`. -/
theorem existsUnique_mk_iso [Fintype V] {U : Type*} [Fintype U] (H₀ : SimpleGraph U)
    (hne : H₀ ≠ ⊥) (hiso : ∀ u : U, ¬ H₀.IsIsolated u)
    (hcard : Fintype.card U ≤ Fintype.card V) :
    ∃! H : UnlabeledSubgraph V,
      ∀ (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hneE : E.Nonempty),
        H = mk E hdiag hneE → Nonempty (supportGraph E ≃g H₀) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let E : Finset (Sym2 V) := (H₀.map f).edgeFinset
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset he
  have hneE : E.Nonempty := by
    obtain ⟨e, he⟩ := SimpleGraph.edgeSet_nonempty.mpr hne
    induction e using Sym2.ind with
    | _ a b => exact ⟨s(f a, f b), SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.map_adj_apply.mpr he)⟩
  have hmem (a : U) : f a ∈ edgeSupport E := by
    by_contra hno
    apply hiso a
    intro b hab
    exact hno (mem_edgeSupport.mpr ⟨s(f a, f b),
      SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.map_adj_apply.mpr hab), by simp⟩)
  have hsurj (v : edgeSupport E) : ∃ a : U, f a = v.1 := by
    obtain ⟨e, he, hve⟩ := mem_edgeSupport.mp v.2
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨a, b, _, ha, hb⟩ :=
        (SimpleGraph.map_adj f H₀ x y).mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩
  let φ : H₀ ≃g supportGraph E :=
    { toFun := fun a ↦ ⟨f a, hmem a⟩
      invFun := fun v ↦ (hsurj v).choose
      left_inv := fun a ↦ f.injective ((hsurj ⟨f a, hmem a⟩).choose_spec)
      right_inv := fun v ↦ Subtype.ext ((hsurj v).choose_spec)
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, supportGraph_adj, E, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.map_adj_apply, and_iff_left_iff_imp]
        exact fun h ↦ f.injective.ne (H₀.ne_of_adj h) }
  refine ⟨mk E hdiag hneE, fun E' hdiag' hne' hEq ↦ ?_, fun H' hH' ↦ ?_⟩
  · obtain ⟨ψ⟩ := mk_eq_mk_iff.mp hEq.symm
    exact ⟨ψ.trans φ.symm⟩
  · obtain ⟨E', hdiag', hne', rfl⟩ := exists_repr H'
    obtain ⟨ψ⟩ := hH' E' hdiag' hne' rfl
    exact mk_eq_mk_iff.mpr ⟨ψ.trans φ⟩

private theorem iso_degree_eq {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) (u : U₁) : G₂.degree (φ u) = G₁.degree u := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (φ.mapNeighborSet u)).symm

private theorem iso_minDegree_eq {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] [Nonempty U₁]
    [Nonempty U₂] {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) : G₁.minDegree = G₂.minDegree := by
  refine le_antisymm
    (SimpleGraph.le_minDegree_of_forall_le_degree G₂ _ fun v ↦ by
      rw [← φ.apply_symm_apply v, iso_degree_eq φ]
      exact G₁.minDegree_le_degree _)
    (SimpleGraph.le_minDegree_of_forall_le_degree G₁ _ fun u ↦ by
      rw [← iso_degree_eq φ u]
      exact G₂.minDegree_le_degree _)

/-- The **edge count** $e(H)$ of an unlabeled subgraph `H : UnlabeledSubgraph V`. -/
def edgeCount (H : UnlabeledSubgraph V) : ℕ :=
  Quotient.lift (fun E : NonemptyEdgeSet V ↦ E.1.card)
    (fun E₁ E₂ h ↦ by
      obtain ⟨φ⟩ := h
      rw [← natCard_edgeSet_supportGraph E₁.2.1, ← natCard_edgeSet_supportGraph E₂.2.1]
      exact Nat.card_congr φ.mapEdgeSet) H

/-- Evaluating `edgeCount` on a representative `mk E hdiag hne`. -/
@[simp] theorem edgeCount_mk (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hne : E.Nonempty) : (mk E hdiag hne).edgeCount = E.card := (rfl)

/-- Every `H : UnlabeledSubgraph V` has at least one edge (`0 < H.edgeCount`). -/
theorem edgeCount_pos (H : UnlabeledSubgraph V) : 0 < H.edgeCount := by
  obtain ⟨E, hdiag, hne, rfl⟩ := exists_repr H
  simpa [edgeCount_mk] using Finset.card_pos.mpr hne

/-- The **vertex count** $|V(H)|$ of an unlabeled subgraph `H : UnlabeledSubgraph V`. -/
def vertexCount (H : UnlabeledSubgraph V) : ℕ := by
  classical
  exact Quotient.lift (fun E : NonemptyEdgeSet V ↦ Fintype.card (edgeSupport E.1))
    (fun _ _ h ↦ by obtain ⟨φ⟩ := h; exact SimpleGraph.Iso.card_eq φ) H

/-- Evaluating `vertexCount` on a representative `mk E hdiag hne`. -/
@[simp] theorem vertexCount_mk (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hne : E.Nonempty) : (mk E hdiag hne).vertexCount = Fintype.card (edgeSupport E) := by
  classical
  rfl

/-- Every `H : UnlabeledSubgraph V` satisfies `2 ≤ H.vertexCount`. -/
theorem two_le_vertexCount (H : UnlabeledSubgraph V) : 2 ≤ H.vertexCount := by
  classical
  obtain ⟨E, hdiag, hneE, rfl⟩ := exists_repr H
  rw [vertexCount_mk, Fintype.card_coe]
  obtain ⟨e, he⟩ := hneE
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := fun h ↦ hdiag s(a, b) he (by simpa using h)
    have hsub : {a, b} ⊆ edgeSupport E := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxa | hxb
      · rw [hxa]; exact mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩
      · rw [hxb]; exact mem_edgeSupport.mpr ⟨s(a, b), he, by simp⟩
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- Every `H : UnlabeledSubgraph V` satisfies `H.vertexCount ≤ Fintype.card V`. -/
theorem vertexCount_le_card [Fintype V] (H : UnlabeledSubgraph V) :
    H.vertexCount ≤ Fintype.card V := by
  obtain ⟨E, hdiag, hne, rfl⟩ := exists_repr H
  rw [vertexCount_mk, Fintype.card_coe]
  exact Finset.card_le_univ _

/-- The **minimum degree** $\delta(H)$ of an unlabeled subgraph `H : UnlabeledSubgraph V`. -/
def minDegree (H : UnlabeledSubgraph V) : ℕ := by
  classical
  exact Quotient.lift
    (fun E : NonemptyEdgeSet V ↦
      have : Nonempty (edgeSupport E.1) := nonempty_edgeSupport E.2.2
      (supportGraph E.1).minDegree)
    (fun E₁ E₂ h ↦ by
      obtain ⟨φ⟩ := h
      have : Nonempty (edgeSupport E₁.1) := nonempty_edgeSupport E₁.2.2
      have : Nonempty (edgeSupport E₂.1) := nonempty_edgeSupport E₂.2.2
      exact iso_minDegree_eq φ)
    H

private theorem minDegree_congr_dec {U : Type*} [Fintype U] [Nonempty U] (G : SimpleGraph U)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.minDegree U G _ d₁ = @SimpleGraph.minDegree U G _ d₂ :=
  @iso_minDegree_eq U U _ _ _ _ G G d₁ d₂ SimpleGraph.Iso.refl

/-- Evaluating `minDegree` on a representative `mk E hdiag hne`. -/
theorem minDegree_mk (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty)
    [DecidableRel (supportGraph E).Adj] :
    (mk E hdiag hne).minDegree = (supportGraph E).minDegree := by
  have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
  have hmk : mk E hdiag hne = Quotient.mk (unlabeledSubgraphSetoid V) ⟨E, hdiag, hne⟩ := rfl
  dsimp only [minDegree]
  rw [hmk, Quotient.lift_mk]
  exact minDegree_congr_dec (supportGraph E) _ _

/-- Every `H : UnlabeledSubgraph V` has no isolated vertices, so `1 ≤ H.minDegree`. -/
theorem minDegree_pos (H : UnlabeledSubgraph V) : 1 ≤ H.minDegree := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := exists_repr H
  have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
  rw [minDegree_mk]
  exact SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun u ↦
    ((supportGraph E).degree_pos u).mpr (supportGraph_not_isIsolated hdiag u)

/-- If `H.minDegree < 2`, then any representative `supportGraph E` has a vertex of degree `1`. -/
theorem exists_degree_eq_one_of_minDegree_lt_two {H : UnlabeledSubgraph V}
    (hmin : H.minDegree < 2) {E : Finset (Sym2 V)} (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hne : E.Nonempty) (hH : H = mk E hdiag hne) [DecidableRel (supportGraph E).Adj] :
    ∃ u : edgeSupport E, (supportGraph E).degree u = 1 := by
  have h1 : 1 ≤ H.minDegree := H.minDegree_pos
  have heq : H.minDegree = 1 := by omega
  have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
  obtain ⟨u, hu⟩ := (supportGraph E).exists_minimal_degree_vertex
  rw [← minDegree_mk E hdiag hne, ← hH, heq] at hu
  exact ⟨u, hu.symm⟩

/-- Predicate expressing that `H : UnlabeledSubgraph V` is a clique. -/
def IsClique (H : UnlabeledSubgraph V) : Prop :=
  Quotient.lift (fun E : NonemptyEdgeSet V ↦ supportGraph E.1 = ⊤)
    (fun E₁ E₂ h ↦ by
      obtain ⟨φ⟩ := h
      refine propext ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩ <;> ext u v
      · have h1 : ∀ a b, (supportGraph E₁.1).Adj a b ↔ a ≠ b :=
          fun a b ↦ by rw [htop]; rfl
        rw [SimpleGraph.top_adj, ← φ.symm.map_adj_iff, h1, φ.symm.injective.ne_iff]
      · have h1 : ∀ a b, (supportGraph E₂.1).Adj a b ↔ a ≠ b :=
          fun a b ↦ by rw [htop]; rfl
        rw [SimpleGraph.top_adj, ← φ.map_adj_iff, h1, φ.injective.ne_iff])
    H

/-- Definitional characterization of `UnlabeledSubgraph.IsClique`. -/
@[simp]
theorem isClique_mk (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty) :
    (mk E hdiag hne).IsClique ↔ supportGraph E = ⊤ := Iff.rfl

/-- The **homomorphism density** $t(H, K)$ of an unlabeled subgraph `H : UnlabeledSubgraph V` in
a symmetric kernel `K : SymmKernel I volume`. -/
def homDensity (H : UnlabeledSubgraph V) (K : SymmKernel I (volume : Measure I)) : ℝ :=
  Quotient.lift (fun E : NonemptyEdgeSet V ↦ kernelHomDensity (supportGraph E.1) K)
    (fun _ _ h ↦ by obtain ⟨φ⟩ := h; exact kernelHomDensity_eq_of_iso φ.symm K) H

/-- Evaluating `H.homDensity K` on a representative `mk E hdiag hne`. -/
@[simp]
theorem homDensity_mk (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty)
    (K : SymmKernel I (volume : Measure I)) :
    (mk E hdiag hne).homDensity K = kernelHomDensity (supportGraph E) K := (rfl)

/-- Evaluating `H.homDensity K` on a representative `E` as an integral over `V → I`. -/
theorem homDensity_mk_eq_integral [Fintype V] (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hne : E.Nonempty) (K : SymmKernel I (volume : Measure I)) :
    (mk E hdiag hne).homDensity K =
      ∫ x : V → I, (∏ e ∈ E, K.edgeFactor x e) ∂(Measure.pi fun _ : V ↦ volume) := by
  classical
  rw [homDensity_mk, ← kernelHomDensity_map_embedding K (supportGraph E)
    (Function.Embedding.subtype _), map_subtype_supportGraph, kernelHomDensity_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl)
  ext e
  simp [edgeSet_fromEdgeSet_of_nonDiag hdiag]

/-- Scaling a kernel by `c` scales `H.homDensity` by `c ^ H.edgeCount`. -/
theorem homDensity_smul (H : UnlabeledSubgraph V) (c : ℝ)
    (K : SymmKernel I (volume : Measure I)) :
    H.homDensity (c • K) = c ^ H.edgeCount * H.homDensity K := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := exists_repr H
  rw [homDensity_mk, homDensity_mk, edgeCount_mk, kernelHomDensity_smul,
    card_edgeFinset_eq_natCard, natCard_edgeSet_supportGraph hdiag]

/-- Negating a kernel multiplies `H.homDensity` by `(-1) ^ H.edgeCount`. -/
theorem homDensity_neg (H : UnlabeledSubgraph V) (K : SymmKernel I (volume : Measure I)) :
    H.homDensity (-K) = (-1 : ℝ) ^ H.edgeCount * H.homDensity K := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := exists_repr H
  rw [homDensity_mk, homDensity_mk, edgeCount_mk, kernelHomDensity_neg,
    card_edgeFinset_eq_natCard, natCard_edgeSet_supportGraph hdiag]

/-- If `K` is `0`-regular and `H.minDegree < 2`, then `H.homDensity K = 0`. -/
theorem homDensity_eq_zero_of_minDegree_lt_two {H : UnlabeledSubgraph V}
    (hmin : H.minDegree < 2) {K : SymmKernel I (volume : Measure I)}
    (hK : K.IsRegularOf (0 : ℝ)) : H.homDensity K = 0 := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := exists_repr H
  obtain ⟨u, hu⟩ := exists_degree_eq_one_of_minDegree_lt_two hmin hdiag hne rfl
  rw [homDensity_mk]
  exact DenseGraphLimits.kernelHomDensity_eq_zero_of_isRegularOf_zero_of_degree_eq_one
    (supportGraph E) hK hu

private theorem top_fin_ne_bot {z : ℕ} (hz : 2 ≤ z) : (⊤ : SimpleGraph (Fin z)) ≠ ⊥ := by
  intro hbot
  have hadj : (⊤ : SimpleGraph (Fin z)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp
  rw [hbot] at hadj
  exact hadj

private theorem top_fin_not_isIsolated {z : ℕ} (hz : 2 ≤ z) (u : Fin z) :
    ¬ (⊤ : SimpleGraph (Fin z)).IsIsolated u := fun hIso ↦ by
  have : Nontrivial (Fin z) := Fin.nontrivial_iff_two_le.mpr hz
  obtain ⟨v, hv⟩ := exists_ne u
  exact hIso v hv.symm

/-- The unlabeled clique $K_z$ as an element of `UnlabeledSubgraph V` for `2 ≤ z ≤ |V|`. -/
def cliqueSubgraph [Fintype V] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V) :
    UnlabeledSubgraph V :=
  (existsUnique_mk_iso (⊤ : SimpleGraph (Fin z)) (top_fin_ne_bot hz)
    (top_fin_not_isIsolated hz) (by simpa using hzm)).choose

private theorem cliqueSubgraph_iso_top [Fintype V] {z : ℕ} (hz : 2 ≤ z)
    (hzm : z ≤ Fintype.card V) :
    ∃ (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty),
      cliqueSubgraph hz hzm = mk E hdiag hne ∧
        Nonempty (supportGraph E ≃g (⊤ : SimpleGraph (Fin z))) := by
  have hspec := (existsUnique_mk_iso (⊤ : SimpleGraph (Fin z)) (top_fin_ne_bot hz)
    (top_fin_not_isIsolated hz) (by simpa using hzm)).choose_spec.1
  obtain ⟨E, hdiag, hne, hEq⟩ := exists_repr (cliqueSubgraph hz hzm)
  exact ⟨E, hdiag, hne, hEq, hspec E hdiag hne hEq⟩

/-- `cliqueSubgraph hz hzm` is a clique. -/
theorem isClique_cliqueSubgraph [Fintype V] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V) :
    (cliqueSubgraph hz hzm).IsClique := by
  obtain ⟨E, hdiag, hne, heq, ⟨φ⟩⟩ := cliqueSubgraph_iso_top hz hzm
  rw [heq, isClique_mk]
  ext u v
  simpa using (φ.map_adj_iff (v := u) (w := v)).symm

/-- The vertex count of `cliqueSubgraph hz hzm` is `z`. -/
@[simp]
theorem vertexCount_cliqueSubgraph [Fintype V] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V) :
    (cliqueSubgraph hz hzm).vertexCount = z := by
  classical
  obtain ⟨E, hdiag, hne, heq, ⟨φ⟩⟩ := cliqueSubgraph_iso_top hz hzm
  rw [heq, vertexCount_mk, SimpleGraph.Iso.card_eq φ, Fintype.card_fin]

/-- The edge count of `cliqueSubgraph hz hzm` is $\binom{z}{2}$. -/
@[simp]
theorem edgeCount_cliqueSubgraph [Fintype V] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V) :
    (cliqueSubgraph hz hzm).edgeCount = z.choose 2 := by
  classical
  obtain ⟨E, hdiag, hne, heq, ⟨φ⟩⟩ := cliqueSubgraph_iso_top hz hzm
  rw [heq, edgeCount_mk, ← natCard_edgeSet_supportGraph hdiag, Nat.card_congr φ.mapEdgeSet,
    Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The minimum degree of `cliqueSubgraph hz hzm` is `z - 1`. -/
@[simp]
theorem minDegree_cliqueSubgraph [Fintype V] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V) :
    (cliqueSubgraph hz hzm).minDegree = z - 1 := by
  classical
  obtain ⟨E, hdiag, hne, heq, ⟨φ⟩⟩ := cliqueSubgraph_iso_top hz hzm
  have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
  have : Nonempty (Fin z) := ⟨⟨0, by omega⟩⟩
  rw [heq, minDegree_mk, iso_minDegree_eq φ]
  refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun u ↦ by
    simp [SimpleGraph.complete_graph_degree])
  exact ((⊤ : SimpleGraph (Fin z)).minDegree_le_degree ⟨0, by omega⟩).trans_eq (by simp)

/-- The homomorphism density of `cliqueSubgraph hz hzm` in `K` equals `kernelHomDensity ⊤ K` on
`Fin z`. -/
@[simp]
theorem homDensity_cliqueSubgraph [Fintype V] {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V)
    (K : SymmKernel I (volume : Measure I)) :
    (cliqueSubgraph hz hzm).homDensity K = kernelHomDensity (⊤ : SimpleGraph (Fin z)) K := by
  obtain ⟨E, hdiag, hne, heq, ⟨φ⟩⟩ := cliqueSubgraph_iso_top hz hzm
  rw [heq, homDensity_mk]
  exact kernelHomDensity_eq_of_iso φ.symm K

/-- Every clique `H : UnlabeledSubgraph V` equals `cliqueSubgraph hz hzm` for
`z = H.vertexCount`. -/
theorem exists_cliqueSubgraph_eq_of_isClique [Fintype V] {H : UnlabeledSubgraph V}
    (hH : H.IsClique) :
    ∃ (z : ℕ) (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V), H = cliqueSubgraph hz hzm := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := exists_repr H
  rw [isClique_mk] at hH
  let z := Fintype.card (edgeSupport E)
  have hz : 2 ≤ z := (mk E hdiag hne).two_le_vertexCount
  have hzm : z ≤ Fintype.card V := (mk E hdiag hne).vertexCount_le_card
  obtain ⟨E', hdiag', hne', heq', ⟨φ⟩⟩ := cliqueSubgraph_iso_top hz hzm
  have ψ : supportGraph E ≃g (⊤ : SimpleGraph (Fin z)) :=
    { toEquiv := Fintype.equivFin (edgeSupport E)
      map_rel_iff' := fun {u v} ↦ by
        rw [hH]
        simp [(Fintype.equivFin (edgeSupport E)).injective.eq_iff] }
  refine ⟨z, hz, hzm, ?_⟩
  rw [heq']
  exact mk_eq_mk_iff.mpr ⟨ψ.trans φ.symm⟩

/-- Characterization of `UnlabeledSubgraph.IsClique` as being equal to some `cliqueSubgraph`. -/
theorem isClique_iff_exists_cliqueSubgraph [Fintype V] (H : UnlabeledSubgraph V) :
    H.IsClique ↔ ∃ (z : ℕ) (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V), H = cliqueSubgraph hz hzm :=
  ⟨exists_cliqueSubgraph_eq_of_isClique,
    fun ⟨_, hz, hzm, hEq⟩ ↦ hEq ▸ isClique_cliqueSubgraph hz hzm⟩

/-- The full complete graph $K_{|V|}$ as an `UnlabeledSubgraph V` when `2 ≤ |V|`. -/
def topClique [Fintype V] (hm : 2 ≤ Fintype.card V) : UnlabeledSubgraph V :=
  cliqueSubgraph hm le_rfl

/-- `topClique hm` equals `cliqueSubgraph hm le_rfl`. -/
theorem topClique_eq_cliqueSubgraph [Fintype V] (hm : 2 ≤ Fintype.card V) :
    topClique hm = cliqueSubgraph hm le_rfl := (rfl)

/-- `topClique hm` is a clique. -/
theorem isClique_topClique [Fintype V] (hm : 2 ≤ Fintype.card V) : (topClique hm).IsClique :=
  isClique_cliqueSubgraph hm le_rfl

/-- The edge count of `topClique hm` is $\binom{|V|}{2}$. -/
@[simp]
theorem edgeCount_topClique [Fintype V] (hm : 2 ≤ Fintype.card V) :
    (topClique hm).edgeCount = (Fintype.card V).choose 2 :=
  edgeCount_cliqueSubgraph hm le_rfl

/-- The homomorphism density of `topClique hm` in `K` equals `kernelHomDensity ⊤ K` on `V`. -/
@[simp]
theorem homDensity_topClique [Fintype V] (hm : 2 ≤ Fintype.card V)
    (K : SymmKernel I (volume : Measure I)) :
    (topClique hm).homDensity K = kernelHomDensity (⊤ : SimpleGraph V) K := by
  rw [topClique_eq_cliqueSubgraph, homDensity_cliqueSubgraph]
  exact kernelHomDensity_eq_of_iso (SimpleGraph.Iso.completeGraph (Fintype.equivFin V)) K

end UnlabeledSubgraph

end UnlabeledSubgraphs

end Papers.arxiv_2306_13014
