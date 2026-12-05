module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.MainTheorem
public import Papers.arxiv_2311_09042.OddComponentBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Uncoloured Tutte Blowup $G_f$, Conditions `(C1)`/`(C2)`, Lemma 2, and Theorem B

Formalizes the uncoloured Tutte blowup $G_f$, its isomorphism $G_f \simeq_g G_f^c$ under any proper
edge-colouring $c$, the equivalence between Tutte's condition `(C1)` and the palette-system
condition `(C2)` (Lemma 2), and the deduction of Tutte's $f$-factor theorem
(Theorem 2 and Theorem B) from Theorem 1, from
Sections 1 and 2.2 of Čada, Furuya, Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`).

## Main declarations

- `Papers.arxiv_2311_09042.TutteFactorVert`, `Papers.arxiv_2311_09042.tuttePartS`,
  `Papers.arxiv_2311_09042.tuttePartT`, `Papers.arxiv_2311_09042.tutteFactorGraph`,
  `Papers.arxiv_2311_09042.tutteBlowupSet`,
  `Papers.arxiv_2311_09042.hasFFactor_iff_exists_isPerfectMatching`: uncoloured Tutte blowup
  $G_f$, vertex subsets $X_{S,T}$, and reduction of $f$-factors to $1$-factors in $G_f$.
- `Papers.arxiv_2311_09042.canonicalProperColoring`,
  `Papers.arxiv_2311_09042.isProperEdgeColoring_canonicalProperColoring`,
  `Papers.arxiv_2311_09042.tutteFactorGraphIsoColorFactorGraph`: canonical proper edge-colouring
  of any simple graph and graph isomorphism $G_f \simeq_g G_f^c$ for any proper edge-colouring $c$.
- `Papers.arxiv_2311_09042.SatisfiesTutteC1`, `Papers.arxiv_2311_09042.SatisfiesColorC2`,
  `Papers.arxiv_2311_09042.satisfiesTutteC1_iff_satisfiesColorC2`: equivalence between `(C1)`
  and `(C2)` (Lemma 2).
- `Papers.arxiv_2311_09042.tutte_fFactor_of_mainTheorem`,
  `Papers.arxiv_2311_09042.hasFFactor_iff_satisfiesTutteC1`: deduction of Tutte's $f$-factor
  theorem (Theorem B) from Theorem 1.

## Source correspondence

- Section 1 (`main.tex:194-228`): construction of $G_f$, $X_{S,T}$, and Theorem B.
- Section 2.2 (`main.tex:555-640`): conditions `(C1)` and `(C2)`, Lemma 2, and
  Theorem 2 (`main.tex:621-623`).
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

/-! ### Section 1: Uncoloured Tutte Blowup $G_f$ -/

section TutteBlowup

variable {V : Type*}

/-- Vertex type of the uncoloured Tutte blowup graph $G_f$: the disjoint union of
$S_u = \{u_v \mid uv \in E(G)\}$ (left summand) and
$T_u = \{u'_j \mid j < d_G(u) - f(u)\}$ (right summand) over `u : V`. -/
abbrev TutteFactorVert (G : SimpleGraph V) (f : V → ℕ) :=
  (Σ u : V, G.neighborSet u) ⊕ (Σ u : V, Fin ((G.neighborSet u).ncard - f u))

/-- Finiteness of `TutteFactorVert G f` when `V` is finite. -/
theorem finite_tutteFactorVert [Finite V] (G : SimpleGraph V) (f : V → ℕ) :
    Finite (TutteFactorVert G f) := by
  have : ∀ u : V, Finite (G.neighborSet u) := fun _ ↦ Subtype.finite
  infer_instance

/-- The vertex fiber $S_u \subseteq V(G_f)$ indexed by neighbours of `u` in `G`. -/
def tuttePartS (G : SimpleGraph V) (f : V → ℕ) (u : V) : Set (TutteFactorVert G f) :=
  {x | ∃ w : G.neighborSet u, x = .inl ⟨u, w⟩}

/-- The vertex fiber $T_u \subseteq V(G_f)$ of size `|(G.neighborSet u)| - f u`. -/
def tuttePartT (G : SimpleGraph V) (f : V → ℕ) (u : V) : Set (TutteFactorVert G f) :=
  {x | ∃ j : Fin ((G.neighborSet u).ncard - f u), x = .inr ⟨u, j⟩}

/-- Membership of `.inl ⟨v, w⟩` in `tuttePartS G f u`. -/
@[simp, grind =]
theorem inl_mem_tuttePartS_iff (G : SimpleGraph V) (f : V → ℕ) (u v : V)
    (w : G.neighborSet v) :
    (.inl ⟨v, w⟩ : TutteFactorVert G f) ∈ tuttePartS G f u ↔ v = u := by
  simp only [tuttePartS, Set.mem_ofPred_eq, Sum.inl.injEq, Sigma.mk.injEq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ by subst h; exact ⟨w, rfl, HEq.rfl⟩⟩

/-- No right-summand vertex `.inr ⟨v, j⟩` lies in `tuttePartS G f u`. -/
@[simp]
theorem inr_notMem_tuttePartS (G : SimpleGraph V) (f : V → ℕ) (u v : V)
    (j : Fin ((G.neighborSet v).ncard - f v)) :
    (.inr ⟨v, j⟩ : TutteFactorVert G f) ∉ tuttePartS G f u := by simp [tuttePartS]

/-- Membership of `.inr ⟨v, j⟩` in `tuttePartT G f u`. -/
@[simp, grind =]
theorem inr_mem_tuttePartT_iff (G : SimpleGraph V) (f : V → ℕ) (u v : V)
    (j : Fin ((G.neighborSet v).ncard - f v)) :
    (.inr ⟨v, j⟩ : TutteFactorVert G f) ∈ tuttePartT G f u ↔ v = u := by
  simp only [tuttePartT, Set.mem_ofPred_eq, Sum.inr.injEq, Sigma.mk.injEq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ by subst h; exact ⟨j, rfl, HEq.rfl⟩⟩

/-- No left-summand vertex `.inl ⟨v, w⟩` lies in `tuttePartT G f u`. -/
@[simp]
theorem inl_notMem_tuttePartT (G : SimpleGraph V) (f : V → ℕ) (u v : V)
    (w : G.neighborSet v) :
    (.inl ⟨v, w⟩ : TutteFactorVert G f) ∉ tuttePartT G f u := by simp [tuttePartT]

/-- `tuttePartS G f u` and `tuttePartT G f v` are always disjoint. -/
theorem disjoint_tuttePartS_tuttePartT (G : SimpleGraph V) (f : V → ℕ) (u v : V) :
    Disjoint (tuttePartS G f u) (tuttePartT G f v) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.symm.trans h2

/-- Distinct vertices have disjoint `tuttePartS` fibers. -/
theorem disjoint_tuttePartS_of_ne (G : SimpleGraph V) (f : V → ℕ) {u v : V} (huv : u ≠ v) :
    Disjoint (tuttePartS G f u) (tuttePartS G f v) :=
  Set.disjoint_left.mpr fun _ ⟨w, h1⟩ h ↦ huv ((inl_mem_tuttePartS_iff G f v u w).mp (h1 ▸ h))

/-- Distinct vertices have disjoint `tuttePartT` fibers. -/
theorem disjoint_tuttePartT_of_ne (G : SimpleGraph V) (f : V → ℕ) {u v : V} (huv : u ≠ v) :
    Disjoint (tuttePartT G f u) (tuttePartT G f v) :=
  Set.disjoint_left.mpr fun _ ⟨j, h1⟩ h ↦ huv ((inr_mem_tuttePartT_iff G f v u j).mp (h1 ▸ h))

/-- Cardinality of `tuttePartS G f u` equals `(G.neighborSet u).ncard`. -/
theorem ncard_tuttePartS [Finite V] (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    (tuttePartS G f u).ncard = (G.neighborSet u).ncard := by
  have : Finite (G.neighborSet u) := Subtype.finite
  rw [show tuttePartS G f u = Set.range (fun w : G.neighborSet u ↦
        (.inl ⟨u, w⟩ : TutteFactorVert G f)) from by ext x; simp [tuttePartS, eq_comm],
    Set.ncard_range_of_injective, Nat.card_coe_set_eq]
  exact fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

/-- Cardinality of `tuttePartT G f u` equals `(G.neighborSet u).ncard - f u`. -/
theorem ncard_tuttePartT (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    (tuttePartT G f u).ncard = (G.neighborSet u).ncard - f u := by
  rw [show tuttePartT G f u = Set.range (fun j : Fin ((G.neighborSet u).ncard - f u) ↦
        (.inr ⟨u, j⟩ : TutteFactorVert G f)) from by ext x; simp [tuttePartT, eq_comm],
    Set.ncard_range_of_injective, Nat.card_fin]
  exact fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

/-- The uncoloured Tutte blowup graph $G_f$ associated with `G` and `f : V → ℕ`. Within each
vertex `u`, `S_u` and `T_u` form a complete bipartite graph; across edges `uv ∈ E(G)`, `u_v` is
adjacent to `v_u`. -/
def tutteFactorGraph (G : SimpleGraph V) (f : V → ℕ) :
    SimpleGraph (TutteFactorVert G f) where
  Adj
    | .inl p, .inl q => p.1 = q.2.1 ∧ p.2.1 = q.1
    | .inl p, .inr q => p.1 = q.1
    | .inr p, .inl q => p.1 = q.1
    | .inr _, .inr _ => False
  symm.symm := by
    rintro (p | p) (q | q) h
    exacts [⟨h.2.symm, h.1.symm⟩, h.symm, h.symm, h.elim]
  loopless.irrefl := by
    rintro (p | p) h
    · have hadj : G.Adj p.1 p.2.1 := p.2.2; rw [h.2] at hadj; exact G.loopless.irrefl p.1 hadj
    · exact h

/-- Adjacency between two `S`-vertices in `tutteFactorGraph G f`. -/
@[simp, grind =]
theorem tutteFactorGraph_adj_inl_inl (G : SimpleGraph V) (f : V → ℕ)
    (p q : Σ u : V, G.neighborSet u) :
    (tutteFactorGraph G f).Adj (.inl p) (.inl q) ↔ p.1 = q.2.1 ∧ p.2.1 = q.1 := Iff.rfl

/-- Adjacency between an `S`-vertex and a `T`-vertex in `tutteFactorGraph G f`. -/
@[simp, grind =]
theorem tutteFactorGraph_adj_inl_inr (G : SimpleGraph V) (f : V → ℕ)
    (p : Σ u : V, G.neighborSet u) (q : Σ u : V, Fin ((G.neighborSet u).ncard - f u)) :
    (tutteFactorGraph G f).Adj (.inl p) (.inr q) ↔ p.1 = q.1 := Iff.rfl

/-- Adjacency between a `T`-vertex and an `S`-vertex in `tutteFactorGraph G f`. -/
@[simp, grind =]
theorem tutteFactorGraph_adj_inr_inl (G : SimpleGraph V) (f : V → ℕ)
    (p : Σ u : V, Fin ((G.neighborSet u).ncard - f u)) (q : Σ u : V, G.neighborSet u) :
    (tutteFactorGraph G f).Adj (.inr p) (.inl q) ↔ p.1 = q.1 := Iff.rfl

/-- No two `T`-vertices are adjacent in `tutteFactorGraph G f`. -/
@[simp]
theorem tutteFactorGraph_adj_inr_inr (G : SimpleGraph V) (f : V → ℕ)
    (p q : Σ u : V, Fin ((G.neighborSet u).ncard - f u)) :
    ¬ (tutteFactorGraph G f).Adj (.inr p) (.inr q) := not_false

/-- The blowup vertex subset $X_{S,T} = (\bigcup_{u \in S} S_u) \cup (\bigcup_{u \in T} T_u)$ in
$V(G_f)$. -/
def tutteBlowupSet (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) :
    Set (TutteFactorVert G f) :=
  (⋃ u ∈ S, tuttePartS G f u) ∪ (⋃ u ∈ T, tuttePartT G f u)

/-- Definitional expansion of `tutteBlowupSet`. -/
theorem tutteBlowupSet_def (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) :
    tutteBlowupSet G f S T =
      (⋃ u ∈ S, tuttePartS G f u) ∪ (⋃ u ∈ T, tuttePartT G f u) := by rw [tutteBlowupSet]

/-- Characterization of `.inl ⟨u, w⟩ ∈ tutteBlowupSet G f S T`. -/
@[simp]
theorem inl_mem_tutteBlowupSet_iff (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V)
    (u : V) (w : G.neighborSet u) :
    (.inl ⟨u, w⟩ : TutteFactorVert G f) ∈ tutteBlowupSet G f S T ↔ u ∈ S := by
  simp [tutteBlowupSet_def]

/-- Characterization of `.inr ⟨u, j⟩ ∈ tutteBlowupSet G f S T`. -/
@[simp]
theorem inr_mem_tutteBlowupSet_iff (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V)
    (u : V) (j : Fin ((G.neighborSet u).ncard - f u)) :
    (.inr ⟨u, j⟩ : TutteFactorVert G f) ∈ tutteBlowupSet G f S T ↔ u ∈ T := by
  simp [tutteBlowupSet_def]

/-- Exact cardinality of $X_{S,T} \subseteq V(G_f)$:
$|X_{S,T}| = \sum_{u \in S} d_G(u) + \sum_{u \in T} (d_G(u) - f(u))$. -/
theorem ncard_tutteBlowupSet [Finite V] (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) :
    (tutteBlowupSet G f S T).ncard =
      ∑ u ∈ S, (G.neighborSet u).ncard + ∑ u ∈ T, ((G.neighborSet u).ncard - f u) := by
  have : Finite (TutteFactorVert G f) := finite_tutteFactorVert G f
  have hdisjST : Disjoint (⋃ u ∈ S, tuttePartS G f u) (⋃ u ∈ T, tuttePartT G f u) :=
    Set.disjoint_left.mpr fun _ hS hT ↦ by
      obtain ⟨u, _, hu⟩ := Set.mem_iUnion₂.mp hS; obtain ⟨v, _, hv⟩ := Set.mem_iUnion₂.mp hT
      exact (disjoint_tuttePartS_tuttePartT G f u v).notMem_of_mem_left hu hv
  have hS_eq : (⋃ u ∈ S, tuttePartS G f u) = ⋃ u : S, tuttePartS G f u.1 := by ext x; simp
  have hT_eq : (⋃ u ∈ T, tuttePartT G f u) = ⋃ u : T, tuttePartT G f u.1 := by ext x; simp
  rw [tutteBlowupSet_def, Set.ncard_union_eq hdisjST (Set.toFinite _) (Set.toFinite _),
    hS_eq, hT_eq, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _)
      (fun _ _ hne ↦ disjoint_tuttePartS_of_ne G f (fun h ↦ hne (Subtype.ext h))),
    Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _)
      (fun _ _ hne ↦ disjoint_tuttePartT_of_ne G f (fun h ↦ hne (Subtype.ext h))),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_coe_sort S (fun u ↦ (tuttePartS G f u).ncard),
    Finset.sum_coe_sort T (fun u ↦ (tuttePartT G f u).ncard)]
  congr 1
  · exact Finset.sum_congr rfl fun u _ ↦ ncard_tuttePartS G f u
  · exact Finset.sum_congr rfl fun u _ ↦ ncard_tuttePartT G f u

end TutteBlowup

/-! ### Section 2: Proper Edge-Colourings and Isomorphism $G_f \simeq_g G_f^c$ -/

section ProperIsomorphism

variable {V κ : Type*}

/-- Canonical rainbow (hence proper) edge-colouring assigning each edge of `G` to itself. -/
def canonicalProperColoring (G : SimpleGraph V) : G.EdgeLabeling G.edgeSet := id

/-- `canonicalProperColoring G` is a proper edge-colouring of `G`. -/
theorem isProperEdgeColoring_canonicalProperColoring (G : SimpleGraph V) :
    G.IsProperEdgeColoring (canonicalProperColoring G) := fun _ _ hadj hceq ↦
  (SimpleGraph.lineGraph_adj_iff_exists.mp hadj).1 hceq

/-- Under any proper edge-colouring `c` of `G`, `IsProperlyColoredFFactor G c f F` coincides with
`IsFFactor G f F`. -/
theorem isProperlyColoredFFactor_iff_isFFactor_of_isProperEdgeColoring {G F : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) {f : V → ℕ} :
    IsProperlyColoredFFactor G c f F ↔ IsFFactor G f F :=
  ⟨fun h ↦ h.1, fun hF ↦ ⟨hF, fun v w₁ w₂ _ _ hg₁ hg₂ heq ↦
    (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc) v w₁ w₂ hg₁ hg₂ heq⟩⟩

/-- Under any proper edge-colouring `c` of `G`, `HasProperlyColoredFFactor G c f` coincides with
`HasFFactor G f`. -/
theorem hasProperlyColoredFFactor_iff_hasFFactor_of_isProperEdgeColoring {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) {f : V → ℕ} :
    HasProperlyColoredFFactor G c f ↔ HasFFactor G f :=
  exists_congr fun _ ↦ isProperlyColoredFFactor_iff_isFFactor_of_isProperEdgeColoring hc

/-- Under a proper edge-colouring `c` of `G`, sending `w ∈ N_G(u)` to `c(uw)` defines a bijection
`G.neighborSet u ≃ colorNeighborhood G c u`. -/
noncomputable def neighborEquivColorNeighborhood {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) (u : V) :
    G.neighborSet u ≃ colorNeighborhood G c u :=
  Equiv.ofBijective
    (fun w ↦ ⟨c ⟨s(u, w.1), w.2⟩, mem_colorNeighborhood_iff.mpr ⟨w.1, w.2, rfl⟩⟩)
    ⟨fun w₁ w₂ heq ↦ Subtype.ext <|
       (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc) u w₁.1 w₂.1 w₁.2 w₂.2
         (congrArg Subtype.val heq),
     fun i ↦ let ⟨w, hw, hcw⟩ := mem_colorNeighborhood_iff.mp i.2; ⟨⟨w, hw⟩, Subtype.ext hcw⟩⟩

/-- Evaluation of `neighborEquivColorNeighborhood` on a neighbour `w`. -/
@[simp]
theorem neighborEquivColorNeighborhood_apply_coe {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) (u : V) (w : G.neighborSet u) :
    (neighborEquivColorNeighborhood hc u w).1 = c ⟨s(u, w.1), w.2⟩ := by
  rw [neighborEquivColorNeighborhood]; rfl

/-- For any proper edge-colouring `c`, `colorDegree G c u = (G.neighborSet u).ncard`. -/
theorem colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (u : V) :
    colorDegree G c u = (G.neighborSet u).ncard := by
  rw [colorDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (neighborEquivColorNeighborhood hc u)).symm

/-- For a locally finite graph with a proper edge-colouring `c`, `colorDegree G c u = G.degree u`.
-/
theorem colorDegree_eq_degree_of_isProperEdgeColoring {G : SimpleGraph V} [G.LocallyFinite]
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (u : V) :
    colorDegree G c u = G.degree u := by
  rw [colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc u, G.ncard_neighborSet]

/-- Graph isomorphism $G_f \simeq_g G_f^c$ induced by a proper edge-colouring `c` of `G`. -/
noncomputable def tutteFactorGraphIsoColorFactorGraph {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ) :
    tutteFactorGraph G f ≃g colorFactorGraph G c f where
  toEquiv := Equiv.sumCongr
    (Equiv.sigmaCongrRight fun u ↦ neighborEquivColorNeighborhood hc u)
    (Equiv.sigmaCongrRight fun u ↦
      finCongr (congrArg (· - f u)
        (colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc u).symm))
  map_rel_iff' := by
    rintro (⟨u, w⟩ | ⟨u, j⟩) (⟨v, z⟩ | ⟨v, k⟩)
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaCongrRight_apply,
        colorFactorGraph_adj_inl_inl, neighborEquivColorNeighborhood_apply_coe,
        tutteFactorGraph_adj_inl_inl]
      constructor
      · rintro ⟨huv, hcol, hce⟩
        have hvw : v = w.1 :=
          (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc) u v w.1 huv w.2 hce
        have hsym : (⟨s(v, u), huv.symm⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ := Subtype.ext Sym2.eq_swap
        exact ⟨(SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc) v u z.1 huv.symm z.2
          (by rw [hsym, hce, hcol]), hvw.symm⟩
      · rintro ⟨huz, hwv⟩; subst hwv
        exact ⟨w.2, congrArg c (Subtype.ext (by dsimp; rw [← huz, Sym2.eq_swap])), rfl⟩
    · simp [tutteFactorGraph_adj_inl_inr, colorFactorGraph_adj_inl_inr]
    · simp [tutteFactorGraph_adj_inr_inl, colorFactorGraph_adj_inr_inl]
    · simp

/-- Image of `.inl p` under `tutteFactorGraphIsoColorFactorGraph`. -/
@[simp]
theorem tutteFactorGraphIsoColorFactorGraph_apply_inl {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ)
    (p : Σ u : V, G.neighborSet u) :
    tutteFactorGraphIsoColorFactorGraph hc f (.inl p) =
      .inl ⟨p.1, neighborEquivColorNeighborhood hc p.1 p.2⟩ := by
  rw [tutteFactorGraphIsoColorFactorGraph]; rfl

/-- Image of `.inr p` under `tutteFactorGraphIsoColorFactorGraph`. -/
@[simp]
theorem tutteFactorGraphIsoColorFactorGraph_apply_inr {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ)
    (p : Σ u : V, Fin ((G.neighborSet u).ncard - f u)) :
    tutteFactorGraphIsoColorFactorGraph hc f (.inr p) =
      .inr ⟨p.1, finCongr (congrArg (· - f p.1)
        (colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc p.1).symm) p.2⟩ := by
  rw [tutteFactorGraphIsoColorFactorGraph]; rfl

/-- Image of `.inl p` under `(tutteFactorGraphIsoColorFactorGraph hc f).symm`. -/
@[simp]
theorem tutteFactorGraphIsoColorFactorGraph_symm_apply_inl {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ)
    (p : Σ u : V, colorNeighborhood G c u) :
    (tutteFactorGraphIsoColorFactorGraph hc f).symm (.inl p) =
      .inl ⟨p.1, (neighborEquivColorNeighborhood hc p.1).symm p.2⟩ := by
  rw [tutteFactorGraphIsoColorFactorGraph]; rfl

/-- Image of `.inr p` under `(tutteFactorGraphIsoColorFactorGraph hc f).symm`. -/
@[simp]
theorem tutteFactorGraphIsoColorFactorGraph_symm_apply_inr {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ)
    (p : Σ u : V, Fin (colorDegree G c u - f u)) :
    (tutteFactorGraphIsoColorFactorGraph hc f).symm (.inr p) =
      .inr ⟨p.1, finCongr (congrArg (· - f p.1)
        (colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc p.1)) p.2⟩ := by
  rw [tutteFactorGraphIsoColorFactorGraph]; rfl

/-- `tutteFactorGraphIsoColorFactorGraph` maps `tuttePartS G f u` onto `partS G c f u`. -/
theorem image_tuttePartS {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) (f : V → ℕ) (u : V) :
    tutteFactorGraphIsoColorFactorGraph hc f '' tuttePartS G f u = partS G c f u := by
  ext (⟨v, i⟩ | ⟨v, j⟩)
  · simp only [Set.mem_image]; constructor
    · rintro ⟨x, hx, hxe⟩
      have hsym := congrArg (tutteFactorGraphIsoColorFactorGraph hc f).symm hxe
      rw [RelIso.symm_apply_apply] at hsym; rw [tuttePartS] at hx; obtain ⟨_, rfl⟩ := hx
      simp only [tutteFactorGraphIsoColorFactorGraph_symm_apply_inl,
        Sum.inl.injEq, Sigma.mk.injEq] at hsym
      obtain rfl := hsym.1; exact ⟨i, rfl⟩
    · rintro ⟨_, h⟩; obtain rfl := (Sigma.mk.inj (Sum.inl.inj h)).1
      exact ⟨.inl ⟨v, (neighborEquivColorNeighborhood hc v).symm i⟩,
        by rw [tuttePartS]; exact ⟨_, rfl⟩, by simp⟩
  · simp only [Set.mem_image, inr_notMem_partS, iff_false, not_exists, not_and]
    rintro x hx hxe; rw [tuttePartS] at hx; obtain ⟨_, rfl⟩ := hx; simp at hxe

/-- `tutteFactorGraphIsoColorFactorGraph` maps `tuttePartT G f u` onto `partT G c f u`. -/
theorem image_tuttePartT {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) (f : V → ℕ) (u : V) :
    tutteFactorGraphIsoColorFactorGraph hc f '' tuttePartT G f u = partT G c f u := by
  ext (⟨v, i⟩ | ⟨v, j⟩)
  · simp only [Set.mem_image, inl_notMem_partT, iff_false, not_exists, not_and]
    rintro x hx hxe; rw [tuttePartT] at hx; obtain ⟨_, rfl⟩ := hx; simp at hxe
  · simp only [Set.mem_image]; constructor
    · rintro ⟨x, hx, hxe⟩
      have hsym := congrArg (tutteFactorGraphIsoColorFactorGraph hc f).symm hxe
      rw [RelIso.symm_apply_apply] at hsym; rw [tuttePartT] at hx; obtain ⟨_, rfl⟩ := hx
      simp only [tutteFactorGraphIsoColorFactorGraph_symm_apply_inr,
        Sum.inr.injEq, Sigma.mk.injEq] at hsym
      obtain rfl := hsym.1; exact ⟨j, rfl⟩
    · rintro ⟨_, h⟩; obtain rfl := (Sigma.mk.inj (Sum.inr.inj h)).1
      have hd := congrArg (· - f v) (colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc v)
      exact ⟨.inr ⟨v, finCongr hd j⟩, by rw [tuttePartT]; exact ⟨_, rfl⟩, by simp⟩

/-- Image of `tutteBlowupSet G f S T` under `tutteFactorGraphIsoColorFactorGraph`. -/
theorem image_tutteBlowupSet {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) (f : V → ℕ) (S T : Finset V) :
    tutteFactorGraphIsoColorFactorGraph hc f '' tutteBlowupSet G f S T =
      (⋃ u ∈ S, partS G c f u) ∪ (⋃ u ∈ T, partT G c f u) := by
  rw [tutteBlowupSet_def, Set.image_union, Set.image_iUnion₂, Set.image_iUnion₂]
  simp_rw [image_tuttePartS, image_tuttePartT]

private lemma iso_oddCompCount_image {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (X : Set W₁) : oddCompCount H₂ (e '' X) = oddCompCount H₁ X := by
  let delEquiv : ((⊤ : H₁.Subgraph).deleteVerts X).verts ≃
      ((⊤ : H₂.Subgraph).deleteVerts (e '' X)).verts :=
    { toFun := fun v ↦ mkDelVert H₂ (e '' X) (w := e v.1) fun ⟨_, hwX, hwe⟩ ↦
        delVert_notMem v (e.toEquiv.injective hwe ▸ hwX)
      invFun := fun v ↦ mkDelVert H₁ X (w := e.symm v.1) fun hvX ↦
        delVert_notMem v ⟨e.symm v.1, hvX, e.apply_symm_apply v.1⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  let delIso : delGraph H₁ X ≃g delGraph H₂ (e '' X) :=
    { toEquiv := delEquiv
      map_rel_iff' := by
        intro a b; rw [delGraph_adj, delGraph_adj]; dsimp only [delEquiv, Equiv.coe_fn_mk]
        rw [mkDelVert_val, mkDelVert_val, e.map_rel_iff] }
  have hsupp : ∀ C : (delGraph H₁ X).ConnectedComponent,
      (delIso.connectedComponentEquiv C).supp = delIso '' C.supp := by
    intro C; ext w
    simp only [Iso.connectedComponentEquiv_apply, ConnectedComponent.mem_supp_iff, Set.mem_image]
    constructor
    · intro hw; obtain ⟨u, huC⟩ := C.nonempty_supp
      have hu := (ConnectedComponent.mem_supp_iff C u).mp huC
      have hr : (delGraph H₂ (e '' X)).Reachable (delIso u) w := by
        rw [← hu, ConnectedComponent.map_mk, ConnectedComponent.eq] at hw; exact hw.symm
      refine ⟨delIso.symm w, ?_, delIso.apply_symm_apply w⟩
      have hr' : (delGraph H₁ X).Reachable (delIso.symm (delIso u)) (delIso.symm w) :=
        hr.map delIso.symm.toHom
      rw [delIso.symm_apply_apply] at hr'
      rw [← hu, ConnectedComponent.eq]; exact hr'.symm
    · rintro ⟨u, huC, rfl⟩
      rw [← (ConnectedComponent.mem_supp_iff C u).mp huC, ConnectedComponent.map_mk]; rfl
  let compEquiv : (delGraph H₁ X).oddComponents ≃ (delGraph H₂ (e '' X)).oddComponents :=
    { toFun := fun C ↦ ⟨delIso.connectedComponentEquiv C.1, by
        change Odd (delIso.connectedComponentEquiv C.1).supp.ncard
        rw [hsupp, Set.ncard_image_of_injective _ delIso.injective]; exact C.2⟩
      invFun := fun C ↦ ⟨delIso.connectedComponentEquiv.symm C.1, by
        have heq := congrArg (·.supp) (delIso.connectedComponentEquiv.apply_symm_apply C.1)
        have hC : Odd C.1.supp.ncard := C.2
        change Odd (delIso.connectedComponentEquiv.symm C.1).supp.ncard
        rwa [← heq, hsupp, Set.ncard_image_of_injective _ delIso.injective] at hC⟩
      left_inv := fun C ↦ Subtype.ext (delIso.connectedComponentEquiv.symm_apply_apply C.1)
      right_inv := fun C ↦ Subtype.ext (delIso.connectedComponentEquiv.apply_symm_apply C.1) }
  rw [oddCompCount_def, oddCompCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr compEquiv).symm

private lemma iso_isPerfectMatching_mp {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    (∃ M : H₁.Subgraph, M.IsPerfectMatching) → ∃ M : H₂.Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hmatch, hspan⟩
  refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hmatch, ?_⟩
  rw [Subgraph.isSpanning_iff, Subgraph.map_verts, Subgraph.isSpanning_iff.mp hspan]
  ext w; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
  exact ⟨e.symm w, e.apply_symm_apply w⟩

/-- Equivalence between `HasFFactor G f` and the feasibility condition together with a `1`-factor
(`IsPerfectMatching`) in the uncoloured Tutte blowup $G_f$ (`main.tex:206-207`). -/
theorem hasFFactor_iff_exists_isPerfectMatching [Finite V] (G : SimpleGraph V) (f : V → ℕ) :
    HasFFactor G f ↔
      (∀ u, f u ≤ (G.neighborSet u).ncard) ∧
        ∃ M : (tutteFactorGraph G f).Subgraph, M.IsPerfectMatching := by
  have hc := isProperEdgeColoring_canonicalProperColoring G
  rw [← hasProperlyColoredFFactor_iff_hasFFactor_of_isProperEdgeColoring hc,
    hasProperlyColoredFFactor_iff_exists_isPerfectMatching]
  let e := (tutteFactorGraphIsoColorFactorGraph hc f).symm
  refine and_congr (forall_congr' fun u ↦ by
      rw [colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc u])
    ⟨iso_isPerfectMatching_mp e, iso_isPerfectMatching_mp e.symm⟩

end ProperIsomorphism

/-! ### Section 3: Conditions `(C1)`/`(C2)`, Lemma 2, Theorem 2, and Theorem B -/

section TutteEquivalence

variable {V κ : Type*}

/-- Tutte's blowup condition `(C1)`: `f u ≤ d_G(u)` for every vertex `u`, and for every pair of
disjoint vertex subsets `S, T`, $\mathrm{odd}(G_f - X_{S,T}) \le |X_{S,T}|$. -/
def SatisfiesTutteC1 (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ u, f u ≤ (G.neighborSet u).ncard) ∧
    ∀ S T : Finset V, Disjoint S T →
      oddCompCount (tutteFactorGraph G f) (tutteBlowupSet G f S T) ≤
        (tutteBlowupSet G f S T).ncard

/-- Definitional unfolding of `SatisfiesTutteC1`. -/
theorem satisfiesTutteC1_def (G : SimpleGraph V) (f : V → ℕ) :
    SatisfiesTutteC1 G f = ((∀ u, f u ≤ (G.neighborSet u).ncard) ∧
      ∀ S T : Finset V, Disjoint S T →
        oddCompCount (tutteFactorGraph G f) (tutteBlowupSet G f S T) ≤
          (tutteBlowupSet G f S T).ncard) := by rw [SatisfiesTutteC1]

/-- Characterization of `SatisfiesTutteC1`. -/
@[simp, grind =]
theorem satisfiesTutteC1_iff {G : SimpleGraph V} {f : V → ℕ} :
    SatisfiesTutteC1 G f ↔ (∀ u, f u ≤ (G.neighborSet u).ncard) ∧
      ∀ S T : Finset V, Disjoint S T →
        oddCompCount (tutteFactorGraph G f) (tutteBlowupSet G f S T) ≤
          (tutteBlowupSet G f S T).ncard := by rw [SatisfiesTutteC1]

/-- The palette-system condition `(C2)`: `f u ≤ d^c(u)` for every vertex `u`, and every palette
system `𝒮` satisfies $\mathrm{odd}(G_f^c - X_{\mathcal{S}}) \le |X_{\mathcal{S}}|$. -/
def SatisfiesColorC2 [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) : Prop :=
  (∀ u, f u ≤ colorDegree G c u) ∧
    ∀ 𝒮 : PaletteSystem G c f,
      oddCompCount (colorFactorGraph G c f) 𝒮.toSet ≤ 𝒮.toSet.ncard

/-- Definitional unfolding of `SatisfiesColorC2`. -/
theorem satisfiesColorC2_def [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    SatisfiesColorC2 G c f = ((∀ u, f u ≤ colorDegree G c u) ∧
      ∀ 𝒮 : PaletteSystem G c f,
        oddCompCount (colorFactorGraph G c f) 𝒮.toSet ≤ 𝒮.toSet.ncard) := by rw [SatisfiesColorC2]

/-- Characterization of `SatisfiesColorC2`. -/
@[simp, grind =]
theorem satisfiesColorC2_iff [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ} {f : V → ℕ} :
    SatisfiesColorC2 G c f ↔ (∀ u, f u ≤ colorDegree G c u) ∧
      ∀ 𝒮 : PaletteSystem G c f,
        oddCompCount (colorFactorGraph G c f) 𝒮.toSet ≤ 𝒮.toSet.ncard := by rw [SatisfiesColorC2]

/-- Equivalence of `SatisfiesColorC2` with non-existence of palette-system Tutte violators. -/
theorem satisfiesColorC2_iff_not_isTutteViolator [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} :
    SatisfiesColorC2 G c f ↔
      (∀ u, f u ≤ colorDegree G c u) ∧
        ∀ 𝒮 : PaletteSystem G c f, ¬ (colorFactorGraph G c f).IsTutteViolator 𝒮.toSet := by
  simp_rw [satisfiesColorC2_iff, isTutteViolator_iff_ncard_lt_oddCompCount, not_lt]

private lemma oddCompCount_union_partT_le [Finite V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (Y : Set (ColorFactorVert G c f)) (T : Finset V)
    (hYT : ∀ v ∈ T, Disjoint Y (partT G c f v)) (hYS : ∀ v ∈ T, Disjoint Y (partS G c f v))
    (hf1 : ∀ v ∈ T, f v ≤ 1) (hfle : ∀ v ∈ T, f v ≤ colorDegree G c v) :
    oddCompCount (colorFactorGraph G c f) (Y ∪ ⋃ v ∈ T, partT G c f v) ≤
      oddCompCount (colorFactorGraph G c f) Y + ∑ v ∈ T, (partT G c f v).ncard := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  induction T using Finset.induction with
  | empty => simp
  | @insert v T' hvT' ih =>
    have hv_mem := Finset.mem_insert_self v T'
    have ih' := ih (fun w hw ↦ hYT w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hYS w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hf1 w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hfle w (Finset.mem_insert_of_mem hw))
    let X₁ : Set (ColorFactorVert G c f) := Y ∪ ⋃ w ∈ T', partT G c f w
    let X₂ : Set (ColorFactorVert G c f) := X₁ ∪ partT G c f v
    rw [Finset.set_biUnion_insert, Set.union_comm (partT G c f v), ← Set.union_assoc,
      Finset.sum_insert hvT']
    by_cases hTempty : partT G c f v = ∅
    · rw [show X₁ ∪ partT G c f v = X₁ from by rw [hTempty, Set.union_empty],
        hTempty, Set.ncard_empty, zero_add]; exact ih'
    · have hdisj_X₁_Tv : Disjoint X₁ (partT G c f v) :=
        Set.disjoint_union_left.mpr ⟨hYT v hv_mem, Set.disjoint_left.mpr fun _ hxU hxT ↦ by
          obtain ⟨w, hwT', hxw⟩ := Set.mem_iUnion₂.mp hxU
          exact (disjoint_partT_of_ne G c f
            (by rintro rfl; exact hvT' hwT')).notMem_of_mem_right hxw hxT⟩
      have hdiff_eq : X₂ \ X₁ = partT G c f v := by
        dsimp only [X₂]; rw [Set.union_sdiff_distrib, sdiff_self, Set.bot_eq_empty,
          Set.empty_union, hdisj_X₁_Tv.sdiff_eq_right]
      have hBne : (X₂ \ X₁).Nonempty := hdiff_eq ▸ Set.nonempty_iff_ne_empty.mpr hTempty
      have hTv_card : (partT G c f v).ncard = colorDegree G c v - f v := ncard_partT G c f v
      have hposT : 0 < colorDegree G c v - f v :=
        hTv_card ▸ (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr hTempty)
      have hAne : (partS G c f v).Nonempty :=
        (Set.ncard_pos (Set.toFinite _)).mp (by rw [ncard_partS]; omega)
      have hAX₂ : Disjoint (partS G c f v) X₂ :=
        Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
          ⟨(hYS v hv_mem).symm, Set.disjoint_left.mpr fun _ hxS hxU ↦ by
            obtain ⟨w, _, hxw⟩ := Set.mem_iUnion₂.mp hxU
            exact (disjoint_partS_partT G c f v w).notMem_of_mem_left hxS hxw⟩,
          disjoint_partS_partT G c f v v⟩
      have hBnbr : ∀ z ∈ X₂ \ X₁, ∀ w,
          (colorFactorGraph G c f).Adj z w → w ∈ X₂ ∨ w ∈ partS G c f v := fun z hz w hzw ↦ by
        rw [hdiff_eq] at hz; obtain ⟨j, rfl⟩ := hz
        rcases w with ⟨u, i⟩ | p
        · rw [colorFactorGraph_adj_inr_inl] at hzw; dsimp only at hzw; subst hzw
          exact Or.inr ⟨i, rfl⟩
        · exact ((colorFactorGraph_adj_inr_inr G c f ⟨v, j⟩ p) hzw).elim
      have hBA : ∀ z ∈ X₂ \ X₁, ∀ a ∈ partS G c f v, (colorFactorGraph G c f).Adj z a :=
        fun z hz a ha ↦ by
          rw [hdiff_eq] at hz; obtain ⟨j, rfl⟩ := hz; obtain ⟨i, rfl⟩ := ha
          exact (colorFactorGraph_adj_inr_inl G c f ⟨v, j⟩ ⟨v, i⟩).mpr rfl
      have hbridge := oddCompCount_bipartite_bridge (H := colorFactorGraph G c f)
        (X := X₂) (Y := X₁) (A := partS G c f v) Set.subset_union_left hAX₂ hBne hAne hBnbr hBA
      have hA_card : (partS G c f v).ncard = colorDegree G c v := ncard_partS G c f v
      have hfvle := hfle v hv_mem
      change oddCompCount (colorFactorGraph G c f) X₁ ≤ _ at ih'
      change oddCompCount (colorFactorGraph G c f) X₂ ≤ _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hf1 v hv_mem) with hf0 | hf1'
      · have h1 := hbridge.1; rw [hA_card] at h1; rw [hTv_card, hf0, Nat.sub_zero]; omega
      · have hodd : Odd ((X₂ \ X₁).ncard + (partS G c f v).ncard) := by
          rw [hdiff_eq, hTv_card, hA_card, hf1']; exact ⟨colorDegree G c v - 1, by omega⟩
        have h3 := hbridge.2.2 hodd; rw [hA_card] at h3; rw [hTv_card, hf1']; omega

private lemma oddCompCount_palette_step [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    (Y : Set (ColorFactorVert G c f)) (u : V) (huS : Disjoint Y (partS G c f u))
    (huCase : partT G c f u ⊆ Y ∨
      (Disjoint Y (partT G c f u) ∧ (partS G c f u \ 𝒮.toSet).Nonempty)) :
    let B : Set (ColorFactorVert G c f) := 𝒮.toSet ∩ partS G c f u
    oddCompCount (colorFactorGraph G c f) (Y ∪ B) ≤
      oddCompCount (colorFactorGraph G c f) Y + B.ncard := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  intro B
  have hYB : Disjoint Y B := huS.mono_right Set.inter_subset_right
  have hBsubS : B ⊆ partS G c f u := Set.inter_subset_right
  have hnbr_uniq : ∀ z ∈ B, ∀ w₁ w₂ : ColorFactorVert G c f,
      (colorFactorGraph G c f).Adj z w₁ → (colorFactorGraph G c f).Adj z w₂ →
      w₁ ∉ partT G c f u → w₂ ∉ partT G c f u → w₁ = w₂ := by
    intro z hz w₁ w₂ hw₁ hw₂ hw₁T hw₂T; obtain ⟨i, rfl⟩ := hBsubS hz
    rcases w₁ with ⟨v₁, j₁⟩ | ⟨v₁, j₁⟩
    · rcases w₂ with ⟨v₂, j₂⟩ | ⟨v₂, j₂⟩
      · obtain ⟨hadj₁, hcol₁, hc₁⟩ := (colorFactorGraph_adj_inl_inl G c f _ _).mp hw₁
        obtain ⟨hadj₂, hcol₂, hc₂⟩ := (colorFactorGraph_adj_inl_inl G c f _ _).mp hw₂
        have hv12 : v₁ = v₂ := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc)
          u v₁ v₂ hadj₁ hadj₂ (hc₁.trans hc₂.symm)
        subst hv12; cases Subtype.ext (hcol₁.symm.trans hcol₂); rfl
      · rw [colorFactorGraph_adj_inl_inr] at hw₂; dsimp only at hw₂
        have : v₂ = u := hw₂.symm; subst this; exact absurd ⟨j₂, rfl⟩ hw₂T
    · rw [colorFactorGraph_adj_inl_inr] at hw₁; dsimp only at hw₁
      have : v₁ = u := hw₁.symm; subst this; exact absurd ⟨j₁, rfl⟩ hw₁T
  by_cases hTY : partT G c f u ⊆ Y
  · let Bf : Finset (ColorFactorVert G c f) := (Set.toFinite B).toFinset
    have hBf_coe : (Bf : Set (ColorFactorVert G c f)) = B := Set.Finite.coe_toFinset _
    have hBind : (Bf : Set (ColorFactorVert G c f)).Pairwise
        fun x y ↦ ¬ (colorFactorGraph G c f).Adj x y := fun x hx y hy _ hadj ↦ by
      rw [hBf_coe] at hx hy; obtain ⟨_, rfl⟩ := hBsubS hx; obtain ⟨_, rfl⟩ := hBsubS hy
      exact G.loopless.irrefl u ((colorFactorGraph_adj_inl_inl G c f _ _).mp hadj).1
    have hBext : ∀ z ∈ Bf,
        ((colorFactorGraph G c f).neighborSet z \
          (Y ∪ (Bf : Set (ColorFactorVert G c f)))).Subsingleton :=
      fun z hz w₁ hw₁ w₂ hw₂ ↦ hnbr_uniq z (hBf_coe ▸ Finset.mem_coe.mpr hz) w₁ w₂
        hw₁.1 hw₂.1 (fun h ↦ hw₁.2 (Or.inl (hTY h))) (fun h ↦ hw₂.2 (Or.inl (hTY h)))
    have hstep := oddCompCount_sdiff_finset_le_add Y Bf (hBf_coe ▸ hYB.symm) hBind hBext
    rwa [hBf_coe, ← Set.ncard_coe_finset Bf, hBf_coe] at hstep
  · obtain ⟨hdisjT, hA_ne⟩ := huCase.resolve_left hTY
    have hTne : (partT G c f u).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hTY (h ▸ Set.empty_subset Y)
    let K₀ : Set (ColorFactorVert G c f) := (partS G c f u \ 𝒮.toSet) ∪ partT G c f u
    have hK₀disj : Disjoint K₀ (Y ∪ B) := by
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      refine ⟨⟨huS.symm.mono_left Set.sdiff_subset,
        Set.disjoint_left.mpr fun _ hxA hxB ↦ hxA.2 hxB.1⟩,
        hdisjT.symm, (disjoint_partS_partT G c f u u).symm.mono_right hBsubS⟩
    have hK₀conn : ∀ x (hx : x ∈ K₀) y (hy : y ∈ K₀),
        (delGraph (colorFactorGraph G c f) (Y ∪ B)).Reachable
          ⟨x, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj hx⟩⟩
          ⟨y, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj hy⟩⟩ := by
      obtain ⟨a₀, ha₀⟩ := hA_ne; obtain ⟨t₀, ht₀⟩ := hTne
      have hadj_AT : ∀ a (ha : a ∈ partS G c f u \ 𝒮.toSet) t (ht : t ∈ partT G c f u),
          (delGraph (colorFactorGraph G c f) (Y ∪ B)).Adj
            ⟨a, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj (Or.inl ha)⟩⟩
            ⟨t, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj (Or.inr ht)⟩⟩ :=
        fun a ha t ht ↦ by
          rw [delGraph_adj]; obtain ⟨i, rfl⟩ := ha.1; obtain ⟨j, rfl⟩ := ht
          exact (colorFactorGraph_adj_inl_inr G c f ⟨u, i⟩ ⟨u, j⟩).mpr rfl
      have hreach_t₀ : ∀ x (hx : x ∈ K₀),
          (delGraph (colorFactorGraph G c f) (Y ∪ B)).Reachable
            ⟨x, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj hx⟩⟩
            ⟨t₀, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj (Or.inr ht₀)⟩⟩ := by
        rintro x (hxA | hxT)
        · exact (hadj_AT x hxA t₀ ht₀).reachable
        · exact (hadj_AT a₀ ha₀ x hxT).symm.reachable.trans (hadj_AT a₀ ha₀ t₀ ht₀).reachable
      exact fun x hx y hy ↦ (hreach_t₀ x hx).trans (hreach_t₀ y hy).symm
    have hB_K₀ : ∀ z ∈ B, ∃ t ∈ K₀, (colorFactorGraph G c f).Adj z t := fun z hz ↦ by
      obtain ⟨t₀, ht₀⟩ := hTne; obtain ⟨i, rfl⟩ := hBsubS hz; obtain ⟨j, rfl⟩ := ht₀
      exact ⟨_, Or.inr ⟨j, rfl⟩, (colorFactorGraph_adj_inl_inr G c f ⟨u, i⟩ ⟨u, j⟩).mpr rfl⟩
    exact oddCompCount_hub_bridge hYB (hTne.mono Set.subset_union_right) hK₀disj hK₀conn hB_K₀
      fun z hz w₁ hw₁ w₂ hw₂ ↦ hnbr_uniq z hz w₁ w₂ hw₁.1 hw₂.1
        (fun h ↦ hw₁.2 (Or.inr (Or.inr h))) (fun h ↦ hw₂.2 (Or.inr (Or.inr h)))

private lemma oddCompCount_palette_union_le [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    (Tstar Sstar U : Finset V) (hUS : ∀ u ∈ U, u ∉ Sstar)
    (hUT : ∀ u ∈ U, u ∉ Tstar → ¬ partS G c f u ⊆ 𝒮.toSet)
    {X₀ : Set (ColorFactorVert G c f)}
    (hX₀ : X₀ = (⋃ u ∈ Sstar, partS G c f u) ∪ (⋃ u ∈ Tstar, partT G c f u)) :
    oddCompCount (colorFactorGraph G c f) (X₀ ∪ ⋃ u ∈ U, (𝒮.toSet ∩ partS G c f u)) ≤
      oddCompCount (colorFactorGraph G c f) X₀ +
        (⋃ u ∈ U, (𝒮.toSet ∩ partS G c f u)).ncard := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  let B (u : V) : Set (ColorFactorVert G c f) := 𝒮.toSet ∩ partS G c f u
  have hX₀_disj_S : ∀ {u}, u ∉ Sstar → Disjoint X₀ (partS G c f u) := fun {u} huS ↦ by
    rw [hX₀, Set.disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr fun _ hxS hx ↦ ?_, Set.disjoint_left.mpr fun _ hxT hx ↦ ?_⟩
    · obtain ⟨v, hvS, hxv⟩ := Set.mem_iUnion₂.mp hxS
      exact (disjoint_partS_of_ne G c f (by rintro rfl; exact huS hvS)).notMem_of_mem_left hxv hx
    · obtain ⟨v, _, hxv⟩ := Set.mem_iUnion₂.mp hxT
      exact (disjoint_partS_partT G c f u v).notMem_of_mem_right hxv hx
  have hX₀_disj_T : ∀ {u}, u ∉ Tstar → Disjoint X₀ (partT G c f u) := fun {u} huT ↦ by
    rw [hX₀, Set.disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr fun _ hxS hx ↦ ?_, Set.disjoint_left.mpr fun _ hxT hx ↦ ?_⟩
    · obtain ⟨v, _, hxv⟩ := Set.mem_iUnion₂.mp hxS
      exact (disjoint_partS_partT G c f v u).notMem_of_mem_left hxv hx
    · obtain ⟨v, hvT, hxv⟩ := Set.mem_iUnion₂.mp hxT
      exact (disjoint_partT_of_ne G c f (by rintro rfl; exact huT hvT)).notMem_of_mem_left hxv hx
  have hB_pair : ∀ u v : V, u ≠ v → Disjoint (B u) (B v) := fun u v huv ↦
    (disjoint_partS_of_ne G c f huv).mono Set.inter_subset_right Set.inter_subset_right
  induction U using Finset.induction with
  | empty => simp
  | @insert u U' huU' ih =>
    have ih' := ih (fun w hw ↦ hUS w (Finset.subset_insert u U' hw))
      (fun w hw ↦ hUT w (Finset.subset_insert u U' hw))
    have hu_mem := Finset.mem_insert_self u U'
    let Y : Set (ColorFactorVert G c f) := X₀ ∪ ⋃ w ∈ U', B w
    have hYB_union : X₀ ∪ ⋃ w ∈ insert u U', B w = Y ∪ B u := by
      rw [Finset.set_biUnion_insert, Set.union_comm (B u), ← Set.union_assoc]
    have huS_Y : Disjoint Y (partS G c f u) :=
      Set.disjoint_union_left.mpr ⟨hX₀_disj_S (hUS u hu_mem),
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
          obtain ⟨w, hwU', hxw⟩ := Set.mem_iUnion₂.mp hx1
          exact (disjoint_partS_of_ne G c f
            (by rintro rfl; exact huU' hwU')).notMem_of_mem_left hxw.2 hx2⟩
    have huCase : partT G c f u ⊆ Y ∨
        (Disjoint Y (partT G c f u) ∧ (partS G c f u \ 𝒮.toSet).Nonempty) := by
      by_cases huT : u ∈ Tstar
      · exact Or.inl fun _ hx ↦
          Or.inl (by rw [hX₀]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨u, huT, hx⟩))
      · refine Or.inr ⟨Set.disjoint_union_left.mpr ⟨hX₀_disj_T huT,
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ ?_⟩, Set.sdiff_nonempty.mpr (hUT u hu_mem huT)⟩
        obtain ⟨w, _, hxw⟩ := Set.mem_iUnion₂.mp hx1
        exact (disjoint_partS_partT G c f w u).notMem_of_mem_left hxw.2 hx2
    have hstep := oddCompCount_palette_step hc 𝒮 Y u huS_Y huCase
    have hBu_disj : Disjoint (B u) (⋃ w ∈ U', B w) := Set.disjoint_left.mpr fun _ hxu hxU ↦ by
      obtain ⟨w, hwU', hxw⟩ := Set.mem_iUnion₂.mp hxU
      exact (hB_pair u w (by rintro rfl; exact huU' hwU')).notMem_of_mem_left hxu hxw
    rw [hYB_union, Finset.set_biUnion_insert u U' B,
      Set.ncard_union_eq hBu_disj (Set.toFinite _) (Set.toFinite _)]
    change oddCompCount (colorFactorGraph G c f) (Y ∪ B u) ≤ _
    dsimp only [B, Y] at *; omega

private lemma satisfiesTutteC1_imp_satisfiesColorC2 [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ) :
    SatisfiesTutteC1 G f → SatisfiesColorC2 G c f := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  let e := tutteFactorGraphIsoColorFactorGraph hc f
  rintro ⟨hle, hC1⟩
  refine ⟨fun u ↦ ?_, fun 𝒮 ↦ ?_⟩
  · rw [colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc u]; exact hle u
  · let Tstar : Finset V := Finset.univ.filter fun u ↦ ∃ A, u ∈ 𝒮.TPart A
    let Sstar : Finset V := Finset.univ.filter fun u ↦ u ∉ Tstar ∧ partS G c f u ⊆ 𝒮.toSet
    let Rstar : Finset V := Finset.univ.filter fun u ↦
      u ∉ Sstar ∧ (u ∈ Tstar ∨ (partS G c f u ∩ 𝒮.toSet).Nonempty)
    have hST_disj : Disjoint Sstar Tstar := Finset.disjoint_left.mpr fun _ huS huT ↦
      (Finset.mem_filter.mp huS).2.1 huT
    let X₀ : Set (ColorFactorVert G c f) := e '' tutteBlowupSet G f Sstar Tstar
    have hX₀_eq : X₀ = (⋃ u ∈ Sstar, partS G c f u) ∪ (⋃ u ∈ Tstar, partT G c f u) :=
      image_tutteBlowupSet hc f Sstar Tstar
    have hX₀_odd : oddCompCount (colorFactorGraph G c f) X₀ ≤ X₀.ncard := by
      rw [show X₀ = e '' tutteBlowupSet G f Sstar Tstar from rfl,
        iso_oddCompCount_image e, Set.ncard_image_of_injective _ e.injective]
      exact hC1 Sstar Tstar hST_disj
    let B (u : V) : Set (ColorFactorVert G c f) := 𝒮.toSet ∩ partS G c f u
    have h𝒮_decomp : 𝒮.toSet = X₀ ∪ ⋃ u ∈ Rstar, B u := by
      ext (⟨u, i⟩ | ⟨u, j⟩)
      · simp only [Set.mem_union, Set.mem_iUnion, exists_prop, B, Set.mem_inter_iff]; constructor
        · intro hi𝒮; by_cases huS : u ∈ Sstar
          · exact Or.inl (hX₀_eq ▸ Or.inl (Set.mem_iUnion₂.mpr ⟨u, huS, ⟨i, rfl⟩⟩))
          · exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS,
              Or.inr ⟨.inl ⟨u, i⟩, ⟨i, rfl⟩, hi𝒮⟩⟩, hi𝒮, ⟨i, rfl⟩⟩
        · rintro (hx₀ | ⟨_, _, hv𝒮, _⟩)
          · rw [hX₀_eq] at hx₀; rcases hx₀ with hx1 | hx2
            · obtain ⟨v, hvS, hxv⟩ := Set.mem_iUnion₂.mp hx1; rw [inl_mem_partS_iff] at hxv
              subst hxv; exact (Finset.mem_filter.mp hvS).2.2 ⟨i, rfl⟩
            · obtain ⟨v, _, hxv⟩ := Set.mem_iUnion₂.mp hx2
              exact absurd hxv (inl_notMem_partT G c f v u i)
          · exact hv𝒮
      · simp only [Set.mem_union, Set.mem_iUnion, exists_prop, B, Set.mem_inter_iff,
          inr_notMem_partS, and_false, exists_false, or_false]
        rw [hX₀_eq]; constructor
        · intro hj𝒮; obtain ⟨A, huT⟩ := (PaletteSystem.inr_mem_toSet_iff 𝒮 u j).mp hj𝒮
          exact Or.inr (Set.mem_iUnion₂.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨A, huT⟩⟩, ⟨j, rfl⟩⟩)
        · rintro (hx1 | hx2)
          · obtain ⟨v, _, hxv⟩ := Set.mem_iUnion₂.mp hx1
            exact absurd hxv (inr_notMem_partS G c f v u j)
          · obtain ⟨v, hvT, hxv⟩ := Set.mem_iUnion₂.mp hx2; rw [inr_mem_partT_iff] at hxv
            subst hxv
            exact (PaletteSystem.inr_mem_toSet_iff 𝒮 u j).mpr (Finset.mem_filter.mp hvT).2
    have hX₀_disj_R : Disjoint X₀ (⋃ u ∈ Rstar, B u) := Set.disjoint_left.mpr fun _ hx₀ hxR ↦ by
      obtain ⟨u, huR, hxu⟩ := Set.mem_iUnion₂.mp hxR; rw [hX₀_eq] at hx₀
      rcases hx₀ with hxS | hxT
      · obtain ⟨v, hvS, hxv⟩ := Set.mem_iUnion₂.mp hxS
        exact (disjoint_partS_of_ne G c f
          (by rintro rfl; exact (Finset.mem_filter.mp huR).2.1 hvS)).notMem_of_mem_left hxv hxu.2
      · obtain ⟨v, _, hxv⟩ := Set.mem_iUnion₂.mp hxT
        exact (disjoint_partS_partT G c f u v).notMem_of_mem_right hxv hxu.2
    have hfinal := oddCompCount_palette_union_le hc 𝒮 Tstar Sstar Rstar
      (fun u huR ↦ (Finset.mem_filter.mp huR).2.1) (fun u huR huT hsub ↦
        (Finset.mem_filter.mp huR).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huT, hsub⟩))
      hX₀_eq
    dsimp only [B] at h𝒮_decomp hX₀_disj_R
    rw [h𝒮_decomp, Set.ncard_union_eq hX₀_disj_R (Set.toFinite _) (Set.toFinite _)]; omega

private lemma satisfiesColorC2_imp_satisfiesTutteC1 [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ) :
    SatisfiesColorC2 G c f → SatisfiesTutteC1 G f := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  let e := tutteFactorGraphIsoColorFactorGraph hc f
  rintro ⟨hle_c, hC2⟩
  refine ⟨fun u ↦ ?_, fun S T hST ↦ ?_⟩
  · rw [← colorDegree_eq_ncard_neighborSet_of_isProperEdgeColoring hc u]; exact hle_c u
  · rw [← iso_oddCompCount_image e (tutteBlowupSet G f S T),
      ← Set.ncard_image_of_injective (tutteBlowupSet G f S T) e.injective,
      image_tutteBlowupSet hc f S T]
    by_cases hf2 : 2 ≤ maxTarget f
    · have h0 : (∅ : Finset κ) ∈ cZero κ (maxTarget f) := by
        rw [mem_cZero_iff, Finset.card_empty]; exact hf2
      let 𝒮 : PaletteSystem G c f :=
        { S, TPart := fun A ↦ if A = ∅ then T else ∅, WPart := fun _ ↦ ∅,
          TPart_eq_empty_of_notMem := fun A hA ↦ by simp [show A ≠ ∅ from fun h ↦ hA (h ▸ h0)],
          WPart_eq_empty_of_notMem := fun _ _ ↦ rfl,
          pairwiseDisjoint_TPart := fun A _ B _ hAB ↦ by
            by_cases hA : A = ∅ <;> by_cases hB : B = ∅
            · exact absurd (hA.trans hB.symm) hAB
            all_goals simp [Function.onFun, hA, hB],
          pairwiseDisjoint_WPart := fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _,
          disjoint_S_TPart := fun A ↦ by by_cases hA : A = ∅ <;> simp [hA, hST],
          disjoint_S_WPart := fun _ ↦ Finset.disjoint_empty_right _,
          disjoint_TPart_WPart := fun _ _ ↦ Finset.disjoint_empty_right _ }
      have h𝒮_eq : 𝒮.toSet = (⋃ u ∈ S, partS G c f u) ∪ (⋃ u ∈ T, partT G c f u) := by
        ext (⟨u, i⟩ | ⟨u, j⟩)
        · simp only [Set.mem_union, Set.mem_iUnion, exists_prop, inl_mem_partS_iff,
            inl_notMem_partT, and_false, exists_false, or_false, PaletteSystem.inl_mem_toSet_iff]
          constructor
          · rintro (huS | ⟨A, huT, hiA⟩ | ⟨_, h, _⟩)
            · exact ⟨u, huS, rfl⟩
            · by_cases hA : A = ∅
              · subst hA; simp at hiA
              · simp [𝒮, hA] at huT
            · simp [𝒮] at h
          · rintro ⟨v, hvS, rfl⟩; exact Or.inl hvS
        · simp only [Set.mem_union, Set.mem_iUnion, exists_prop, inr_notMem_partS, and_false,
            exists_false, false_or, inr_mem_partT_iff, PaletteSystem.inr_mem_toSet_iff]
          constructor
          · rintro ⟨A, huT⟩; by_cases hA : A = ∅
            · exact ⟨u, by simpa [𝒮, hA] using huT, rfl⟩
            · simp [𝒮, hA] at huT
          · rintro ⟨v, hvT, rfl⟩; exact ⟨∅, by simp [𝒮, hvT]⟩
      rw [← h𝒮_eq]; exact hC2 𝒮
    · push Not at hf2
      let 𝒮₀ : PaletteSystem G c f :=
        { S, TPart := fun _ ↦ ∅, WPart := fun _ ↦ ∅,
          TPart_eq_empty_of_notMem := fun _ _ ↦ rfl, WPart_eq_empty_of_notMem := fun _ _ ↦ rfl,
          pairwiseDisjoint_TPart := fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _,
          pairwiseDisjoint_WPart := fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _,
          disjoint_S_TPart := fun _ ↦ Finset.disjoint_empty_right _,
          disjoint_S_WPart := fun _ ↦ Finset.disjoint_empty_right _,
          disjoint_TPart_WPart := fun _ _ ↦ Finset.disjoint_empty_left _ }
      have h𝒮₀_eq : 𝒮₀.toSet = ⋃ u ∈ S, partS G c f u := by
        ext (⟨u, i⟩ | ⟨u, j⟩) <;> simp [𝒮₀]
      have hYT : ∀ v ∈ T, Disjoint 𝒮₀.toSet (partT G c f v) := fun v _ ↦ by
        rw [h𝒮₀_eq, Set.disjoint_left]; intro _ hxS hxT
        obtain ⟨u, _, hxu⟩ := Set.mem_iUnion₂.mp hxS
        exact (disjoint_partS_partT G c f u v).notMem_of_mem_left hxu hxT
      have hYS : ∀ v ∈ T, Disjoint 𝒮₀.toSet (partS G c f v) := fun v hvT ↦ by
        rw [h𝒮₀_eq, Set.disjoint_left]; intro _ hxS hxSv
        obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp hxS
        exact (disjoint_partS_of_ne G c f
          (by rintro rfl; exact (Finset.disjoint_left.mp hST) huS hvT)).notMem_of_mem_left hxu hxSv
      have hstep := oddCompCount_union_partT_le 𝒮₀.toSet T hYT hYS
        (fun v _ ↦ by have := le_maxTarget f v; omega) (fun v _ ↦ hle_c v)
      have hC2₀ := hC2 𝒮₀
      have hdisj_UT : Disjoint 𝒮₀.toSet (⋃ v ∈ T, partT G c f v) :=
        Set.disjoint_left.mpr fun _ hx0 hxT ↦ by
          obtain ⟨v, hvT, hxv⟩ := Set.mem_iUnion₂.mp hxT
          exact (hYT v hvT).notMem_of_mem_left hx0 hxv
      have hT_eq : (⋃ v ∈ T, partT G c f v) = ⋃ v : T, partT G c f v.1 := by ext x; simp
      have hT_card : (⋃ v ∈ T, partT G c f v).ncard = ∑ v ∈ T, (partT G c f v).ncard := by
        rw [hT_eq, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _)
            (fun _ _ hne ↦ disjoint_partT_of_ne G c f (fun h ↦ hne (Subtype.ext h))),
          finsum_eq_sum_of_fintype, Finset.sum_coe_sort T (fun v ↦ (partT G c f v).ncard)]
      rw [← h𝒮₀_eq, Set.ncard_union_eq hdisj_UT (Set.toFinite _) (Set.toFinite _), hT_card]; omega

/-- **Lemma 2**: for any proper edge-colouring `c` of `G`, Tutte's blowup
condition `(C1)` holds for `(G, f)` if and only if the palette-system condition `(C2)` holds for
`(G, c, f)`. -/
theorem satisfiesTutteC1_iff_satisfiesColorC2 [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hc : G.IsProperEdgeColoring c) (f : V → ℕ) :
    SatisfiesTutteC1 G f ↔ SatisfiesColorC2 G c f :=
  ⟨satisfiesTutteC1_imp_satisfiesColorC2 hc f, satisfiesColorC2_imp_satisfiesTutteC1 hc f⟩

/-- **Theorem 2** (`main.tex:621-623`): given any proper edge-colouring `c` of `G`, Theorem 1
(`hasProperlyColoredFFactor_iff_forall_paletteSystem`) implies Tutte's $f$-factor theorem
(`HasFFactor G f ↔ SatisfiesTutteC1 G f`). -/
theorem tutte_fFactor_of_mainTheorem [Finite V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    (hc : G.IsProperEdgeColoring c) (f : V → ℕ) :
    HasFFactor G f ↔ SatisfiesTutteC1 G f := by
  have := Fintype.ofFinite V
  rw [← hasProperlyColoredFFactor_iff_hasFFactor_of_isProperEdgeColoring hc,
    hasProperlyColoredFFactor_iff_forall_paletteSystem,
    ← satisfiesColorC2_iff_not_isTutteViolator,
    ← satisfiesTutteC1_iff_satisfiesColorC2 hc]

/-- **Theorem B** (`\label{thm:tuttef}`, Tutte 1954): a finite simple graph `G` has an `f`-factor
if and only if `SatisfiesTutteC1 G f`. -/
theorem hasFFactor_iff_satisfiesTutteC1 [Finite V] (G : SimpleGraph V) (f : V → ℕ) :
    HasFFactor G f ↔ SatisfiesTutteC1 G f :=
  tutte_fFactor_of_mainTheorem (isProperEdgeColoring_canonicalProperColoring G) f

end TutteEquivalence

end Papers.arxiv_2311_09042
