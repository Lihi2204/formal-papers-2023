module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Local complementation, vertex-minors, and matchings

Core graph-theoretic definitions for Nathan Claudet, Mehdi Mhalla, and Simon Perdrix,
*Small $k$-pairable states* (`arXiv:2309.09956`, Sections 2, 4, and 5).

## Main definitions

* `Papers.arxiv_2309_09956.localComplement`: local complementation `G ⋆ u` at a vertex `u`.
* `Papers.arxiv_2309_09956.IsLCEquiv`: equivalence up to sequences of local complementations.
* `Papers.arxiv_2309_09956.IsVertexMinorOn`: `H` on `K ⊆ V` is a vertex-minor of `G`.
* `Papers.arxiv_2309_09956.IsVertexMinorUniversal`: `G` is `k`-vertex-minor universal
  (Definition 2, `main.tex:464-466`).
* `Papers.arxiv_2309_09956.IsMatchingGraph`,
  `Papers.arxiv_2309_09956.IsPerfectMatchingGraph`: matchings of size `k` and perfect matchings.

## Main results

* `Papers.arxiv_2309_09956.isVertexMinorOn_of_indepSet_toggles`: independent-set edge-toggling
  sufficient condition for vertex-minors (`main.tex:319, 560`).
* `Papers.arxiv_2309_09956.IsVertexMinorUniversal.mono`: downward monotonicity in `k`.
* `Papers.arxiv_2309_09956.exists_matching_covering_and_crossing`: matching existence lemma for
  Proposition `prop:upperbound` (`main.tex:240`).
* `Papers.arxiv_2309_09956.not_isVertexMinorUniversal_of_card_le_two` and
  `Papers.arxiv_2309_09956.isVertexMinorUniversal_k3_two`: minimality of `K₃` for
  2-vertex-minor universality (`main.tex:474, 522`).
-/

public section

namespace Papers.arxiv_2309_09956

open SimpleGraph Finset

section LocalComplement

variable {V : Type*}

/-- Local complementation `G ⋆ u` of a simple graph `G` at a vertex `u`: toggles all edges inside
the neighborhood of `u` (`main.tex:222`). -/
def localComplement (G : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ (G.Adj x y ↔ (G.Adj u x ∧ G.Adj u y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [G.adj_comm, and_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization of `localComplement G u`. -/
theorem localComplement_adj (G : SimpleGraph V) (u x y : V) :
    (localComplement G u).Adj x y ↔ x ≠ y ∧ ¬ (G.Adj x y ↔ (G.Adj u x ∧ G.Adj u y)) :=
  Iff.rfl

/-- Local complementation at `u` preserves adjacency to `u`. -/
@[simp]
theorem localComplement_adj_self_left (G : SimpleGraph V) (u y : V) :
    (localComplement G u).Adj u y ↔ G.Adj u y := by
  simp only [localComplement_adj, G.loopless.irrefl u, false_and, iff_false, not_not]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩

/-- Local complementation at `u` preserves adjacency from `u`. -/
@[simp]
theorem localComplement_adj_self_right (G : SimpleGraph V) (u x : V) :
    (localComplement G u).Adj x u ↔ G.Adj x u := by
  rw [adj_comm, localComplement_adj_self_left, adj_comm]

/-- Local complementation at `u` is an involution: `(G ⋆ u) ⋆ u = G`. -/
@[simp]
theorem localComplement_involutive (G : SimpleGraph V) (u : V) :
    localComplement (localComplement G u) u = G := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hux : (localComplement G u).Adj u x ↔ G.Adj u x := localComplement_adj_self_left G u x
    have huy : (localComplement G u).Adj u y ↔ G.Adj u y := localComplement_adj_self_left G u y
    rw [localComplement_adj, localComplement_adj, hux, huy]
    simp only [hxy, ne_eq, not_false_eq_true, true_and]
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj u x ∧ G.Adj u y <;> simp [h1, h2]

/-- Local complementation at `u` does not change edges incident to a vertex non-adjacent to `u`. -/
theorem localComplement_adj_of_not_adj (G : SimpleGraph V) {u x : V} (hux : ¬ G.Adj u x) (y : V) :
    (localComplement G u).Adj x y ↔ G.Adj x y := by
  simp only [localComplement_adj, hux, false_and, iff_false, not_not]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩

/-- Local complementation at `u ∈ S` commutes with taking the induced subgraph on `S`. -/
theorem localComplement_induce (G : SimpleGraph V) (S : Set V) (u : S) :
    (localComplement G u.1).induce S = localComplement (G.induce S) u := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [localComplement_adj]

/-- Local complementation preserves `neighborSet u`. -/
@[simp]
theorem localComplement_neighborSet_self (G : SimpleGraph V) (u : V) :
    (localComplement G u).neighborSet u = G.neighborSet u := by
  ext x
  exact localComplement_adj_self_left G u x

/-- Two graphs on `V` are locally equivalent (`G ≡_LC H`) if one is obtained from the other by a
finite sequence of local complementations (`main.tex:250`). -/
def IsLCEquiv (G H : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fun G₁ G₂ => ∃ u : V, G₂ = localComplement G₁ u) G H

/-- Local equivalence is reflexive. -/
theorem IsLCEquiv.refl (G : SimpleGraph V) : IsLCEquiv G G :=
  Relation.ReflTransGen.refl

/-- A single local complementation yields a locally equivalent graph. -/
theorem IsLCEquiv.step (G : SimpleGraph V) (u : V) : IsLCEquiv G (localComplement G u) :=
  Relation.ReflTransGen.single ⟨u, rfl⟩

/-- Local equivalence is transitive. -/
theorem IsLCEquiv.trans {G₁ G₂ G₃ : SimpleGraph V}
    (h₁ : IsLCEquiv G₁ G₂) (h₂ : IsLCEquiv G₂ G₃) : IsLCEquiv G₁ G₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Local equivalence is symmetric. -/
theorem IsLCEquiv.symm {G H : SimpleGraph V} (h : IsLCEquiv G H) : IsLCEquiv H G := by
  induction h with
  | refl => exact .refl _
  | @tail b _ _ hstep ih =>
    rcases hstep with ⟨u, rfl⟩
    have hback : IsLCEquiv (localComplement b u) b := by
      simpa only [localComplement_involutive] using IsLCEquiv.step (localComplement b u) u
    exact hback.trans ih

/-- Induction principle for `IsLCEquiv`. -/
theorem IsLCEquiv.ind {G : SimpleGraph V} {P : SimpleGraph V → Prop}
    (hbase : P G) (hstep : ∀ H u, IsLCEquiv G H → P H → P (localComplement H u))
    {H : SimpleGraph V} (h : IsLCEquiv G H) : P H := by
  induction h with
  | refl => exact hbase
  | tail hGH hs ih =>
    rcases hs with ⟨u, rfl⟩
    exact hstep _ u hGH ih

/-- Local equivalence on an induced subgraph lifts to local equivalence on the ambient graph. -/
theorem IsLCEquiv.lift_induce {G : SimpleGraph V} {S : Set V} {H : SimpleGraph S}
    (h : IsLCEquiv (G.induce S) H) :
    ∃ G' : SimpleGraph V, IsLCEquiv G G' ∧ G'.induce S = H := by
  induction h with
  | refl => exact ⟨G, .refl G, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨G', hGG', hG'ind⟩
    rcases hstep with ⟨u, rfl⟩
    refine ⟨localComplement G' u.1, hGG'.trans (.step G' u.1), ?_⟩
    rw [localComplement_induce, hG'ind]

/-- Transport of local equivalence along a vertex equivalence `e : W ≃ V`. -/
theorem IsLCEquiv.comap {W : Type*} (e : W ≃ V) {G G' : SimpleGraph V}
    (h : IsLCEquiv G G') : IsLCEquiv (G.comap e) (G'.comap e) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨v, rfl⟩
    have hlc : ∀ (G₀ : SimpleGraph V) (u : W),
        (localComplement G₀ (e u)).comap e = localComplement (G₀.comap e) u := by
      intro G₀ u; ext x y
      simp only [SimpleGraph.comap_adj, localComplement_adj, e.injective.ne_iff]
    have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
    rw [hv, hlc]
    exact ih.trans (.step _ (e.symm v))

/-- `H` on a finite vertex subset `K ⊆ V` is a vertex-minor of `G` if `H` is the induced subgraph
on `K` of some graph locally equivalent to `G` (`main.tex:287`). -/
def IsVertexMinorOn (G : SimpleGraph V) (K : Finset V) (H : SimpleGraph K) : Prop :=
  ∃ G' : SimpleGraph V, IsLCEquiv G G' ∧ G'.induce (K : Set V) = H

/-- Characterization of `IsVertexMinorOn`. -/
theorem isVertexMinorOn_iff (G : SimpleGraph V) (K : Finset V) (H : SimpleGraph K) :
    IsVertexMinorOn G K H ↔ ∃ G' : SimpleGraph V, IsLCEquiv G G' ∧ G'.induce (K : Set V) = H :=
  Iff.rfl

/-- An induced subgraph of `G` is a vertex-minor of `G`. -/
theorem isVertexMinorOn_induce (G : SimpleGraph V) (K : Finset V) :
    IsVertexMinorOn G K (G.induce (K : Set V)) :=
  ⟨G, .refl G, rfl⟩

/-- Vertex-minors are invariant under local equivalence of the host graph. -/
theorem isVertexMinorOn_of_lcEquiv {G₁ G₂ : SimpleGraph V} (h : IsLCEquiv G₁ G₂)
    (K : Finset V) (H : SimpleGraph K) :
    IsVertexMinorOn G₁ K H ↔ IsVertexMinorOn G₂ K H :=
  ⟨fun ⟨G', hG', hind⟩ => ⟨G', h.symm.trans hG', hind⟩,
   fun ⟨G', hG', hind⟩ => ⟨G', h.trans hG', hind⟩⟩

/-- Vertex-minors are closed under local equivalence of the target graph `H`. -/
theorem IsVertexMinorOn.trans_lcEquiv {G : SimpleGraph V} {K : Finset V}
    {H₁ H₂ : SimpleGraph K} (hvm : IsVertexMinorOn G K H₁) (hlc : IsLCEquiv H₁ H₂) :
    IsVertexMinorOn G K H₂ := by
  rcases hvm with ⟨G', hGG', rfl⟩
  rcases hlc.lift_induce with ⟨G'', hG'G'', hG''ind⟩
  exact ⟨G'', hGG'.trans hG'G'', hG''ind⟩

/-- Taking a further induced subgraph of a vertex-minor yields a vertex-minor. -/
theorem IsVertexMinorOn.restrict {G : SimpleGraph V} {K₁ K₂ : Finset V} (hsub : K₁ ⊆ K₂)
    {H : SimpleGraph K₂} (hvm : IsVertexMinorOn G K₂ H) :
    IsVertexMinorOn G K₁ (H.comap fun x : K₁ => ⟨x.1, hsub x.2⟩) := by
  rcases hvm with ⟨G', hGG', hG'ind⟩
  refine ⟨G', hGG', ?_⟩
  ext ⟨x, hx⟩ ⟨y, hy⟩
  have h1 : (G'.induce (K₂ : Set V)).Adj ⟨x, hsub hx⟩ ⟨y, hsub hy⟩ ↔
      H.Adj ⟨x, hsub hx⟩ ⟨y, hsub hy⟩ := by
    rw [hG'ind]
  simpa using h1

/-- Applying a local complementation on an independent set vertex `u` with `N(u) ∩ K = {a, b}`
toggles only the edge `{a, b}` inside `K`, while preserving edges incident to all other vertices of
the independent set `S`. -/
theorem localComplement_indep_toggle (G : SimpleGraph V) (K S : Finset V)
    (hS : G.IsIndepSet (S : Set V)) {u a b : V} (hu : u ∈ S) (hab : a ≠ b)
    (hN : ∀ v ∈ K, G.Adj u v ↔ v = a ∨ v = b) :
    (localComplement G u).IsIndepSet (S : Set V) ∧
    (∀ w ∈ S, ∀ v : V, (localComplement G u).Adj w v ↔ G.Adj w v) ∧
    (∀ x ∈ K, ∀ y ∈ K,
      (localComplement G u).Adj x y ↔
        ¬ (G.Adj x y ↔ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)))) := by
  have hnotadj : ∀ w ∈ S, ¬ G.Adj u w := by
    intro w hw hadj
    exact hS hu hw (G.ne_of_adj hadj) hadj
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy hadj
    rw [localComplement_adj_of_not_adj G (hnotadj x hx)] at hadj
    exact hS hx hy hxy hadj
  · intro w hw v
    exact localComplement_adj_of_not_adj G (hnotadj w hw) v
  · intro x hx y hy
    rw [localComplement_adj, hN x hx, hN y hy]
    by_cases hxy : x = y
    · subst hxy
      simp only [ne_eq, not_true_eq_false, false_and, false_iff, G.loopless.irrefl, not_not]
      intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
    · simp only [hxy, ne_eq, not_false_eq_true, true_and]
      have hpair : ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) ↔
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
        constructor
        · rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact absurd rfl hxy
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [hpair]

/-- If an independent set `S` contains a toggle vertex `u_e` with `N_G(u_e) ∩ K = {a, b}` for every
edge `e = {a, b}` in the symmetric difference `G[K] Δ H`, then `H` is a vertex-minor of `G` on
`K`. -/
theorem isVertexMinorOn_of_indepSet_toggles (G : SimpleGraph V) (K S : Finset V)
    (hS : G.IsIndepSet (S : Set V)) (H : SimpleGraph K)
    (htoggle : ∀ (a b : K), a ≠ b → (G.Adj a.1 b.1 ↔ ¬ H.Adj a b) →
      ∃ u ∈ S, ∀ v ∈ K, G.Adj u v ↔ v = a.1 ∨ v = b.1) :
    IsVertexMinorOn G K H := by
  classical
  let diffEdges : Finset (Finset V) :=
    (K.powersetCard 2).filter fun e =>
      ∃ (a b : K), e = {a.1, b.1} ∧ (G.Adj a.1 b.1 ↔ ¬ H.Adj a b)
  suffices hmain : ∀ (T : Finset (Finset V)) (G₀ : SimpleGraph V),
      G₀.IsIndepSet (S : Set V) →
      (∀ (a b : K), a ≠ b → (G₀.Adj a.1 b.1 ↔ ¬ H.Adj a b) → ({a.1, b.1} : Finset V) ∈ T) →
      (∀ e ∈ T, ∃ a b : K, a ≠ b ∧ e = {a.1, b.1} ∧ (G₀.Adj a.1 b.1 ↔ ¬ H.Adj a b)) →
      (∀ e ∈ T, ∃ (a b : K), a ≠ b ∧ e = {a.1, b.1} ∧
        ∃ u ∈ S, ∀ v ∈ K, G₀.Adj u v ↔ v = a.1 ∨ v = b.1) →
      IsVertexMinorOn G₀ K H by
    refine hmain diffEdges G hS ?_ ?_ ?_
    · intro a b hab hdiff
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, a, b, rfl, hdiff⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact Subtype.coe_prop _
      · exact Finset.card_pair (Subtype.coe_ne_coe.mpr hab)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hcard, a, b, rfl, hdiff⟩
      have hab : a ≠ b := by
        intro hEq; subst hEq
        have hc := (Finset.mem_powersetCard.mp hcard).2
        simp at hc
      exact ⟨a, b, hab, rfl, hdiff⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hcard, a, b, rfl, hdiff⟩
      have hab : a ≠ b := by
        intro hEq; subst hEq
        have hc := (Finset.mem_powersetCard.mp hcard).2
        simp at hc
      exact ⟨a, b, hab, rfl, htoggle a b hab hdiff⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro G₀ _ hdiff _ _
    refine ⟨G₀, .refl G₀, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · by_contra hne
      have hiff : G₀.Adj a.1 b.1 ↔ ¬ H.Adj a b := by
        simp only [SimpleGraph.induce_adj] at hne
        tauto
      exact Finset.notMem_empty _ (hdiff a b hab hiff)
  | @insert e₀ T' he₀ ih =>
    intro G₀ hS₀ hdiff hsub htok
    rcases htok e₀ (Finset.mem_insert_self e₀ T') with ⟨a₀, b₀, hab₀, rfl, u, hu, hN⟩
    have hab₀' : a₀.1 ≠ b₀.1 := Subtype.coe_ne_coe.mpr hab₀
    have hstep := localComplement_indep_toggle G₀ K S hS₀ hu hab₀' hN
    let G₁ := localComplement G₀ u
    have hpair_eq : ∀ (x y : K),
        (({x.1, y.1} : Finset V) = {a₀.1, b₀.1}) ↔
        ((x.1 = a₀.1 ∧ y.1 = b₀.1) ∨ (x.1 = b₀.1 ∧ y.1 = a₀.1)) := by
      intro x y
      constructor
      · intro h
        have hx : x.1 = a₀.1 ∨ x.1 = b₀.1 := by
          have := Finset.mem_insert_self x.1 {y.1}
          rw [h] at this; simpa using this
        have hy : y.1 = a₀.1 ∨ y.1 = b₀.1 := by
          have : y.1 ∈ ({x.1, y.1} : Finset V) := by simp
          rw [h] at this; simpa using this
        have ha : a₀.1 = x.1 ∨ a₀.1 = y.1 := by
          have : a₀.1 ∈ ({a₀.1, b₀.1} : Finset V) := by simp
          rw [← h] at this; simpa using this
        have hb : b₀.1 = x.1 ∨ b₀.1 = y.1 := by
          have : b₀.1 ∈ ({a₀.1, b₀.1} : Finset V) := by simp
          rw [← h] at this; simpa using this
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · rcases hb with hb | hb
          · exact absurd (hx.symm.trans hb.symm) hab₀'
          · exact absurd (hy.symm.trans hb.symm) hab₀'
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
        · rcases ha with ha | ha
          · exact absurd (ha.trans hx) hab₀'
          · exact absurd (ha.trans hy) hab₀'
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2]
        · rw [h1, h2, Finset.pair_comm]
    have hG₁_adj : ∀ x y : K,
        G₁.Adj x.1 y.1 ↔ ¬ (G₀.Adj x.1 y.1 ↔ ({x.1, y.1} = ({a₀.1, b₀.1} : Finset V))) := by
      intro x y
      rw [hstep.2.2 x.1 x.2 y.1 y.2, hpair_eq]
    have hvm₁ : IsVertexMinorOn G₁ K H := by
      refine ih G₁ hstep.1 ?_ ?_ ?_
      · intro a b hab hd
        by_cases hEq : ({a.1, b.1} : Finset V) = {a₀.1, b₀.1}
        · exfalso
          have h0 : G₀.Adj a.1 b.1 ↔ ¬ H.Adj a b := by
            rcases hsub _ (Finset.mem_insert_self _ T') with ⟨a', b', _, hEq', hdiff'⟩
            have hp := (hpair_eq a b).mp hEq
            have hp' := (hpair_eq a' b').mp hEq'.symm
            rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp' with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · have ha : a = a' := Subtype.ext (h1.trans h3.symm)
              have hb : b = b' := Subtype.ext (h2.trans h4.symm)
              subst ha; subst hb; exact hdiff'
            · have ha : a = b' := Subtype.ext (h1.trans h4.symm)
              have hb : b = a' := Subtype.ext (h2.trans h3.symm)
              subst ha; subst hb; simpa [G₀.adj_comm, H.adj_comm] using hdiff'
            · have ha : a = b' := Subtype.ext (h1.trans h4.symm)
              have hb : b = a' := Subtype.ext (h2.trans h3.symm)
              subst ha; subst hb; simpa [G₀.adj_comm, H.adj_comm] using hdiff'
            · have ha : a = a' := Subtype.ext (h1.trans h3.symm)
              have hb : b = b' := Subtype.ext (h2.trans h4.symm)
              subst ha; subst hb; exact hdiff'
          have hG₁ : G₁.Adj a.1 b.1 ↔ ¬ G₀.Adj a.1 b.1 := by
            rw [hG₁_adj a b]; simp [hEq]
          tauto
        · have hG₁ : G₁.Adj a.1 b.1 ↔ G₀.Adj a.1 b.1 := by
            rw [hG₁_adj a b]; simp [hEq]
          have hmem := hdiff a b hab (hG₁.symm.trans hd)
          exact (Finset.mem_insert.mp hmem).resolve_left hEq
      · intro e he
        rcases hsub e (Finset.mem_insert_of_mem he) with ⟨a, b, hab, rfl, hdiff'⟩
        have hne : ({a.1, b.1} : Finset V) ≠ {a₀.1, b₀.1} := fun h => he₀ (h ▸ he)
        have hG₁ : G₁.Adj a.1 b.1 ↔ G₀.Adj a.1 b.1 := by
          rw [hG₁_adj a b]; simp [hne]
        exact ⟨a, b, hab, rfl, hG₁.trans hdiff'⟩
      · intro e he
        rcases htok e (Finset.mem_insert_of_mem he) with ⟨a, b, hab, rfl, w, hw, hNw⟩
        exact ⟨a, b, hab, rfl, w, hw, fun v hv => (hstep.2.1 w hw v).trans (hNw v hv)⟩
    exact (isVertexMinorOn_of_lcEquiv (.step G₀ u) K H).mpr hvm₁

end LocalComplement

section VertexMinorUniversality

variable {V : Type*} [Fintype V]

/-- A graph `G` is `k`-vertex-minor universal if `k ≤ |V|` and every graph `H` on every `k`-element
subset `K ⊆ V` is a vertex-minor of `G` (Definition 2, `main.tex:464-466`). -/
def IsVertexMinorUniversal (G : SimpleGraph V) (k : ℕ) : Prop :=
  k ≤ Fintype.card V ∧
    ∀ (K : Finset V), K.card = k → ∀ (H : SimpleGraph K), IsVertexMinorOn G K H

/-- Constructor for `IsVertexMinorUniversal`. -/
theorem IsVertexMinorUniversal.mk {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ Fintype.card V)
    (hall : ∀ (K : Finset V), K.card = k → ∀ (H : SimpleGraph K), IsVertexMinorOn G K H) :
    IsVertexMinorUniversal G k :=
  ⟨hk, hall⟩

/-- A `k`-vertex-minor universal graph has order at least `k`. -/
theorem IsVertexMinorUniversal.le_card {G : SimpleGraph V} {k : ℕ}
    (h : IsVertexMinorUniversal G k) : k ≤ Fintype.card V :=
  h.1

/-- In a `k`-vertex-minor universal graph, every graph `H` on any `k`-subset `K` is a
vertex-minor. -/
theorem IsVertexMinorUniversal.isVertexMinorOn {G : SimpleGraph V} {k : ℕ}
    (h : IsVertexMinorUniversal G k) (K : Finset V) (hK : K.card = k) (H : SimpleGraph K) :
    IsVertexMinorOn G K H :=
  h.2 K hK H

/-- `k`-vertex-minor universality is invariant under local equivalence. -/
theorem isVertexMinorUniversal_of_lcEquiv {G₁ G₂ : SimpleGraph V} (h : IsLCEquiv G₁ G₂) (k : ℕ) :
    IsVertexMinorUniversal G₁ k ↔ IsVertexMinorUniversal G₂ k := by
  refine and_congr_right fun _ => ?_
  constructor <;> intro huniv K hK H
  · exact (isVertexMinorOn_of_lcEquiv h K H).mp (huniv K hK H)
  · exact (isVertexMinorOn_of_lcEquiv h K H).mpr (huniv K hK H)

/-- Monotonicity of vertex-minor universality: if `G` is `k`-vertex-minor universal and `k' ≤ k`,
then `G` is `k'`-vertex-minor universal. -/
theorem IsVertexMinorUniversal.mono {G : SimpleGraph V} {k k' : ℕ}
    (h : IsVertexMinorUniversal G k) (hk' : k' ≤ k) : IsVertexMinorUniversal G k' := by
  classical
  refine ⟨hk'.trans h.1, fun K' hK' H' => ?_⟩
  have hle : k - k' ≤ (Finset.univ \ K').card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hK']
    exact Nat.sub_le_sub_right h.1 k'
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint K' E :=
    Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
  let K := K' ∪ E
  have hKcard : K.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hK', hEcard]
    exact Nat.add_sub_of_le hk'
  let H : SimpleGraph K := {
    Adj := fun x y => ∃ (hx : x.1 ∈ K') (hy : y.1 ∈ K'), H'.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
    symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ => ⟨hy, hx, (H'.adj_comm _ _).mp hadj⟩⟩
    loopless := ⟨fun _ ⟨hx, _, hadj⟩ => H'.loopless.irrefl ⟨_, hx⟩ hadj⟩
  }
  have hvm : IsVertexMinorOn G K H := h.2 K hKcard H
  have hsub : K' ⊆ K := Finset.subset_union_left
  have hres := IsVertexMinorOn.restrict hsub hvm
  have hEq : H.comap (fun x : K' => ⟨x.1, hsub x.2⟩) = H' := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [SimpleGraph.comap_adj, H]
    exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨hx, hy, hadj⟩⟩
  simpa only [hEq] using hres

end VertexMinorUniversality

section Matchings

variable {V : Type*}

/-- A simple graph `π` on `V` is a matching of size `k` if it has `k` pairwise non-adjacent edges
(`main.tex:122`). -/
def IsMatchingGraph (π : SimpleGraph V) (k : ℕ) : Prop :=
  π.edgeSet.ncard = k ∧ ∀ v : V, (π.neighborSet v).ncard ≤ 1

/-- Constructor for `IsMatchingGraph`. -/
theorem IsMatchingGraph.mk {π : SimpleGraph V} {k : ℕ}
    (he : π.edgeSet.ncard = k) (hd : ∀ v : V, (π.neighborSet v).ncard ≤ 1) :
    IsMatchingGraph π k :=
  ⟨he, hd⟩

/-- A matching of size `k` has `k` edges. -/
theorem IsMatchingGraph.edgeSet_ncard {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) : π.edgeSet.ncard = k :=
  h.1

/-- Every vertex in a matching has degree at most `1`. -/
theorem IsMatchingGraph.neighborSet_ncard_le {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) (v : V) : (π.neighborSet v).ncard ≤ 1 :=
  h.2 v

/-- A simple graph `H` on `V` is a perfect matching if every vertex has degree exactly `1`
(`main.tex:289`). -/
def IsPerfectMatchingGraph (H : SimpleGraph V) : Prop :=
  ∀ v : V, (H.neighborSet v).ncard = 1

/-- Constructor for `IsPerfectMatchingGraph`. -/
theorem IsPerfectMatchingGraph.mk {H : SimpleGraph V}
    (h : ∀ v : V, (H.neighborSet v).ncard = 1) : IsPerfectMatchingGraph H :=
  h

/-- Every vertex in a perfect matching has degree `1`. -/
theorem IsPerfectMatchingGraph.neighborSet_ncard {H : SimpleGraph V}
    (h : IsPerfectMatchingGraph H) (v : V) : (H.neighborSet v).ncard = 1 :=
  h v

/-- The empty graph is a matching of size `0`. -/
theorem isMatchingGraph_bot : IsMatchingGraph (⊥ : SimpleGraph V) 0 :=
  ⟨by simp, fun _ => by simp⟩

/-- Every vertex in a perfect matching has a unique neighbor. -/
theorem IsPerfectMatchingGraph.existsUnique_adj {H : SimpleGraph V} (h : IsPerfectMatchingGraph H)
    (v : V) : ∃! w : V, H.Adj v w := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (h v)
  refine ⟨w, ?_, ?_⟩
  · have : w ∈ H.neighborSet v := by rw [hw]; simp
    exact this
  · intro u hu
    have : u ∈ H.neighborSet v := hu
    rw [hw] at this
    exact this

/-- Padding a graph `H` on `K` by isolated vertices on `V \ K`. -/
def extendByIsolated (K : Finset V) (H : SimpleGraph K) : SimpleGraph V where
  Adj u v := ∃ (hu : u ∈ K) (hv : v ∈ K), H.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, (H.adj_comm _ _).mp h⟩⟩
  loopless := ⟨fun _ ⟨hu, _, h⟩ => H.loopless.irrefl ⟨_, hu⟩ h⟩

/-- Adjacency in `extendByIsolated K H`. -/
theorem extendByIsolated_adj (K : Finset V) (H : SimpleGraph K) (u v : V) :
    (extendByIsolated K H).Adj u v ↔ ∃ (hu : u ∈ K) (hv : v ∈ K), H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by rfl

/-- The induced subgraph of `extendByIsolated K H` on `K` is `H`. -/
@[simp]
theorem extendByIsolated_induce (K : Finset V) (H : SimpleGraph K) :
    (extendByIsolated K H).induce (K : Set V) = H := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SimpleGraph.induce_adj, extendByIsolated]
  exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨hx, hy, hadj⟩⟩

/-- `extendByIsolated K H` is a matching of size `k` when `H` is a perfect matching on `K` of
size `2 * k`. -/
theorem isMatchingGraph_extendByIsolated {K : Finset V} {k : ℕ}
    (hK : K.card = 2 * k) {H : SimpleGraph K} (hH : IsPerfectMatchingGraph H) :
    IsMatchingGraph (extendByIsolated K H) k := by
  classical
  have hnb : ∀ v : V, ((extendByIsolated K H).neighborSet v).ncard = if v ∈ K then 1 else 0 := by
    intro v
    by_cases hv : v ∈ K
    · simp only [hv, ↓reduceIte]
      have himg : Subtype.val '' (H.neighborSet ⟨v, hv⟩) =
          (extendByIsolated K H).neighborSet v := by
        ext w
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, extendByIsolated, Subtype.exists]
        constructor
        · rintro ⟨w', hw', hadj, rfl⟩; exact ⟨hv, hw', hadj⟩
        · rintro ⟨_, hw, hadj⟩; exact ⟨w, hw, hadj, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, hH ⟨v, hv⟩]
    · simp only [hv, ↓reduceIte]
      have hempty : (extendByIsolated K H).neighborSet v = ∅ := by
        ext w; simp [extendByIsolated, hv]
      rw [hempty, Set.ncard_empty]
  refine ⟨?_, fun v => by rw [hnb v]; split_ifs <;> omega⟩
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : K, H.degree v = 1 := fun v => by
    have h1 : H.degree v = (H.neighborSet v).ncard := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    rw [h1, hH v]
  have hsum : ∑ v : K, H.degree v = 2 * k := by
    simp [hdeg, hK]
  have hHedges : H.edgeSet.ncard = k := by
    have : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    omega
  have himgE : Sym2.map Subtype.val '' H.edgeSet = (extendByIsolated K H).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet, extendByIsolated]
      constructor
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ a b =>
          change s(a.1, b.1) = s(u, v) at hmap
          rw [Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a.2, b.2, he'⟩
          · exact ⟨b.2, a.2, (H.adj_comm _ _).mp he'⟩
      · rintro ⟨hu, hv, hadj⟩
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩
  rw [← himgE, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hHedges]

section FiniteMatchings

variable [Fintype V]

/-- A matching of size `k` on `V` has `2 * k` matched vertices, hence `2 * k ≤ |V|`. -/
theorem IsMatchingGraph.two_mul_le_card {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) : 2 * k ≤ Fintype.card V := by
  classical
  have hdeg : ∀ v : V, π.degree v = (π.neighborSet v).ncard := fun v => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card']
    simp
  have hhand := π.sum_degrees_eq_twice_card_edges
  have hedge : π.edgeFinset.card = k := by
    rw [← h.1, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hsum_le : ∑ v : V, π.degree v ≤ Fintype.card V := by
    calc ∑ v : V, π.degree v
        ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by rw [hdeg v]; exact h.2 v
      _ = Fintype.card V := by simp
  omega

/-- The matched vertices of a matching graph `π` (those of degree `1`). -/
noncomputable def matchedVertices (π : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => (π.neighborSet v).ncard = 1

/-- For a matching of size `k`, the number of matched vertices is `2 * k`. -/
theorem IsMatchingGraph.card_matchedVertices {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) : (matchedVertices π).card = 2 * k := by
  classical
  have hdeg : ∀ v : V, π.degree v = (π.neighborSet v).ncard := fun v => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card']
    simp
  have hhand := π.sum_degrees_eq_twice_card_edges
  have hedge : π.edgeFinset.card = k := by
    rw [← h.1, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hsum : ∑ v : V, π.degree v = (matchedVertices π).card := by
    rw [matchedVertices, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hdeg v]
    have hle := h.2 v
    split_ifs <;> omega
  omega

/-- Vertices outside `matchedVertices π` are isolated in a matching graph `π`. -/
theorem IsMatchingGraph.not_adj_of_notMem_matchedVertices {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) {v : V} (hv : v ∉ matchedVertices π) (w : V) : ¬ π.Adj v w := by
  classical
  simp only [matchedVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have h0 : (π.neighborSet v).ncard = 0 := by have := h.2 v; omega
  intro hadj
  have hpos : 0 < (π.neighborSet v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hadj⟩
  omega

/-- Membership in `matchedVertices π` for a matching graph `π`: `v` is matched iff it has a
neighbor. -/
theorem IsMatchingGraph.mem_matchedVertices_iff {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) (v : V) : v ∈ matchedVertices π ↔ ∃ w, π.Adj v w := by
  classical
  constructor
  · intro hv
    have hv1 : (π.neighborSet v).ncard = 1 := by simpa [matchedVertices] using hv
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (π.neighborSet v).ncard ≠ 0)
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    by_contra hnot
    exact h.not_adj_of_notMem_matchedVertices hnot w hw

/-- The subgraph of a matching `π` induced on `matchedVertices π` is a perfect matching. -/
theorem IsMatchingGraph.isPerfectMatchingGraph_induce {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) : IsPerfectMatchingGraph (π.induce (matchedVertices π : Set V)) := by
  classical
  intro ⟨v, hv⟩
  have hv1 : (π.neighborSet v).ncard = 1 := by
    simpa [matchedVertices] using hv
  have himg : Subtype.val '' ((π.induce (matchedVertices π : Set V)).neighborSet ⟨v, hv⟩) =
      π.neighborSet v := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, Subtype.exists]
    constructor
    · rintro ⟨w', _, hadj, rfl⟩; exact hadj
    · intro hadj
      have hw : w ∈ matchedVertices π := by
        by_contra hwn
        exact h.not_adj_of_notMem_matchedVertices hwn v ((π.adj_comm _ _).mp hadj)
      exact ⟨w, hw, hadj, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hv1]

/-- Auxiliary canonical perfect matching on `Fin (2 * m)`: pairs `2j` with `2j + 1`. -/
private def canonicalPerfectMatching (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj i j := i.1 / 2 = j.1 / 2 ∧ i ≠ j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem isPerfectMatchingGraph_canonical (m : ℕ) :
    IsPerfectMatchingGraph (canonicalPerfectMatching m) := by
  intro i
  have hjlt : (if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1) < 2 * m := by
    have hi := i.2
    split_ifs <;> omega
  let j : Fin (2 * m) := ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, hjlt⟩
  have hset : (canonicalPerfectMatching m).neighborSet i = {j} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, canonicalPerfectMatching, Set.mem_singleton_iff,
      Fin.ext_iff, j]
    have hi := i.2
    have hx := x.2
    split_ifs <;> omega
  rw [hset, Set.ncard_singleton]

/-- If `2 * k ≤ |V|`, there exists a matching of size `k` on `V`. -/
theorem exists_isMatchingGraph_of_two_mul_le {k : ℕ} (hk : 2 * k ≤ Fintype.card V) :
    ∃ π : SimpleGraph V, IsMatchingGraph π k := by
  classical
  obtain ⟨K, _, hK⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk)
  let e : K ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by simp [hK])
  let H : SimpleGraph K := (canonicalPerfectMatching k).comap e
  have hH : IsPerfectMatchingGraph H := by
    intro x
    have himg : e '' (H.neighborSet x) = (canonicalPerfectMatching k).neighborSet (e x) := by
      ext y
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, H, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg, isPerfectMatchingGraph_canonical k]
  exact ⟨extendByIsolated K H, isMatchingGraph_extendByIsolated hK hH⟩

/-- Every matching graph `π` of size `k` on `V` equals `extendByIsolated` on its matched
vertices. -/
theorem IsMatchingGraph.eq_extendByIsolated {π : SimpleGraph V} {k : ℕ}
    (h : IsMatchingGraph π k) :
    π = extendByIsolated (matchedVertices π) (π.induce (matchedVertices π : Set V)) := by
  ext u v
  simp only [extendByIsolated, SimpleGraph.induce_adj]
  constructor
  · intro hadj
    have hu : u ∈ matchedVertices π := by
      by_contra hun; exact h.not_adj_of_notMem_matchedVertices hun v hadj
    have hv : v ∈ matchedVertices π := by
      by_contra hvn; exact h.not_adj_of_notMem_matchedVertices hvn u ((π.adj_comm _ _).mp hadj)
    exact ⟨hu, hv, hadj⟩
  · rintro ⟨_, _, hadj⟩; exact hadj

/-- In a matching of size `k` with `2 * k ≤ |V|` and `0 < |S| < 2 * k`, there exists a matching `π`
of size `k` whose matched vertices contain `S` and which has an edge crossing between `S` and
`V \ S` (used in Proposition `prop:upperbound`, `main.tex:240`). -/
theorem exists_matching_covering_and_crossing {S : Finset V} {k : ℕ}
    (hSpos : S.Nonempty) (hSlt : S.card < 2 * k) (hk : 2 * k ≤ Fintype.card V) :
    ∃ (π : SimpleGraph V) (u₁ v₁ : V),
      IsMatchingGraph π k ∧ S ⊆ matchedVertices π ∧ u₁ ∈ S ∧ v₁ ∉ S ∧ π.Adj u₁ v₁ := by
  classical
  have hle : 2 * k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    exact Nat.sub_le_sub_right hk S.card
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint S T := Finset.disjoint_of_subset_right hTsub disjoint_sdiff_self_right
  have hTpos : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁⟩ := hSpos
  obtain ⟨v₁, hv₁⟩ := hTpos
  have hv₁S : v₁ ∉ S := Finset.disjoint_right.mp hdisj hv₁
  have huv : u₁ ≠ v₁ := fun h => hv₁S (h ▸ hu₁)
  let K := S ∪ T
  have hKcard : K.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  have hu₁K : u₁ ∈ K := Finset.mem_union_left T hu₁
  have hv₁K : v₁ ∈ K := Finset.mem_union_right S hv₁
  let R := (K.erase u₁).erase v₁
  have hRcard : R.card = 2 * (k - 1) := by
    have hv₁' : v₁ ∈ K.erase u₁ := Finset.mem_erase.mpr ⟨huv.symm, hv₁K⟩
    rw [Finset.card_erase_of_mem hv₁', Finset.card_erase_of_mem hu₁K, hKcard]
    omega
  let e : R ≃ Fin (2 * (k - 1)) := Fintype.equivFinOfCardEq (by simp [hRcard])
  let HR : SimpleGraph R := (canonicalPerfectMatching (k - 1)).comap e
  have hHR : IsPerfectMatchingGraph HR := by
    intro x
    have himg : e '' (HR.neighborSet x) = (canonicalPerfectMatching (k - 1)).neighborSet (e x) := by
      ext y
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, HR, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg,
      isPerfectMatchingGraph_canonical (k - 1)]
  let H : SimpleGraph K := {
    Adj := fun x y =>
      (x.1 = u₁ ∧ y.1 = v₁) ∨ (x.1 = v₁ ∧ y.1 = u₁) ∨
      ∃ (hx : x.1 ∈ R) (hy : y.1 ∈ R), HR.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
    symm := ⟨fun _ _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx, hy, hadj⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨hy, hx, (HR.adj_comm _ _).mp hadj⟩)⟩
    loopless := ⟨fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx, _, hadj⟩
      · exact huv (h1.symm.trans h2)
      · exact huv (h2.symm.trans h1)
      · exact HR.loopless.irrefl ⟨_, hx⟩ hadj⟩
  }
  have hH : IsPerfectMatchingGraph H := by
    intro x
    by_cases hxu : x.1 = u₁
    · have hset : H.neighborSet x = {⟨v₁, hv₁K⟩} := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, H, Set.mem_singleton_iff, Subtype.ext_iff]
        constructor
        · rintro (⟨_, hy⟩ | ⟨hx, _⟩ | ⟨hxR, _, _⟩)
          · exact hy
          · exact absurd (hxu.symm.trans hx) huv
          · simp [R, hxu] at hxR
        · intro hy; exact Or.inl ⟨hxu, hy⟩
      rw [hset, Set.ncard_singleton]
    · by_cases hxv : x.1 = v₁
      · have hset : H.neighborSet x = {⟨u₁, hu₁K⟩} := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, H, Set.mem_singleton_iff, Subtype.ext_iff]
          constructor
          · rintro (⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hxR, _, _⟩)
            · exact absurd (hx.symm.trans hxv) huv
            · exact hy
            · simp [R, hxv] at hxR
          · intro hy; exact Or.inr (Or.inl ⟨hxv, hy⟩)
        rw [hset, Set.ncard_singleton]
      · have hxR : x.1 ∈ R :=
          Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩
        obtain ⟨y₀, hy₀adj, hy₀uniq⟩ := hHR.existsUnique_adj ⟨x.1, hxR⟩
        have hy₀K : y₀.1 ∈ K :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase y₀.2)
        have hset : H.neighborSet x = {⟨y₀.1, hy₀K⟩} := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, H, Set.mem_singleton_iff]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hxR', hyR, hadj⟩)
            · exact absurd hx hxu
            · exact absurd hx hxv
            · have hyEq : (⟨y.1, hyR⟩ : R) = y₀ := hy₀uniq ⟨y.1, hyR⟩ hadj
              have hval : y.1 = y₀.1 := congrArg (fun z : R => z.1) hyEq
              exact Subtype.ext hval
          · intro hy
            subst hy
            exact Or.inr (Or.inr ⟨hxR, y₀.2, hy₀adj⟩)
        rw [hset, Set.ncard_singleton]
  let π := extendByIsolated K H
  have hπ : IsMatchingGraph π k := isMatchingGraph_extendByIsolated hKcard hH
  have hmv : matchedVertices π = K := by
    ext v
    simp only [matchedVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ K
    · simp only [hv, iff_true]
      have himg : Subtype.val '' (H.neighborSet ⟨v, hv⟩) = π.neighborSet v := by
        ext w
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, π, extendByIsolated, Subtype.exists]
        constructor
        · rintro ⟨w', hw', ha, rfl⟩; exact ⟨hv, hw', ha⟩
        · rintro ⟨_, hw, ha⟩; exact ⟨w, hw, ha, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, hH ⟨v, hv⟩]
    · simp only [hv, iff_false]
      have hempty : π.neighborSet v = ∅ := by
        ext w; simp [π, extendByIsolated, hv]
      rw [hempty, Set.ncard_empty]
      omega
  refine ⟨π, u₁, v₁, hπ, ?_, hu₁, hv₁S, ?_⟩
  · rw [hmv]; exact Finset.subset_union_left
  · exact ⟨hu₁K, hv₁K, Or.inl ⟨rfl, rfl⟩⟩

end FiniteMatchings

end Matchings

section SmallExamples

/-- Local complementation on `K₂` fixes `K₂`. -/
theorem localComplement_k2 (u : Fin 2) :
    localComplement (⊤ : SimpleGraph (Fin 2)) u = ⊤ := by
  ext x y
  fin_cases u <;> fin_cases x <;> fin_cases y <;> simp

/-- Every graph locally equivalent to `K₂` equals `K₂`. -/
theorem eq_top_of_lcEquiv_k2 {H : SimpleGraph (Fin 2)}
    (h : IsLCEquiv (⊤ : SimpleGraph (Fin 2)) H) : H = ⊤ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨u, rfl⟩
    rw [ih, localComplement_k2]

/-- `K₂` is not `2`-vertex-minor universal (`main.tex:474, 522, 538`). -/
theorem not_isVertexMinorUniversal_k2_two :
    ¬ IsVertexMinorUniversal (⊤ : SimpleGraph (Fin 2)) 2 := by
  intro h
  have hvm := h.2 Finset.univ (by simp) ⊥
  rcases hvm with ⟨G', hG', hG'ind⟩
  have htop := eq_top_of_lcEquiv_k2 hG'
  subst htop
  have hadj : ((⊤ : SimpleGraph (Fin 2)).induce ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).Adj
      ⟨(0 : Fin 2), Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 2))⟩
      ⟨(1 : Fin 2), Finset.mem_coe.mpr (Finset.mem_univ (1 : Fin 2))⟩ := by
    simp
  rw [hG'ind] at hadj
  exact hadj

/-- No graph on at most `2` vertices is `2`-vertex-minor universal (`main.tex:522`). -/
theorem not_isVertexMinorUniversal_of_card_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : Fintype.card V ≤ 2) : ¬ IsVertexMinorUniversal G 2 := by
  classical
  intro h
  have hcard : Fintype.card V = 2 := le_antisymm hV h.1
  have hlc_fix : ∀ (G₀ : SimpleGraph V) (u : V), localComplement G₀ u = G₀ := by
    intro G₀ u
    ext x y
    simp only [localComplement_adj]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hnot : ¬ (G₀.Adj u x ∧ G₀.Adj u y) := by
        rintro ⟨hux, huy⟩
        have h1 : u ≠ x := G₀.ne_of_adj hux
        have h2 : u ≠ y := G₀.ne_of_adj huy
        have h3 : ({u, x, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
          simp [h1, h2]
        have hle : ({u, x, y} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        omega
      simp [hxy, hnot]
  have heq_of_lc : ∀ {H : SimpleGraph V}, IsLCEquiv G H → H = G := by
    intro H hlc
    induction hlc with
    | refl => rfl
    | tail _ hstep ih => rcases hstep with ⟨u, rfl⟩; rw [ih, hlc_fix]
  obtain ⟨G₁, hG₁, hind₁⟩ := h.2 Finset.univ (by simp [hcard]) ⊥
  obtain ⟨G₂, hG₂, hind₂⟩ := h.2 Finset.univ (by simp [hcard]) ⊤
  rw [heq_of_lc hG₁] at hind₁
  rw [heq_of_lc hG₂] at hind₂
  have hbot_top : (⊥ : SimpleGraph (Finset.univ : Finset V)) = ⊤ := hind₁.symm.trans hind₂
  have : Nontrivial (Finset.univ : Finset V) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp [hcard])
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Finset.univ : Finset V)
  have : (⊥ : SimpleGraph (Finset.univ : Finset V)).Adj a b := by rw [hbot_top]; exact hab
  exact this

/-- `K₃` is `2`-vertex-minor universal (`main.tex:522, 539`). -/
theorem isVertexMinorUniversal_k3_two :
    IsVertexMinorUniversal (⊤ : SimpleGraph (Fin 3)) 2 := by
  refine ⟨by decide, fun K hK H => ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hK
  have hnot_all : (Finset.univ \ ({a, b} : Finset (Fin 3))).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]
    decide
  obtain ⟨c, hc⟩ := hnot_all
  have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
  have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
  by_cases hadj : H.Adj ⟨a, by simp⟩ ⟨b, by simp⟩
  · refine ⟨⊤, .refl _, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, not_true_eq_false,
        H.loopless.irrefl]
    · simp [hab, hadj]
    · simp [hab.symm, (H.adj_comm _ _).mp hadj]
    · simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, not_true_eq_false,
        H.loopless.irrefl]
  · refine ⟨localComplement ⊤ c, .step ⊤ c, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp only [SimpleGraph.induce_adj, localComplement_adj, ne_eq, not_true_eq_false,
        false_and, H.loopless.irrefl]
    · simp [localComplement_adj, hab, hca, hcb, hadj]
    · simp only [SimpleGraph.induce_adj, localComplement_adj, SimpleGraph.top_adj,
        hab.symm, ne_eq, not_false_eq_true, hca, hcb, and_self, not_true_eq_false, true_and,
        false_iff]
      exact fun h => hadj ((H.adj_comm _ _).mp h)
    · simp only [SimpleGraph.induce_adj, localComplement_adj, ne_eq, not_true_eq_false,
        false_and, H.loopless.irrefl]

end SmallExamples

end Papers.arxiv_2309_09956
