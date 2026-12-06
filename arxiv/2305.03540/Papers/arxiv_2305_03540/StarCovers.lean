module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Star Covers, $S$-Independence, Additivity, and Non-Monotonicity

Section 1 foundations for Ravindra, Ghosh, and Abraham, *Odd sun-free Triangulated Graphs are
$S$-perfect* (`arXiv:2305.03540v1`): $\mathbb{S}$-covers (`IsStarCover`), star subgraph covering
number $\theta_S(G)$ (`starSubgraphCoverNumber`), coincidence $\gamma(G) = \theta_S(G)$,
$S$-independent sets (`IsSIndepSet`), $S$-independence number $\alpha_S(G)$ (`sIndepNumber`),
weak duality $\alpha_S(G) \le \gamma(G)$, disjoint-union additivity, and non-monotonicity on
$K_{1,n}$.

## Main declarations

- **Stars & $\mathbb{S}$-covers**: `IsStarCover`, `starSubgraphCoverNumber`,
  `dominationNumber_eq_starSubgraphCoverNumber`, `exists_isStarCover_card_eq_dominationNumber`.
- **$S$-independent sets & $\alpha_S(G)$**: `IsSIndepSet`, `isSIndepSet_iff_edist`,
  `isSIndepSet_iff_notMem_same_star`, `sIndepNumber`, `sIndepNumber_le_dominationNumber`,
  `dominationNumber_eq_sIndepNumber_of_le`.
- **Additivity & non-monotonicity**: `sIndepNumber_sum`, `sIndepNumber_sigmaGraph`,
  `sIndepNumber_eq_sum_connectedComponents`, `starGraphFin`, `starGraphFin_nonmonotone`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Section 1 (lines 80–95, 127).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### 1. Stars, $\mathbb{S}$-Covers, and Covering Number $\theta_S(G)$ -/

section StarCovers

variable {V W : Type*}

private lemma mem_closedNeighborSet_comm (G : SimpleGraph V) (u v : V) :
    v ∈ G.closedNeighborSet u ↔ u ∈ G.closedNeighborSet v := by
  simp only [mem_closedNeighborSet, eq_comm, adj_comm]

/-- Every star subgraph `S` of `G` has a center `c ∈ S.verts` with `S.verts ⊆ N[c]`. -/
theorem subgraphIsStar_exists_center_verts_subset_closedNeighborSet {G : SimpleGraph V}
    {S : G.Subgraph} (hS : S.IsStar) : ∃ c ∈ S.verts, S.verts ⊆ G.closedNeighborSet c := by
  obtain ⟨c, hc, hadj⟩ := (Subgraph.isStar_iff_exists_center).mp hS
  refine ⟨c, hc, fun v hv ↦ (G.mem_closedNeighborSet c v).mpr ?_⟩
  by_cases hvc : v = c
  · exact Or.inl hvc
  · exact Or.inr (S.adj_sub ((hadj c v).mpr ⟨hc, hv, Ne.symm hvc, Or.inl rfl⟩))

/-- A finite family `ℱ` of subgraphs of `G` is an **$\mathbb{S}$-cover** if every member of `ℱ`
is a star subgraph (allowing $K_1$ and $K_2$) and every vertex of `G` lies in some star in `ℱ`. -/
def IsStarCover (G : SimpleGraph V) (ℱ : Finset G.Subgraph) : Prop :=
  (∀ S ∈ ℱ, S.IsStar) ∧ ∀ v : V, ∃ S ∈ ℱ, v ∈ S.verts

lemma isStarCover_def (G : SimpleGraph V) (ℱ : Finset G.Subgraph) :
    IsStarCover G ℱ = ((∀ S ∈ ℱ, S.IsStar) ∧ ∀ v : V, ∃ S ∈ ℱ, v ∈ S.verts) := rfl

-- `@[simp]` omitted on `isStarCover_iff` so `isStarCover_empty_iff` stays in `simpNF`.
@[grind =] lemma isStarCover_iff (G : SimpleGraph V) (ℱ : Finset G.Subgraph) :
    IsStarCover G ℱ ↔ (∀ S ∈ ℱ, S.IsStar) ∧ ∀ v : V, ∃ S ∈ ℱ, v ∈ S.verts := Iff.rfl

lemma IsStarCover.isStar {G : SimpleGraph V} {ℱ : Finset G.Subgraph} (hℱ : IsStarCover G ℱ)
    {S : G.Subgraph} (hS : S ∈ ℱ) : S.IsStar := hℱ.1 S hS

lemma IsStarCover.exists_mem_verts {G : SimpleGraph V} {ℱ : Finset G.Subgraph}
    (hℱ : IsStarCover G ℱ) (v : V) : ∃ S ∈ ℱ, v ∈ S.verts := hℱ.2 v

@[simp] lemma isStarCover_empty_iff (G : SimpleGraph V) : IsStarCover G ∅ ↔ IsEmpty V := by
  simp [isStarCover_iff, isEmpty_iff]

/-- Every finite dominating set `D` yields an $\mathbb{S}$-cover by full star subgraphs of size
at most `D.card`. -/
theorem exists_isStarCover_of_isDominatingSet {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) :
    ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ ∧ ℱ.card ≤ D.card := by
  classical
  refine ⟨D.image G.fullStarSubgraph, ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩, Finset.card_image_le⟩
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hS; exact G.isStar_fullStarSubgraph c
  · by_cases hv : v ∈ D
    · exact ⟨G.fullStarSubgraph v, Finset.mem_image_of_mem _ hv, by simp⟩
    · obtain ⟨c, hcD, hvc⟩ := (G.isDominatingSet_iff (D : Set V)).mp hD v hv
      exact ⟨G.fullStarSubgraph c, Finset.mem_image_of_mem _ hcD,
        by simp [mem_neighborSet, hvc.symm]⟩

/-- Selecting a center from each star in an $\mathbb{S}$-cover `ℱ` produces a dominating finset
of cardinality at most `ℱ.card`. -/
theorem exists_isDominatingSet_of_isStarCover {G : SimpleGraph V} {ℱ : Finset G.Subgraph}
    (hℱ : IsStarCover G ℱ) : ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card ≤ ℱ.card := by
  classical
  choose center _ hverts using fun S : { S : G.Subgraph // S ∈ ℱ } ↦
    subgraphIsStar_exists_center_verts_subset_closedNeighborSet (hℱ.isStar S.2)
  let D : Finset V := ℱ.attach.image center
  refine ⟨D, fun u hu ↦ ?_, Finset.card_image_le.trans_eq ℱ.card_attach⟩
  obtain ⟨S, hSℱ, huS⟩ := hℱ.exists_mem_verts u
  have hcD : center ⟨S, hSℱ⟩ ∈ D := Finset.mem_image_of_mem _ (Finset.mem_attach ℱ ⟨S, hSℱ⟩)
  rcases (G.mem_closedNeighborSet _ _).mp (hverts ⟨S, hSℱ⟩ huS) with rfl | hadj
  · exact absurd hcD hu
  · exact ⟨center ⟨S, hSℱ⟩, hcD, hadj.symm⟩

/-- Every finite graph admits an $\mathbb{S}$-cover. -/
theorem exists_isStarCover_finite [Finite V] (G : SimpleGraph V) :
    ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨ℱ, hℱ, _⟩ := exists_isStarCover_of_isDominatingSet (G := G) (D := Finset.univ) (by simp)
  exact ⟨ℱ, hℱ⟩

/-- The **star subgraph covering number** $\theta_S(G)$ of a finite graph `G`: the minimum
cardinality of an $\mathbb{S}$-cover of `G`. -/
noncomputable def starSubgraphCoverNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k | k ≤ Fintype.card V ∧ ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ ∧ ℱ.card = k }

lemma starSubgraphCoverNumber_def [Fintype V] (G : SimpleGraph V) :
    starSubgraphCoverNumber G =
      sInf { k | ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ ∧ ℱ.card = k } := by
  rw [starSubgraphCoverNumber]
  obtain ⟨ℱ₀, hℱ₀, hle₀⟩ :=
    exists_isStarCover_of_isDominatingSet (G := G) (D := Finset.univ) (by simp)
  have hle_univ : ℱ₀.card ≤ Fintype.card V := hle₀.trans_eq Finset.card_univ
  let s : Set ℕ := { k | ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ ∧ ℱ.card = k }
  refine le_antisymm (Nat.sInf_le (Set.mem_ofPred_eq.mpr
    ⟨(Nat.sInf_le (s := s) ⟨ℱ₀, hℱ₀, rfl⟩).trans hle_univ,
      Nat.sInf_mem (s := s) ⟨ℱ₀.card, ℱ₀, hℱ₀, rfl⟩⟩))
    (le_csInf ⟨ℱ₀.card, hle_univ, ℱ₀, hℱ₀, rfl⟩ fun _ hk ↦ Nat.sInf_le hk.2)

lemma starSubgraphCoverNumber_le_of_isStarCover [Fintype V] {G : SimpleGraph V}
    {ℱ : Finset G.Subgraph} (hℱ : IsStarCover G ℱ) : starSubgraphCoverNumber G ≤ ℱ.card := by
  rw [starSubgraphCoverNumber_def]; exact Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

/-- Every finite graph admits an $\mathbb{S}$-cover achieving its domination number. -/
theorem exists_isStarCover_card_eq_dominationNumber [Fintype V] (G : SimpleGraph V) :
    ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ ∧ ℱ.card = G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨ℱ, hℱ, hle⟩ := exists_isStarCover_of_isDominatingSet hD
  obtain ⟨D', hD', hle'⟩ := exists_isDominatingSet_of_isStarCover hℱ
  have hge := G.dominationNumber_le_of_isDominatingSet hD'; exact ⟨ℱ, hℱ, by omega⟩

/-- The minimum cardinality of an $\mathbb{S}$-cover equals the domination number $\gamma(G)$. -/
theorem dominationNumber_eq_starSubgraphCoverNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber = starSubgraphCoverNumber G := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hcard⟩ := Nat.sInf_mem
      (s := { k | ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ ∧ ℱ.card = k })
      (let ⟨ℱ, hℱ⟩ := exists_isStarCover_finite G; ⟨ℱ.card, ℱ, hℱ, rfl⟩)
    obtain ⟨D, hD, hle⟩ := exists_isDominatingSet_of_isStarCover hℱ
    rw [← starSubgraphCoverNumber_def] at hcard
    exact (G.dominationNumber_le_of_isDominatingSet hD).trans (hle.trans_eq hcard)
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isStarCover_card_eq_dominationNumber G
    exact (starSubgraphCoverNumber_le_of_isStarCover hℱ).trans_eq hcard

lemma dominationNumber_le_of_isStarCover [Fintype V] {G : SimpleGraph V}
    {ℱ : Finset G.Subgraph} (hℱ : IsStarCover G ℱ) : G.dominationNumber ≤ ℱ.card :=
  (dominationNumber_eq_starSubgraphCoverNumber G).trans_le
    (starSubgraphCoverNumber_le_of_isStarCover hℱ)

/-- Every finite graph admits an $\mathbb{S}$-cover achieving `starSubgraphCoverNumber G`. -/
theorem exists_isStarCover_card_eq_starSubgraphCoverNumber [Fintype V] (G : SimpleGraph V) :
    ∃ ℱ : Finset G.Subgraph, IsStarCover G ℱ ∧ ℱ.card = starSubgraphCoverNumber G := by
  rw [← dominationNumber_eq_starSubgraphCoverNumber G]
  exact exists_isStarCover_card_eq_dominationNumber G

lemma iso_starSubgraphCoverNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    starSubgraphCoverNumber G = starSubgraphCoverNumber H := by
  rw [← dominationNumber_eq_starSubgraphCoverNumber G,
    ← dominationNumber_eq_starSubgraphCoverNumber H]; exact e.dominationNumber_eq

end StarCovers

/-! ### 2. $S$-Independent Sets and $S$-Independence Number $\alpha_S(G)$ -/

section SIndependence

variable {V W : Type*}

/-- A vertex set `T` in `G` is **$S$-independent** if distinct vertices in `T` have disjoint closed
neighborhoods in `G` (equivalently, distance at least `3`, or no star subgraph contains two
distinct vertices of `T`). -/
def IsSIndepSet (G : SimpleGraph V) (T : Set V) : Prop :=
  T.Pairwise fun x y ↦ Disjoint (G.closedNeighborSet x) (G.closedNeighborSet y)

lemma isSIndepSet_def (G : SimpleGraph V) (T : Set V) :
    IsSIndepSet G T =
      T.Pairwise fun x y ↦ Disjoint (G.closedNeighborSet x) (G.closedNeighborSet y) := rfl

-- `@[simp]` omitted on `isSIndepSet_iff` so `isSIndepSet_{sum,sigmaGraph}_iff` stay in `simpNF`.
@[grind =] lemma isSIndepSet_iff (G : SimpleGraph V) (T : Set V) :
    IsSIndepSet G T ↔
      T.Pairwise fun x y ↦ Disjoint (G.closedNeighborSet x) (G.closedNeighborSet y) := Iff.rfl

@[simp] lemma isSIndepSet_empty (G : SimpleGraph V) : IsSIndepSet G ∅ := by
  simp [isSIndepSet_iff]

@[simp] lemma isSIndepSet_singleton (G : SimpleGraph V) (v : V) : IsSIndepSet G {v} := by
  simp [isSIndepSet_iff]

lemma IsSIndepSet.mono {G : SimpleGraph V} {S T : Set V} (hT : IsSIndepSet G T) (hST : S ⊆ T) :
    IsSIndepSet G S := Set.Pairwise.mono hST hT

lemma IsSIndepSet.anti_graph {G H : SimpleGraph V} {T : Set V} (hT : IsSIndepSet H T)
    (hGH : G ≤ H) : IsSIndepSet G T := fun _ hx _ hy hne ↦
  (hT hx hy hne).mono (closedNeighborSet_mono hGH _) (closedNeighborSet_mono hGH _)

lemma IsSIndepSet.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {T : Set V}
    (hT : IsSIndepSet H (f '' T)) : IsSIndepSet G T := by
  intro x hx y hy hne; rw [Set.disjoint_left]; intro z hzx hzy
  rw [mem_closedNeighborSet] at hzx hzy
  exact Set.disjoint_left.mp (hT ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (f.injective.ne hne))
    (hzx.imp (congrArg f) fun hadj ↦ f.map_adj_iff.mpr hadj)
    (hzy.imp (congrArg f) fun hadj ↦ f.map_adj_iff.mpr hadj)

lemma iso_isSIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (T : Set V) :
    IsSIndepSet H (e '' T) ↔ IsSIndepSet G T := by
  refine ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ ?_⟩
  have himg : e.symm '' (e '' T) = T := by ext x; simp
  exact (himg ▸ h).of_embedding e.symm.toEmbedding

lemma IsSIndepSet.induce_of {G : SimpleGraph V} {S T : Set V} (hT : IsSIndepSet G T) :
    IsSIndepSet (G.induce S) {x : S | x.1 ∈ T} := by
  intro x hx y hy hne; rw [Set.disjoint_left]; intro z hzx hzy
  rw [mem_closedNeighborSet] at hzx hzy
  exact Set.disjoint_left.mp (hT hx hy (Subtype.coe_ne_coe.mpr hne))
    (hzx.imp (congrArg Subtype.val) id) (hzy.imp (congrArg Subtype.val) id)

/-- Two vertices have disjoint closed neighborhoods iff their extended distance is at least `3`. -/
theorem disjoint_closedNeighborSet_iff_three_le_edist (G : SimpleGraph V) (x y : V) :
    Disjoint (G.closedNeighborSet x) (G.closedNeighborSet y) ↔ 3 ≤ G.edist x y := by
  have h23 : (2 : ℕ∞) < G.edist x y ↔ 3 ≤ G.edist x y :=
    ⟨fun h ↦ by simpa [show (2 : ℕ∞) + 1 = 3 from rfl] using Order.add_one_le_of_lt h,
      fun h ↦ lt_of_lt_of_le (by decide) h⟩
  rw [← h23, two_lt_edist_iff, Set.disjoint_left]
  refine ⟨fun h ↦ ⟨fun heq ↦ h (by rw [heq]; exact G.self_mem_closedNeighborSet y)
      (G.self_mem_closedNeighborSet y), fun hadj ↦ h (Or.inr hadj)
      (G.self_mem_closedNeighborSet y), Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩,
    fun ⟨hne, hnadj, hcommon⟩ z hzx hzy ↦ ?_⟩
  · rw [mem_commonNeighbors] at hz; exact h (Or.inr hz.1) (Or.inr hz.2)
  · rcases (G.mem_closedNeighborSet x z).mp hzx with rfl | hxz <;>
      rcases (G.mem_closedNeighborSet y z).mp hzy with rfl | hyz
    · exact hne rfl
    · exact hnadj hyz.symm
    · exact hnadj hxz
    · have hz : z ∈ G.commonNeighbors x y := by rw [mem_commonNeighbors]; exact ⟨hxz, hyz⟩
      rw [hcommon] at hz; exact hz

/-- `T` is $S$-independent iff any two distinct vertices of `T` satisfy `3 ≤ G.edist x y`. -/
theorem isSIndepSet_iff_edist (G : SimpleGraph V) (T : Set V) :
    IsSIndepSet G T ↔ T.Pairwise fun x y ↦ 3 ≤ G.edist x y := by
  simp only [isSIndepSet_iff, disjoint_closedNeighborSet_iff_three_le_edist]

/-- `T` is $S$-independent iff no star subgraph contains two distinct vertices of `T`. -/
theorem isSIndepSet_iff_notMem_same_star (G : SimpleGraph V) (T : Set V) :
    IsSIndepSet G T ↔
      ∀ ⦃S : G.Subgraph⦄, S.IsStar → ∀ ⦃x y : V⦄, x ∈ T → y ∈ T →
        x ∈ S.verts → y ∈ S.verts → x = y := by
  refine ⟨fun hT S hS x y hxT hyT hxS hyS ↦ by_contra fun hne ↦ ?_,
    fun h x hxT y hyT hne ↦ Set.disjoint_left.mpr fun c hcx hcy ↦ ?_⟩
  · obtain ⟨c, _, hsub⟩ := subgraphIsStar_exists_center_verts_subset_closedNeighborSet hS
    exact Set.disjoint_left.mp (hT hxT hyT hne)
      ((mem_closedNeighborSet_comm G c x).mp (hsub hxS))
      ((mem_closedNeighborSet_comm G c y).mp (hsub hyS))
  · refine hne (h (G.isStar_fullStarSubgraph c) hxT hyT ?_ ?_) <;>
      rw [fullStarSubgraph_verts, ← closedNeighborSet_def]
    · exact (mem_closedNeighborSet_comm G c x).mpr hcx
    · exact (mem_closedNeighborSet_comm G c y).mpr hcy

/-- An $S$-independent finset has cardinality at most that of any dominating finset. -/
theorem card_le_card_of_isSIndepSet_of_isDominatingSet {G : SimpleGraph V} {T D : Finset V}
    (hT : IsSIndepSet G (T : Set V)) (hD : G.IsDominatingSet (D : Set V)) : T.card ≤ D.card := by
  classical
  let w : V → V := fun t ↦ if t ∈ D then t else if h : ∃ d ∈ D, G.Adj t d then h.choose else t
  have hw_mem : ∀ t ∈ T, w t ∈ D := fun t _ ↦ by
    dsimp only [w]; split_ifs with h1 h2
    · exact h1
    · exact h2.choose_spec.1
    · exact absurd ((G.isDominatingSet_iff (D : Set V)).mp hD t h1) h2
  have hw_cl : ∀ t ∈ T, w t ∈ G.closedNeighborSet t := fun t _ ↦ by
    dsimp only [w]; split_ifs with h1 h2
    · exact G.self_mem_closedNeighborSet t
    · exact Or.inr h2.choose_spec.2
    · exact G.self_mem_closedNeighborSet t
  refine Finset.card_le_card_of_injOn w hw_mem fun t₁ ht₁ t₂ ht₂ heq ↦ by_contra fun hne ↦ ?_
  exact Set.disjoint_left.mp (hT ht₁ ht₂ hne) (hw_cl t₁ ht₁) (heq ▸ hw_cl t₂ ht₂)

/-- An $S$-independent finset has cardinality at most that of any $\mathbb{S}$-cover. -/
theorem card_le_card_of_isSIndepSet_of_isStarCover {G : SimpleGraph V} {T : Finset V}
    {ℱ : Finset G.Subgraph} (hT : IsSIndepSet G (T : Set V)) (hℱ : IsStarCover G ℱ) :
    T.card ≤ ℱ.card :=
  let ⟨_, hD, hle⟩ := exists_isDominatingSet_of_isStarCover hℱ
  (card_le_card_of_isSIndepSet_of_isDominatingSet hT hD).trans hle

/-- The **$S$-independence number** $\alpha_S(G)$ of a finite graph `G`: the maximum cardinality
of an $S$-independent set in `G`. -/
noncomputable def sIndepNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup { k | k ≤ Fintype.card V ∧ ∃ T : Finset V, IsSIndepSet G (T : Set V) ∧ T.card = k }

lemma sIndepNumber_def [Fintype V] (G : SimpleGraph V) :
    sIndepNumber G = sSup { k | ∃ T : Finset V, IsSIndepSet G (T : Set V) ∧ T.card = k } := by
  rw [sIndepNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨T, hT, hc⟩ ↦ ⟨hc ▸ T.card_le_univ, T, hT, hc⟩⟩

/-- Every finite graph admits an $S$-independent finset achieving $\alpha_S(G)$. -/
theorem exists_isSIndepSet_card_eq_sIndepNumber [Fintype V] (G : SimpleGraph V) :
    ∃ T : Finset V, IsSIndepSet G (T : Set V) ∧ T.card = sIndepNumber G := by
  rw [sIndepNumber_def]
  exact Nat.sSup_mem (s := { k | ∃ T : Finset V, IsSIndepSet G (T : Set V) ∧ T.card = k })
    ⟨0, ∅, by simp, Finset.card_empty⟩ ⟨Fintype.card V, fun _ ⟨T, _, hc⟩ ↦ hc ▸ T.card_le_univ⟩

lemma card_le_sIndepNumber_of_isSIndepSet [Fintype V] {G : SimpleGraph V} {T : Finset V}
    (hT : IsSIndepSet G (T : Set V)) : T.card ≤ sIndepNumber G := by
  rw [sIndepNumber_def]
  exact le_csSup ⟨Fintype.card V, fun _ ⟨U, _, hc⟩ ↦ hc ▸ U.card_le_univ⟩ ⟨T, hT, rfl⟩

lemma sIndepNumber_le_card [Fintype V] (G : SimpleGraph V) : sIndepNumber G ≤ Fintype.card V :=
  let ⟨T, _, hc⟩ := exists_isSIndepSet_card_eq_sIndepNumber G; hc ▸ T.card_le_univ

lemma iso_sIndepNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : sIndepNumber G = sIndepNumber H := by
  rw [sIndepNumber_def, sIndepNumber_def]; congr 1; ext k
  refine ⟨fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨U, hU, hc⟩ ↦ ⟨U.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (iso_isSIndepSet_image_iff e (T : Set V)).mpr hT
  · simpa [Finset.coe_map] using (iso_isSIndepSet_image_iff e.symm (U : Set W)).mpr hU

@[simp] lemma sIndepNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    sIndepNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((sIndepNumber_le_card G).trans_eq Fintype.card_eq_zero)

lemma one_le_sIndepNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ sIndepNumber G :=
  let ⟨v⟩ := ‹Nonempty V›
  (Finset.card_singleton v) ▸ card_le_sIndepNumber_of_isSIndepSet (T := {v}) (by simp)

@[grind =] lemma sIndepNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    sIndepNumber G = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := one_le_sIndepNumber_of_nonempty G; omega, fun _ ↦ sIndepNumber_of_isEmpty G⟩

lemma dominationNumber_bot [Fintype V] : (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
  obtain ⟨D, hD, hcard⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
  have huniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦
    by_contra fun hv ↦ let ⟨_, _, hadj⟩ := hD v hv; (bot_adj _ _).mp hadj
  rw [← hcard, huniv, Finset.card_univ]

lemma sIndepNumber_bot [Fintype V] : sIndepNumber (⊥ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm (sIndepNumber_le_card (⊥ : SimpleGraph V)) ?_
  rw [← Finset.card_univ (α := V)]
  exact card_le_sIndepNumber_of_isSIndepSet (G := (⊥ : SimpleGraph V)) (T := Finset.univ)
    fun x _ y _ hne ↦ by simp [hne]

lemma dominationNumber_top [Fintype V] [Nonempty V] : (⊤ : SimpleGraph V).dominationNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ((⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet (S := {v}) fun u hu ↦
    ⟨v, Finset.mem_singleton_self v, by simpa using (show u ≠ v by simpa using hu)⟩).trans_eq
    (Finset.card_singleton v)

lemma sIndepNumber_top [Fintype V] [Nonempty V] : sIndepNumber (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_sIndepNumber_of_nonempty (⊤ : SimpleGraph V))
  obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber (⊤ : SimpleGraph V)
  rw [← hcard, Finset.card_le_one]; intro x hx y hy; by_contra hne
  have hxy : x ∈ (⊤ : SimpleGraph V).closedNeighborSet y := by simp
  exact Set.disjoint_left.mp (hT hx hy hne) (by simp) hxy

/-- For every finite graph `G`, $\alpha_S(G) \le \theta_S(G) = \gamma(G)$. -/
theorem sIndepNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) :
    sIndepNumber G ≤ G.dominationNumber := by
  obtain ⟨T, hT, hcardT⟩ := exists_isSIndepSet_card_eq_sIndepNumber G
  obtain ⟨D, hD, hcardD⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcardT, ← hcardD]; exact card_le_card_of_isSIndepSet_of_isDominatingSet hT hD

/-- If $\theta_S(G) \le \alpha_S(G)$, then $\theta_S(G) = \alpha_S(G)$. -/
theorem dominationNumber_eq_sIndepNumber_of_le [Fintype V] {G : SimpleGraph V}
    (h : G.dominationNumber ≤ sIndepNumber G) : G.dominationNumber = sIndepNumber G :=
  le_antisymm h (sIndepNumber_le_dominationNumber G)

end SIndependence

/-! ### 3. Disjoint-Union Additivity and Non-Monotonicity -/

section AdditivityAndNonMonotonicity

variable {V W : Type*}

private lemma closedNeighborSet_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G ⊕g H).closedNeighborSet (.inl u) = Sum.inl '' G.closedNeighborSet u := by
  ext x; rcases x with a | b <;> simp [mem_closedNeighborSet]

private lemma closedNeighborSet_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G ⊕g H).closedNeighborSet (.inr w) = Sum.inr '' H.closedNeighborSet w := by
  ext x; rcases x with a | b <;> simp [mem_closedNeighborSet]

/-- A vertex set `T` is $S$-independent in `G ⊕g H` iff its left and right preimages are
$S$-independent in `G` and `H`. -/
@[simp] theorem isSIndepSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (T : Set (V ⊕ W)) :
    IsSIndepSet (G ⊕g H) T ↔
      IsSIndepSet G (Sum.inl ⁻¹' T) ∧ IsSIndepSet H (Sum.inr ⁻¹' T) := by
  simp only [isSIndepSet_iff]
  refine ⟨fun h ↦ ⟨fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩,
    fun ⟨hG, hH⟩ x hx y hy hne ↦ ?_⟩
  · have hd := h hu₁ hu₂ fun heq ↦ hne (Sum.inl.inj heq); dsimp only at hd
    rwa [closedNeighborSet_sum_inl, closedNeighborSet_sum_inl,
      Set.disjoint_image_iff Sum.inl_injective] at hd
  · have hd := h hw₁ hw₂ fun heq ↦ hne (Sum.inr.inj heq); dsimp only at hd
    rwa [closedNeighborSet_sum_inr, closedNeighborSet_sum_inr,
      Set.disjoint_image_iff Sum.inr_injective] at hd
  · rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · rw [closedNeighborSet_sum_inl, closedNeighborSet_sum_inl,
        Set.disjoint_image_iff Sum.inl_injective]
      exact hG hx hy fun heq ↦ hne (congrArg Sum.inl heq)
    · rw [closedNeighborSet_sum_inl, closedNeighborSet_sum_inr, Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    · rw [closedNeighborSet_sum_inr, closedNeighborSet_sum_inl, Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    · rw [closedNeighborSet_sum_inr, closedNeighborSet_sum_inr,
        Set.disjoint_image_iff Sum.inr_injective]
      exact hH hx hy fun heq ↦ hne (congrArg Sum.inr heq)

theorem isSIndepSet_sum_disjSum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    IsSIndepSet (G ⊕g H) ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      IsSIndepSet G (s : Set V) ∧ IsSIndepSet H (t : Set W) := by
  rw [isSIndepSet_sum_iff,
    show Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) by ext; simp,
    show Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) by ext; simp]

/-- The $S$-independence number is additive over binary disjoint sums:
$\alpha_S(G \oplus H) = \alpha_S(G) + \alpha_S(H)$. -/
theorem sIndepNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    sIndepNumber (G ⊕g H) = sIndepNumber G + sIndepNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber (G ⊕g H)
    have hLR := (isSIndepSet_sum_iff G H (T : Set (V ⊕ W))).mp hT
    rw [show Sum.inl ⁻¹' (T : Set (V ⊕ W)) = (T.toLeft : Set V) by ext; simp,
      show Sum.inr ⁻¹' (T : Set (V ⊕ W)) = (T.toRight : Set W) by ext; simp] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := T)]
    exact Nat.add_le_add (card_le_sIndepNumber_of_isSIndepSet hLR.1)
      (card_le_sIndepNumber_of_isSIndepSet hLR.2)
  · obtain ⟨T₁, hT₁, hcard₁⟩ := exists_isSIndepSet_card_eq_sIndepNumber G
    obtain ⟨T₂, hT₂, hcard₂⟩ := exists_isSIndepSet_card_eq_sIndepNumber H
    exact (by rw [Finset.card_disjSum, hcard₁, hcard₂] :
      sIndepNumber G + sIndepNumber H = (T₁.disjSum T₂).card) ▸
      card_le_sIndepNumber_of_isSIndepSet
        ((isSIndepSet_sum_disjSum_iff G H T₁ T₂).mpr ⟨hT₁, hT₂⟩)

private lemma closedNeighborSet_sigmaGraph_mk {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (u : W i) :
    (sigmaGraph G).closedNeighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).closedNeighborSet u := by
  ext ⟨j, v⟩; simp only [mem_closedNeighborSet, Set.mem_image, Sigma.ext_iff, sigmaGraph_adj_mk]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, heq⟩ | ⟨h, hadj⟩)
    · exact ⟨u, Or.inl rfl, rfl, by simpa using heq.symm⟩
    · subst h; exact ⟨v, Or.inr (by simpa using hadj), rfl, HEq.rfl⟩
  · rintro ⟨w, hwu, rfl, heq⟩; obtain rfl := eq_of_heq heq
    exact hwu.imp (fun h ↦ ⟨rfl, by subst h; rfl⟩) fun hadj ↦ ⟨rfl, hadj⟩

/-- A vertex set `T` is $S$-independent in `sigmaGraph G` iff each fiber is $S$-independent. -/
@[simp] theorem isSIndepSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (T : Set (Σ i, W i)) :
    IsSIndepSet (sigmaGraph G) T ↔ ∀ i, IsSIndepSet (G i) (Sigma.mk i ⁻¹' T) := by
  simp only [isSIndepSet_iff]
  refine ⟨fun h i u₁ hu₁ u₂ hu₂ hne ↦ ?_, fun h ⟨i, u⟩ hx ⟨j, v⟩ hy hne ↦ ?_⟩
  · have hd := h hu₁ hu₂ fun heq ↦ hne (eq_of_heq (Sigma.ext_iff.mp heq).2); dsimp only at hd
    rwa [closedNeighborSet_sigmaGraph_mk, closedNeighborSet_sigmaGraph_mk,
      Set.disjoint_image_iff sigma_mk_injective] at hd
  · dsimp only
    rw [closedNeighborSet_sigmaGraph_mk, closedNeighborSet_sigmaGraph_mk]
    by_cases hij : i = j
    · subst hij; rw [Set.disjoint_image_iff sigma_mk_injective]
      exact h i hx hy fun heq ↦ hne (congrArg (Sigma.mk i) heq)
    · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩
      exact hij (Sigma.ext_iff.mp heq).1.symm

/-- The $S$-independence number is additive over finite indexed disjoint unions:
$\alpha_S(\bigsqcup_i G_i) = \sum_i \alpha_S(G_i)$. -/
theorem sIndepNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    sIndepNumber (sigmaGraph G) = ∑ i : ι, sIndepNumber (G i) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber (sigmaGraph G)
    have hfib := (isSIndepSet_sigmaGraph_iff G (T : Set (Σ i, W i))).mp hT
    have hsum : (Finset.univ.sigma fun i ↦
        T.preimage (Sigma.mk i) sigma_mk_injective.injOn) = T := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc sIndepNumber (sigmaGraph G) = T.card := hcard.symm
      _ = ∑ i : ι, (T.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := by
        rw [← Finset.card_sigma, hsum]
      _ ≤ ∑ i : ι, sIndepNumber (G i) := Finset.sum_le_sum fun i _ ↦ by
        have hi := hfib i
        rw [show Sigma.mk i ⁻¹' (T : Set (Σ i, W i)) =
          ((T.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (W i)) : Set (W i))
          by ext; simp] at hi
        exact card_le_sIndepNumber_of_isSIndepSet hi
  · classical
    choose f hf hcard using fun i ↦ exists_isSIndepSet_card_eq_sIndepNumber (G i)
    have hind : IsSIndepSet (sigmaGraph G)
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isSIndepSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [show Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) =
          (f i : Set (W i)) by ext; simp]; exact hf i
    exact (by simp [Finset.card_sigma, hcard] :
      (∑ i : ι, sIndepNumber (G i)) = (Finset.univ.sigma f).card) ▸
      card_le_sIndepNumber_of_isSIndepSet hind

/-- The $S$-independence number equals the sum over connected components. -/
theorem sIndepNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    sIndepNumber G = ∑ c : G.ConnectedComponent, sIndepNumber (G.induce c.supp) := by
  rw [iso_sIndepNumber_eq G.connectedComponentSigmaIso, sIndepNumber_sigmaGraph]; rfl

/-- The finite star graph $K_{1, n}$ on `Fin (n + 1)` centered at `0`. -/
def starGraphFin (n : ℕ) : SimpleGraph (Fin (n + 1)) := starGraph 0

lemma starGraphFin_def (n : ℕ) : starGraphFin n = starGraph 0 := rfl

@[simp, grind =] lemma starGraphFin_adj (n : ℕ) (u v : Fin (n + 1)) :
    (starGraphFin n).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by rw [starGraphFin_def, starGraph_adj]

/-- For every `n`, $K_{1,n}$ has $S$-independence number `1`. -/
theorem sIndepNumber_starGraphFin (n : ℕ) : sIndepNumber (starGraphFin n) = 1 := by
  refine le_antisymm ?_ (one_le_sIndepNumber_of_nonempty (starGraphFin n))
  obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber (starGraphFin n)
  rw [← hcard, Finset.card_le_one]; intro x hx y hy; by_contra hne
  have h0 : ∀ z : Fin (n + 1), (0 : Fin (n + 1)) ∈ (starGraphFin n).closedNeighborSet z :=
    fun z ↦ (mem_closedNeighborSet _ _ _).mpr
      ((eq_or_ne z 0).imp Eq.symm fun hz ↦ (starGraphFin_adj n z 0).mpr ⟨hz, Or.inr rfl⟩)
  exact Set.disjoint_left.mp (hT hx hy hne) (h0 x) (h0 y)

/-- For every `n`, $K_{1,n}$ has domination number `1`. -/
theorem dominationNumber_starGraphFin (n : ℕ) : (starGraphFin n).dominationNumber = 1 := by
  refine le_antisymm ?_ (starGraphFin n).one_le_dominationNumber_of_nonempty
  refine ((starGraphFin n).dominationNumber_le_of_isDominatingSet (S := {0}) fun u hu ↦
    ⟨0, Finset.mem_singleton_self 0, (starGraphFin_adj n u 0).mpr
      ⟨by simpa using hu, Or.inr rfl⟩⟩).trans_eq (Finset.card_singleton 0)

theorem deleteVertex_starGraphFin_zero_eq_bot (n : ℕ) : (starGraphFin n).deleteVertex 0 = ⊥ := by
  ext x y; simp [deleteVertex_adj, x.2, y.2]

private lemma card_subtype_ne_zero (n : ℕ) : Fintype.card { v : Fin (n + 1) // v ≠ 0 } = n := by
  let e : { v : Fin (n + 1) // v ≠ 0 } ≃ Fin n :=
    { toFun := fun v ↦ ⟨v.1.val - 1, by
        have hv0 : v.1.val ≠ 0 := fun h ↦ v.2 (Fin.ext h); have hlt := v.1.isLt; omega⟩
      invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      left_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have hv0 : v.1.val ≠ 0 := fun h ↦ v.2 (Fin.ext h); simp only [Fin.val_succ]; omega))
      right_inv := fun i ↦ Fin.ext (by simp) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin n)

/-- Deleting `0` from $K_{1,n}$ yields $\overline{K_n}$ with $S$-independence number `n`. -/
theorem sIndepNumber_deleteVertex_starGraphFin (n : ℕ) :
    sIndepNumber ((starGraphFin n).deleteVertex 0) = n := by
  rw [deleteVertex_starGraphFin_zero_eq_bot, sIndepNumber_bot, card_subtype_ne_zero]

/-- Deleting `0` from $K_{1,n}$ yields $\overline{K_n}$ with domination number `n`. -/
theorem dominationNumber_deleteVertex_starGraphFin (n : ℕ) :
    ((starGraphFin n).deleteVertex 0).dominationNumber = n := by
  rw [deleteVertex_starGraphFin_zero_eq_bot, dominationNumber_bot, card_subtype_ne_zero]

/-- Non-monotonicity witness on $K_{1,n}$ vs $K_{1,n} - 0$ for $n \ge 2$. -/
theorem starGraphFin_nonmonotone {n : ℕ} (hn : 2 ≤ n) :
    sIndepNumber (starGraphFin n) = 1 ∧ (starGraphFin n).dominationNumber = 1 ∧
    sIndepNumber ((starGraphFin n).deleteVertex 0) = n ∧
    ((starGraphFin n).deleteVertex 0).dominationNumber = n ∧
    sIndepNumber (starGraphFin n) < sIndepNumber ((starGraphFin n).deleteVertex 0) ∧
    (starGraphFin n).dominationNumber < ((starGraphFin n).deleteVertex 0).dominationNumber := by
  rw [sIndepNumber_starGraphFin, dominationNumber_starGraphFin,
    sIndepNumber_deleteVertex_starGraphFin, dominationNumber_deleteVertex_starGraphFin]
  exact ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩

end AdditivityAndNonMonotonicity

end Papers.arxiv_2305_03540
