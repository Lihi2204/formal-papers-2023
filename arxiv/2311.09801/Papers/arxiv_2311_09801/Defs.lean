module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navaneetha Madaparambu Rajan, "A Study of
   Abstract Elementary Classes in the context of Graphs", arXiv:2311.09801,
   https://arxiv.org/abs/2311.09801. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Types
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Core Definitions for Graph Abstract Elementary Classes

This module formalizes the foundational definitions of Navaneetha Madaparambu Rajan,
*A Study of Abstract Elementary Classes in the context of Graphs* (`arXiv:2311.09801`),
Section 2 (Definitions 2.1–2.4) together with canonical `SimpleGraph` and `FirstOrder.Language`
constructions (direct-limit unions of ordinal chains, amalgamated unions, graph joins, and
first-order / quantifier-free 1-types over parameter sets).

All declarations live strictly in `namespace Papers.arxiv_2311_09801`.
-/

namespace Papers.arxiv_2311_09801

public section

open SimpleGraph FirstOrder Cardinal Ordinal

universe u v

/-! ## Bundled Graph Models and Classes -/

/-- A bundled simple graph in universe `u`, modeling a structure of the first-order theory
`FirstOrder.Language.Theory.simpleGraph` (Section 2, Definition 2.4). -/
structure GraphModel.{w} where
  /-- Vertex set of the graph. -/
  V : Type w
  /-- Adjacency relation as a Mathlib `SimpleGraph`. -/
  graph : SimpleGraph V

/-- A class of graphs `K` equipped with a strong substructure predicate `strong G S` meaning
that the induced subgraph `G.induce S` is a strong substructure of `G` (`G[S] ⪯ G`). -/
structure GraphClass.{w} where
  /-- Membership of a graph in the class `K`. -/
  mem : ∀ {V : Type w}, SimpleGraph V → Prop
  /-- Strong substructure relation: `strong G S` means `G.induce S ⪯ G`. -/
  strong : ∀ {V : Type w}, SimpleGraph V → Set V → Prop

/-- For subsets `S ⊆ T` of a graph `G`, `StrongSub K G S T` asserts that `G[S] ⪯ G[T]`
inside `K`, i.e., `S ⊆ T` and `{x : T | (x : V) ∈ S}` is a strong subset of `G.induce T`. -/
def StrongSub (K : GraphClass.{u}) {V : Type u} (G : SimpleGraph V) (S T : Set V) : Prop :=
  S ⊆ T ∧ K.strong (G.induce T) {x : T | (x : V) ∈ S}

lemma strongSub_def (K : GraphClass.{u}) {V : Type u} (G : SimpleGraph V) (S T : Set V) :
    StrongSub K G S T = (S ⊆ T ∧ K.strong (G.induce T) {x : T | (x : V) ∈ S}) := by
  rfl

@[simp]
lemma strongSub_iff {K : GraphClass.{u}} {V : Type u} {G : SimpleGraph V} {S T : Set V} :
    StrongSub K G S T ↔ S ⊆ T ∧ K.strong (G.induce T) {x : T | (x : V) ∈ S} := by
  rfl

/-- A `K`-strong embedding `f : G ↪g H` between graphs in `K` whose image `Set.range f` is a
strong substructure of `H` (`f[G] ⪯ H`). -/
structure StrongEmb (K : GraphClass.{u}) {V W : Type u}
    (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Underlying induced-subgraph embedding. -/
  toEmbedding : G ↪g H
  /-- Domain belongs to `K`. -/
  mem_dom : K.mem G
  /-- Codomain belongs to `K`. -/
  mem_cod : K.mem H
  /-- Range is a strong substructure of `H`. -/
  strong_range : K.strong H (Set.range toEmbedding)

/-! ## Ordinal-Indexed Chains and Direct-Limit Unions -/

/-- A `⪯`-increasing continuous chain of graphs in `K` indexed by a nonempty well-ordered type `ι`
(such as `δ.ToType` for an ordinal `δ > 0`). -/
structure GraphChain (K : GraphClass.{u}) (ι : Type u)
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] where
  /-- The graph at stage `i`. -/
  models : ι → GraphModel.{u}
  /-- Every stage lies in `K`. -/
  mem_models : ∀ i, K.mem (models i).graph
  /-- Transition embeddings for `i ≤ j`. -/
  trans : ∀ {i j : ι}, i ≤ j → (models i).graph ↪g (models j).graph
  /-- Reflexivity of transition embeddings. -/
  trans_refl : ∀ (i : ι) (x : (models i).V), trans le_rfl x = x
  /-- Functoriality of transition embeddings. -/
  trans_comp : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : (models i).V),
    trans hjk (trans hij x) = trans (hij.trans hjk) x
  /-- Each transition embedding is `K`-strong. -/
  trans_strong : ∀ {i j : ι} (h : i ≤ j),
    K.strong (models j).graph (Set.range (trans h))
  /-- Continuity at limit stages. -/
  continuous : ∀ (j : ι), Order.IsSuccLimit j →
    ∀ x : (models j).V, ∃ (i : ι) (hij : i < j) (y : (models i).V), trans hij.le y = x

/-- The initial (minimum) index of a nonempty well-ordered index type `ι`. -/
noncomputable def chainMinIdx (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] : ι :=
  WellFounded.min wellFounded_lt Set.univ Set.univ_nonempty

lemma chainMinIdx_le {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (i : ι) :
    chainMinIdx ι ≤ i :=
  le_of_not_gt (WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ i))

private def chainSetoid {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι) :
    Setoid (Σ i : ι, (C.models i).V) where
  r p q := ∃ (k : ι) (hpk : p.1 ≤ k) (hqk : q.1 ≤ k), C.trans hpk p.2 = C.trans hqk q.2
  iseqv :=
    { refl := fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨k, hpk, hqk, h⟩ => ⟨k, hqk, hpk, h.symm⟩
      trans := fun {p q r} ⟨k₁, hp₁, hq₁, h₁⟩ ⟨k₂, hq₂, hr₂, h₂⟩ => by
        refine ⟨max k₁ k₂, le_trans hp₁ (le_max_left _ _), le_trans hr₂ (le_max_right _ _), ?_⟩
        calc C.trans (le_trans hp₁ (le_max_left k₁ k₂)) p.2
            = C.trans (le_max_left k₁ k₂) (C.trans hp₁ p.2) := (C.trans_comp _ _ _).symm
          _ = C.trans (le_max_left k₁ k₂) (C.trans hq₁ q.2) := by rw [h₁]
          _ = C.trans (le_trans hq₁ (le_max_left k₁ k₂)) q.2 := C.trans_comp _ _ _
          _ = C.trans (le_trans hq₂ (le_max_right k₁ k₂)) q.2 := rfl
          _ = C.trans (le_max_right k₁ k₂) (C.trans hq₂ q.2) := (C.trans_comp _ _ _).symm
          _ = C.trans (le_max_right k₁ k₂) (C.trans hr₂ r.2) := by rw [h₂]
          _ = C.trans (le_trans hr₂ (le_max_right k₁ k₂)) r.2 := C.trans_comp _ _ _ }

/-- Vertex set of the direct-limit union of a chain `C`. -/
def ChainUnionVert {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι) : Type u :=
  Quotient (chainSetoid C)

private lemma chainRel_of_le {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {i j k : ι} (hik : i ≤ k) (hjk : j ≤ k) {x : (C.models i).V} {y : (C.models j).V} :
    (chainSetoid C).r ⟨i, x⟩ ⟨j, y⟩ ↔ C.trans hik x = C.trans hjk y := by
  constructor
  · rintro ⟨m, him, hjm, hm⟩
    let l := max k m
    have hkl : k ≤ l := le_max_left _ _
    have hml : m ≤ l := le_max_right _ _
    apply (C.trans hkl).injective
    calc C.trans hkl (C.trans hik x)
        = C.trans (hik.trans hkl) x := C.trans_comp _ _ _
      _ = C.trans (him.trans hml) x := rfl
      _ = C.trans hml (C.trans him x) := (C.trans_comp _ _ _).symm
      _ = C.trans hml (C.trans hjm y) := by rw [hm]
      _ = C.trans (hjm.trans hml) y := C.trans_comp _ _ _
      _ = C.trans (hjk.trans hkl) y := rfl
      _ = C.trans hkl (C.trans hjk y) := (C.trans_comp _ _ _).symm
  · intro h
    exact ⟨k, hik, hjk, h⟩

private def chainUnionAdjAux {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    (p q : Σ i : ι, (C.models i).V) : Prop :=
  ∃ (k : ι) (hpk : p.1 ≤ k) (hqk : q.1 ≤ k),
    (C.models k).graph.Adj (C.trans hpk p.2) (C.trans hqk q.2)

private lemma chainUnionAdjAux_iff {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {i j k : ι} (hik : i ≤ k) (hjk : j ≤ k) {x : (C.models i).V} {y : (C.models j).V} :
    chainUnionAdjAux C ⟨i, x⟩ ⟨j, y⟩ ↔
      (C.models k).graph.Adj (C.trans hik x) (C.trans hjk y) := by
  constructor
  · rintro ⟨m, him, hjm, hm⟩
    let l := max k m
    have hkl : k ≤ l := le_max_left _ _
    have hml : m ≤ l := le_max_right _ _
    rw [← (C.trans hkl).map_rel_iff]
    have hiff :
        (C.models l).graph.Adj (C.trans hkl (C.trans hik x)) (C.trans hkl (C.trans hjk y)) ↔
          (C.models m).graph.Adj (C.trans him x) (C.trans hjm y) := by
      calc (C.models l).graph.Adj (C.trans hkl (C.trans hik x)) (C.trans hkl (C.trans hjk y))
          ↔ (C.models l).graph.Adj (C.trans (hik.trans hkl) x) (C.trans (hjk.trans hkl) y) := by
            rw [C.trans_comp, C.trans_comp]
        _ ↔ (C.models l).graph.Adj (C.trans (him.trans hml) x)
              (C.trans (hjm.trans hml) y) := Iff.rfl
        _ ↔ (C.models l).graph.Adj (C.trans hml (C.trans him x))
              (C.trans hml (C.trans hjm y)) := by
            rw [C.trans_comp, C.trans_comp]
        _ ↔ (C.models m).graph.Adj (C.trans him x) (C.trans hjm y) := (C.trans hml).map_rel_iff
    exact hiff.2 hm
  · intro h
    exact ⟨k, hik, hjk, h⟩

/-- The direct-limit union graph of a chain `C : GraphChain K ι`. -/
def chainUnionGraph {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι) :
    SimpleGraph (ChainUnionVert C) where
  Adj := Quotient.lift₂ (chainUnionAdjAux C) (by
    intro p₁ q₁ p₂ q₂ hp hq
    rcases hp with ⟨k₁, hp₁, hp₂, hpeq⟩
    rcases hq with ⟨k₂, hq₁, hq₂, hqeq⟩
    let k := max k₁ k₂
    have hk₁ : k₁ ≤ k := le_max_left _ _
    have hk₂ : k₂ ≤ k := le_max_right _ _
    have hp' : C.trans (hp₁.trans hk₁) p₁.2 = C.trans (hp₂.trans hk₁) p₂.2 := by
      rw [← C.trans_comp hp₁ hk₁, ← C.trans_comp hp₂ hk₁, hpeq]
    have hq' : C.trans (hq₁.trans hk₂) q₁.2 = C.trans (hq₂.trans hk₂) q₂.2 := by
      rw [← C.trans_comp hq₁ hk₂, ← C.trans_comp hq₂ hk₂, hqeq]
    apply propext
    rw [chainUnionAdjAux_iff C (hp₁.trans hk₁) (hq₁.trans hk₂),
        chainUnionAdjAux_iff C (hp₂.trans hk₁) (hq₂.trans hk₂), hp', hq'])
  symm := ⟨fun a b => by
    refine Quotient.inductionOn₂ a b (fun p q h => ?_)
    rcases h with ⟨k, hpk, hqk, hadj⟩
    exact ⟨k, hqk, hpk, hadj.symm⟩⟩
  loopless := ⟨fun a => by
    refine Quotient.inductionOn a (fun p h => ?_)
    rcases h with ⟨k, hpk, _, hadj⟩
    exact (C.models k).graph.loopless.irrefl _ hadj⟩

/-- Canonical embedding of stage `i` into the direct-limit union `chainUnionGraph C`. -/
def chainUnionOf {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι) (i : ι) :
    (C.models i).graph ↪g chainUnionGraph C where
  toFun x := Quotient.mk (chainSetoid C) ⟨i, x⟩
  inj' x y h := by
    have hr : (chainSetoid C).r ⟨i, x⟩ ⟨i, y⟩ := Quotient.exact h
    rw [chainRel_of_le C le_rfl le_rfl, C.trans_refl, C.trans_refl] at hr
    exact hr
  map_rel_iff' {x y} := by
    change chainUnionAdjAux C ⟨i, x⟩ ⟨i, y⟩ ↔ _
    rw [chainUnionAdjAux_iff C le_rfl le_rfl, C.trans_refl, C.trans_refl]

@[simp]
lemma chainUnionOf_trans {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {i j : ι} (hij : i ≤ j) (x : (C.models i).V) :
    chainUnionOf C j (C.trans hij x) = chainUnionOf C i x := by
  apply Quotient.sound
  exact ⟨j, le_rfl, hij, C.trans_refl j _⟩

lemma exists_chainUnionOf {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    (z : ChainUnionVert C) : ∃ (i : ι) (x : (C.models i).V), chainUnionOf C i x = z :=
  Quotient.inductionOn z (fun p => ⟨p.1, p.2, rfl⟩)

lemma chainUnionOf_eq_iff {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {i j k : ι} (hik : i ≤ k) (hjk : j ≤ k) {x : (C.models i).V} {y : (C.models j).V} :
    chainUnionOf C i x = chainUnionOf C j y ↔ C.trans hik x = C.trans hjk y := by
  constructor
  · intro h
    exact (chainRel_of_le C hik hjk).1 (Quotient.exact h)
  · intro h
    exact Quotient.sound ((chainRel_of_le C hik hjk).2 h)

/-- Universal property of `chainUnionGraph C`: a compatible cocone of embeddings into `N`
induces a unique embedding `chainUnionGraph C ↪g N`. -/
def chainUnionLift {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {W : Type u} {N : SimpleGraph W}
    (g : ∀ i : ι, (C.models i).graph ↪g N)
    (hcompat : ∀ {i j : ι} (hij : i ≤ j) (x : (C.models i).V), g j (C.trans hij x) = g i x) :
    chainUnionGraph C ↪g N where
  toFun := Quotient.lift (fun p => g p.1 p.2) (by
    rintro p q ⟨k, hpk, hqk, h⟩
    rw [← hcompat hpk, ← hcompat hqk, h])
  inj' := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q h => ?_)
    let k := max p.1 q.1
    have hpk : p.1 ≤ k := le_max_left _ _
    have hqk : q.1 ≤ k := le_max_right _ _
    apply Quotient.sound
    refine ⟨k, hpk, hqk, (g k).injective ?_⟩
    rw [hcompat hpk, hcompat hqk]
    exact h
  map_rel_iff' := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    let k := max p.1 q.1
    have hpk : p.1 ≤ k := le_max_left _ _
    have hqk : q.1 ≤ k := le_max_right _ _
    change N.Adj (g p.1 p.2) (g q.1 q.2) ↔ chainUnionAdjAux C p q
    rw [chainUnionAdjAux_iff C hpk hqk, ← (g k).map_rel_iff, hcompat hpk, hcompat hqk]

@[simp]
lemma chainUnionLift_of {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {W : Type u} {N : SimpleGraph W}
    (g : ∀ i : ι, (C.models i).graph ↪g N)
    (hcompat : ∀ {i j : ι} (hij : i ≤ j) (x : (C.models i).V), g j (C.trans hij x) = g i x)
    (i : ι) (x : (C.models i).V) :
    chainUnionLift C g hcompat (chainUnionOf C i x) = g i x := by
  rfl

lemma range_chainUnionLift {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {W : Type u} {N : SimpleGraph W}
    (g : ∀ i : ι, (C.models i).graph ↪g N)
    (hcompat : ∀ {i j : ι} (hij : i ≤ j) (x : (C.models i).V), g j (C.trans hij x) = g i x) :
    Set.range (chainUnionLift C g hcompat) = ⋃ i : ι, Set.range (g i) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    rcases exists_chainUnionOf C z with ⟨i, x, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, x, rfl⟩
  · intro hw
    rcases Set.mem_iUnion.1 hw with ⟨i, x, rfl⟩
    exact ⟨chainUnionOf C i x, rfl⟩

/-- Constructor for a `GraphChain` from a monotone continuous family of subsets of `N`. -/
def mkSubsetChain (K : GraphClass.{u}) {V : Type u} (N : SimpleGraph V)
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (S : ι → Set V)
    (hmono : Monotone S)
    (hmem : ∀ i, K.mem (N.induce (S i)))
    (hstrong : ∀ {i j : ι}, i ≤ j → K.strong (N.induce (S j)) {x : S j | (x : V) ∈ S i})
    (hcont : ∀ j, Order.IsSuccLimit j → S j = ⋃ i < j, S i) :
    GraphChain K ι where
  models i := ⟨S i, N.induce (S i)⟩
  mem_models := hmem
  trans hij :=
    { toFun := Set.inclusion (hmono hij)
      inj' := Set.inclusion_injective (hmono hij)
      map_rel_iff' := Iff.rfl }
  trans_refl _ _ := rfl
  trans_comp _ _ _ := rfl
  trans_strong {i j} hij := by
    have hrange :
        Set.range (Set.inclusion (hmono hij)) = {x : S j | (x : V) ∈ S i} := by
      ext ⟨v, hv⟩
      simp only [Set.mem_range, Set.inclusion, Set.mem_ofPred_eq, Subtype.mk.injEq]
      exact ⟨fun ⟨⟨u, hu⟩, h⟩ => h ▸ hu, fun h => ⟨⟨v, h⟩, rfl⟩⟩
    change K.strong (N.induce (S j)) (Set.range (Set.inclusion (hmono hij)))
    rw [hrange]
    exact hstrong hij
  continuous j hj x := by
    have hx : (x : V) ∈ ⋃ i < j, S i := by rw [← hcont j hj]; exact x.2
    rcases Set.mem_iUnion₂.1 hx with ⟨i, hij, hxi⟩
    exact ⟨i, hij, ⟨x.1, hxi⟩, rfl⟩

/-- Canonical induced-subgraph embedding `N.induce S ↪g N`. -/
def induceEmb {V : Type*} (N : SimpleGraph V) (S : Set V) : N.induce S ↪g N where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma induceEmb_apply {V : Type*} (N : SimpleGraph V) (S : Set V) (x : S) :
    induceEmb N S x = x.1 := by
  rfl

@[simp]
lemma range_induceEmb {V : Type*} (N : SimpleGraph V) (S : Set V) :
    Set.range (induceEmb N S) = S := by
  ext v
  exact ⟨fun ⟨⟨_, ha⟩, h⟩ => h ▸ ha, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩

/-- The direct-limit union of `mkSubsetChain` embeds onto `⋃ i, S i` inside `N`. -/
def mkSubsetChainLift (K : GraphClass.{u}) {V : Type u} (N : SimpleGraph V)
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (S : ι → Set V) (hmono : Monotone S) (hmem : ∀ i, K.mem (N.induce (S i)))
    (hstrong : ∀ {i j : ι}, i ≤ j → K.strong (N.induce (S j)) {x : S j | (x : V) ∈ S i})
    (hcont : ∀ j, Order.IsSuccLimit j → S j = ⋃ i < j, S i) :
    chainUnionGraph (mkSubsetChain K N S hmono hmem hstrong hcont) ↪g N :=
  chainUnionLift (mkSubsetChain K N S hmono hmem hstrong hcont)
    (fun i => induceEmb N (S i))
    (fun _ _ => rfl)

lemma range_mkSubsetChainLift (K : GraphClass.{u}) {V : Type u} (N : SimpleGraph V)
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (S : ι → Set V) (hmono : Monotone S) (hmem : ∀ i, K.mem (N.induce (S i)))
    (hstrong : ∀ {i j : ι}, i ≤ j → K.strong (N.induce (S j)) {x : S j | (x : V) ∈ S i})
    (hcont : ∀ j, Order.IsSuccLimit j → S j = ⋃ i < j, S i) :
    Set.range (mkSubsetChainLift K N S hmono hmem hstrong hcont) = ⋃ i : ι, S i := by
  refine (range_chainUnionLift (mkSubsetChain K N S hmono hmem hstrong hcont)
    (fun i => induceEmb N (S i)) (fun _ _ => rfl)).trans ?_
  congr 1
  funext i
  exact range_induceEmb N (S i)

/-- Isomorphism between `chainUnionGraph` of a subset chain and `N.induce (⋃ i, S i)`. -/
noncomputable def mkSubsetChainIso (K : GraphClass.{u}) {V : Type u} (N : SimpleGraph V)
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (S : ι → Set V) (hmono : Monotone S) (hmem : ∀ i, K.mem (N.induce (S i)))
    (hstrong : ∀ {i j : ι}, i ≤ j → K.strong (N.induce (S j)) {x : S j | (x : V) ∈ S i})
    (hcont : ∀ j, Order.IsSuccLimit j → S j = ⋃ i < j, S i) :
    chainUnionGraph (mkSubsetChain K N S hmono hmem hstrong hcont) ≃g N.induce (⋃ i : ι, S i) :=
  let f := mkSubsetChainLift K N S hmono hmem hstrong hcont
  let hr := range_mkSubsetChainLift K N S hmono hmem hstrong hcont
  { toEquiv := Equiv.ofBijective
      (fun z => ⟨f z, hr ▸ Set.mem_range_self z⟩)
      ⟨fun _ _ h => f.injective (congrArg Subtype.val h),
       fun ⟨_, hv⟩ => by
         rcases hr ▸ hv with ⟨z, hz⟩
         exact ⟨z, Subtype.ext hz⟩⟩
    map_rel_iff' := by
      intro z₁ z₂
      exact f.map_rel_iff }

/-! ## AEC Axioms, AP, JEP, NMM, and Universal Classes (Section 2, Defs 2.1–2.3) -/

/-- Axiom (1) of Definition 2.1: closure under graph isomorphisms. -/
def IsoClosed (K : GraphClass.{u}) : Prop :=
  (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
    K.mem G → Nonempty (G ≃g H) → K.mem H) ∧
  (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (e : G ≃g H), K.strong G S → K.strong H (e '' S))

/-- Axiom (2) of Definition 2.1: `⪯` is a partial order on `K` included in `⊆`. -/
def IsStrongPartialOrder (K : GraphClass.{u}) : Prop :=
  (∀ {V : Type u} {G : SimpleGraph V} {S : Set V},
    K.strong G S → K.mem (G.induce S) ∧ K.mem G) ∧
  (∀ {V : Type u} {G : SimpleGraph V}, K.mem G → K.strong G Set.univ) ∧
  (∀ {V : Type u} {G : SimpleGraph V} {S T : Set V},
    S ⊆ T → K.strong (G.induce T) {x : T | (x : V) ∈ S} → K.strong G T → K.strong G S)

/-- Axiom (3)(a) of Definition 2.1: Tarski–Vaught closure under unions of increasing
continuous chains. -/
def TarskiVaughtUnion (K : GraphClass.{u}) : Prop :=
  ∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι),
    K.mem (chainUnionGraph C) ∧
    K.strong (chainUnionGraph C) (Set.range (chainUnionOf C (chainMinIdx ι)))

/-- Axiom (3)(b) of Definition 2.1: Smoothness. -/
def Smoothness (K : GraphClass.{u}) : Prop :=
  ∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {W : Type u} {N : SimpleGraph W}
    (g : ∀ i : ι, (C.models i).graph ↪g N)
    (hcompat : ∀ {i j : ι} (hij : i ≤ j) (x : (C.models i).V), g j (C.trans hij x) = g i x),
    K.mem N →
    (∀ i : ι, K.strong N (Set.range (g i))) →
    K.strong N (Set.range (chainUnionLift C g hcompat))

/-- Axiom (4) of Definition 2.1: Coherence. -/
def Coherence (K : GraphClass.{u}) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} {S T : Set V},
    S ⊆ T → K.strong G S → K.strong G T → K.strong (G.induce T) {x : T | (x : V) ∈ S}

/-- Strong coherence (Section 5): `M₀ ⊆ M₁ ⊆ M₂` and `M₀ ⪯ M₂` implies `M₀ ⪯ M₁`
(without assuming `M₁ ⪯ M₂`). -/
def StrongCoherence (K : GraphClass.{u}) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} {S T : Set V},
    S ⊆ T → K.mem (G.induce T) → K.strong G S → K.strong (G.induce T) {x : T | (x : V) ∈ S}

/-- Axiom (5) of Definition 2.1: `lam` is a Löwenheim–Skolem–Tarski bound for `K`. -/
def IsLSTBound (K : GraphClass.{u}) (lam : Cardinal.{u}) : Prop :=
  ∀ {V : Type u} (N : SimpleGraph V), K.mem N → ∀ A : Set V,
    ∃ S : Set V, A ⊆ S ∧ K.strong N S ∧ #S ≤ lam + #A

/-- Existence of a Löwenheim–Skolem–Tarski number (Axiom (5) of Definition 2.1). -/
def HasLST (K : GraphClass.{u}) : Prop :=
  ∃ lam : Cardinal.{u}, IsLSTBound K lam

/-- The Löwenheim–Skolem–Tarski number `LST(K, ⪯)` as the least LST bound (Definition 2.1(5)). -/
noncomputable def lstNumber (K : GraphClass.{u}) : Cardinal.{u} :=
  sInf {lam : Cardinal.{u} | IsLSTBound K lam}

/-- Definition 2.1 (Abstract Elementary Class, `main.tex:306–320`). -/
structure IsAEC (K : GraphClass.{u}) : Prop where
  isoClosed : IsoClosed K
  isPartialOrder : IsStrongPartialOrder K
  tarskiVaughtUnion : TarskiVaughtUnion K
  smoothness : Smoothness K
  coherence : Coherence K
  hasLST : HasLST K

/-- Definition 2.2 (Amalgamation Property on `K`, `main.tex:324–336`). -/
def HasAP (K : GraphClass.{u}) : Prop :=
  ∀ {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : StrongEmb K M₀ M₁) (e₂ : StrongEmb K M₀ M₂),
    ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃) (f₁ : StrongEmb K M₁ M₃) (f₂ : StrongEmb K M₂ M₃),
      ∀ x : V₀, f₁.toEmbedding (e₁.toEmbedding x) = f₂.toEmbedding (e₂.toEmbedding x)

/-- Definition 2.2 (Amalgamation Property on `K_λ`, models of cardinality `λ`). -/
def HasAPAt (K : GraphClass.{u}) (lam : Cardinal.{u}) : Prop :=
  ∀ {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : StrongEmb K M₀ M₁) (e₂ : StrongEmb K M₀ M₂),
    #V₀ = lam → #V₁ = lam → #V₂ = lam →
    ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃) (f₁ : StrongEmb K M₁ M₃) (f₂ : StrongEmb K M₂ M₃),
      #V₃ = lam ∧
      ∀ x : V₀, f₁.toEmbedding (e₁.toEmbedding x) = f₂.toEmbedding (e₂.toEmbedding x)

/-- Definition 2.2 (Disjoint Amalgamation Property, `main.tex:335`). -/
def HasDisjointAP (K : GraphClass.{u}) : Prop :=
  ∀ {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : StrongEmb K M₀ M₁) (e₂ : StrongEmb K M₀ M₂),
    ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃) (f₁ : StrongEmb K M₁ M₃) (f₂ : StrongEmb K M₂ M₃),
      (∀ x : V₀, f₁.toEmbedding (e₁.toEmbedding x) = f₂.toEmbedding (e₂.toEmbedding x)) ∧
      Set.range f₁.toEmbedding ∩ Set.range f₂.toEmbedding =
        Set.range (f₁.toEmbedding.comp e₁.toEmbedding)

/-- Definition 2.3 (Joint Embedding Property on `K`, `main.tex:338–340`). -/
def HasJEP (K : GraphClass.{u}) : Prop :=
  ∀ {V₁ V₂ : Type u} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂},
    K.mem M₁ → K.mem M₂ →
    ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃),
      Nonempty (StrongEmb K M₁ M₃) ∧ Nonempty (StrongEmb K M₂ M₃)

/-- Definition 2.3 (Joint Embedding Property on `K_λ`). -/
def HasJEPAt (K : GraphClass.{u}) (lam : Cardinal.{u}) : Prop :=
  ∀ {V₁ V₂ : Type u} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂},
    K.mem M₁ → K.mem M₂ → #V₁ = lam → #V₂ = lam →
    ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃),
      #V₃ = lam ∧ Nonempty (StrongEmb K M₁ M₃) ∧ Nonempty (StrongEmb K M₂ M₃)

/-- No Maximal Models (Proposition 2.6, `main.tex:367`): every model in `K` admits a proper
strong extension in `K`. -/
def HasNoMaximalModels (K : GraphClass.{u}) : Prop :=
  ∀ {V : Type u} {M : SimpleGraph V}, K.mem M →
    ∃ (W : Type u) (N : SimpleGraph W) (f : StrongEmb K M N),
      Set.range f.toEmbedding ≠ Set.univ

/-- Universal class of graphs (Proposition 2.8, `main.tex:379–384`): closed under isomorphisms,
induced subgraphs, and unions of `⊆`-increasing chains. -/
def IsUniversalClass (P : ∀ {V : Type u}, SimpleGraph V → Prop) : Prop :=
  (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, P G → Nonempty (G ≃g H) → P H) ∧
  (∀ {V : Type u} {G : SimpleGraph V} (S : Set V), P G → P (G.induce S)) ∧
  (∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (C : GraphChain ⟨P, fun G S => P (G.induce S) ∧ P G⟩ ι), P (chainUnionGraph C))

lemma isoClosed_iff {K : GraphClass.{u}} :
    IsoClosed K ↔
      (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
        K.mem G → Nonempty (G ≃g H) → K.mem H) ∧
      (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
        (e : G ≃g H), K.strong G S → K.strong H (e '' S)) := by rfl

lemma isStrongPartialOrder_iff {K : GraphClass.{u}} :
    IsStrongPartialOrder K ↔
      (∀ {V : Type u} {G : SimpleGraph V} {S : Set V},
        K.strong G S → K.mem (G.induce S) ∧ K.mem G) ∧
      (∀ {V : Type u} {G : SimpleGraph V}, K.mem G → K.strong G Set.univ) ∧
      (∀ {V : Type u} {G : SimpleGraph V} {S T : Set V},
        S ⊆ T → K.strong (G.induce T) {x : T | (x : V) ∈ S} → K.strong G T → K.strong G S) := by
  rfl

lemma tarskiVaughtUnion_iff {K : GraphClass.{u}} :
    TarskiVaughtUnion K ↔
      ∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι),
        K.mem (chainUnionGraph C) ∧
        K.strong (chainUnionGraph C) (Set.range (chainUnionOf C (chainMinIdx ι))) := by rfl

lemma smoothness_iff {K : GraphClass.{u}} :
    Smoothness K ↔
      ∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
        {W : Type u} {N : SimpleGraph W}
        (g : ∀ i : ι, (C.models i).graph ↪g N)
        (hcompat : ∀ {i j : ι} (hij : i ≤ j) (x : (C.models i).V),
          g j (C.trans hij x) = g i x),
        K.mem N → (∀ i : ι, K.strong N (Set.range (g i))) →
        K.strong N (Set.range (chainUnionLift C g hcompat)) := by rfl

lemma coherence_iff {K : GraphClass.{u}} :
    Coherence K ↔
      ∀ {V : Type u} {G : SimpleGraph V} {S T : Set V},
        S ⊆ T → K.strong G S → K.strong G T → K.strong (G.induce T) {x : T | (x : V) ∈ S} := by
  rfl

lemma strongCoherence_iff {K : GraphClass.{u}} :
    StrongCoherence K ↔
      ∀ {V : Type u} {G : SimpleGraph V} {S T : Set V},
        S ⊆ T → K.mem (G.induce T) → K.strong G S →
        K.strong (G.induce T) {x : T | (x : V) ∈ S} := by rfl

lemma isLSTBound_iff {K : GraphClass.{u}} {lam : Cardinal.{u}} :
    IsLSTBound K lam ↔
      ∀ {V : Type u} (N : SimpleGraph V), K.mem N → ∀ A : Set V,
        ∃ S : Set V, A ⊆ S ∧ K.strong N S ∧ #S ≤ lam + #A := by rfl

lemma hasLST_iff {K : GraphClass.{u}} :
    HasLST K ↔ ∃ lam : Cardinal.{u}, IsLSTBound K lam := by rfl

lemma lstNumber_def (K : GraphClass.{u}) :
    lstNumber K = sInf {lam : Cardinal.{u} | IsLSTBound K lam} := by rfl

lemma hasAP_iff {K : GraphClass.{u}} :
    HasAP K ↔
      ∀ {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
        (e₁ : StrongEmb K M₀ M₁) (e₂ : StrongEmb K M₀ M₂),
        ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃) (f₁ : StrongEmb K M₁ M₃) (f₂ : StrongEmb K M₂ M₃),
          ∀ x : V₀, f₁.toEmbedding (e₁.toEmbedding x) = f₂.toEmbedding (e₂.toEmbedding x) := by
  rfl

lemma hasAPAt_iff {K : GraphClass.{u}} {lam : Cardinal.{u}} :
    HasAPAt K lam ↔
      ∀ {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
        (e₁ : StrongEmb K M₀ M₁) (e₂ : StrongEmb K M₀ M₂),
        #V₀ = lam → #V₁ = lam → #V₂ = lam →
        ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃) (f₁ : StrongEmb K M₁ M₃) (f₂ : StrongEmb K M₂ M₃),
          #V₃ = lam ∧
          ∀ x : V₀, f₁.toEmbedding (e₁.toEmbedding x) = f₂.toEmbedding (e₂.toEmbedding x) := by
  rfl

lemma hasDisjointAP_iff {K : GraphClass.{u}} :
    HasDisjointAP K ↔
      ∀ {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
        (e₁ : StrongEmb K M₀ M₁) (e₂ : StrongEmb K M₀ M₂),
        ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃) (f₁ : StrongEmb K M₁ M₃) (f₂ : StrongEmb K M₂ M₃),
          (∀ x : V₀, f₁.toEmbedding (e₁.toEmbedding x) = f₂.toEmbedding (e₂.toEmbedding x)) ∧
          Set.range f₁.toEmbedding ∩ Set.range f₂.toEmbedding =
            Set.range (f₁.toEmbedding.comp e₁.toEmbedding) := by rfl

lemma hasJEP_iff {K : GraphClass.{u}} :
    HasJEP K ↔
      ∀ {V₁ V₂ : Type u} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂},
        K.mem M₁ → K.mem M₂ →
        ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃),
          Nonempty (StrongEmb K M₁ M₃) ∧ Nonempty (StrongEmb K M₂ M₃) := by rfl

lemma hasJEPAt_iff {K : GraphClass.{u}} {lam : Cardinal.{u}} :
    HasJEPAt K lam ↔
      ∀ {V₁ V₂ : Type u} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂},
        K.mem M₁ → K.mem M₂ → #V₁ = lam → #V₂ = lam →
        ∃ (V₃ : Type u) (M₃ : SimpleGraph V₃),
          #V₃ = lam ∧ Nonempty (StrongEmb K M₁ M₃) ∧ Nonempty (StrongEmb K M₂ M₃) := by rfl

lemma hasNoMaximalModels_iff {K : GraphClass.{u}} :
    HasNoMaximalModels K ↔
      ∀ {V : Type u} {M : SimpleGraph V}, K.mem M →
        ∃ (W : Type u) (N : SimpleGraph W) (f : StrongEmb K M N),
          Set.range f.toEmbedding ≠ Set.univ := by rfl

lemma isUniversalClass_iff {P : ∀ {V : Type u}, SimpleGraph V → Prop} :
    IsUniversalClass P ↔
      (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, P G → Nonempty (G ≃g H) → P H) ∧
      (∀ {V : Type u} {G : SimpleGraph V} (S : Set V), P G → P (G.induce S)) ∧
      (∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
        (C : GraphChain ⟨P, fun G S => P (G.induce S) ∧ P G⟩ ι), P (chainUnionGraph C)) := by rfl

/-! ## Section 2 Graph Relations (Definition 2.4, `main.tex:347–355`) -/

/-- Induced subgraph class `(P, ⊆)` where every induced subgraph in `P` is strong. -/
def inducedClass (P : ∀ {V : Type u}, SimpleGraph V → Prop) : GraphClass.{u} where
  mem := P
  strong G S := P (G.induce S) ∧ P G

@[simp]
lemma inducedClass_mem {P : ∀ {V : Type u}, SimpleGraph V → Prop} {V : Type u}
    {G : SimpleGraph V} : (inducedClass P).mem G ↔ P G := by
  rfl

@[simp]
lemma inducedClass_strong {P : ∀ {V : Type u}, SimpleGraph V → Prop} {V : Type u}
    {G : SimpleGraph V} {S : Set V} :
    (inducedClass P).strong G S ↔ P (G.induce S) ∧ P G := by
  rfl

/-- Literal binary relation `G₁ ⪯ G₂` from Definition 2.4 (`main.tex:353–354`):
for every `x ∈ V \ S` there exists `y ∈ S` in the same connected component of `G`, and
for any `y, z ∈ S` in the same connected component of `G` they are in the same connected
component of `G.induce S`. -/
def CompPreservingStrong {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  (∀ x : V, x ∉ S → ∃ y ∈ S, G.Reachable x y) ∧
  (∀ y : S, ∀ z : S, G.Reachable y.1 z.1 → (G.induce S).Reachable y z)

lemma compPreservingStrong_def {V : Type u} (G : SimpleGraph V) (S : Set V) :
    CompPreservingStrong G S =
      ((∀ x : V, x ∉ S → ∃ y ∈ S, G.Reachable x y) ∧
       (∀ y : S, ∀ z : S, G.Reachable y.1 z.1 → (G.induce S).Reachable y z)) := by
  rfl

@[simp]
lemma compPreservingStrong_iff {V : Type u} {G : SimpleGraph V} {S : Set V} :
    CompPreservingStrong G S ↔
      (∀ x : V, x ∉ S → ∃ y ∈ S, G.Reachable x y) ∧
      (∀ y : S, ∀ z : S, G.Reachable y.1 z.1 → (G.induce S).Reachable y z) := by
  rfl

/-- Component-non-merging relation (sharp repair of Definition 2.4): keeps only the injectivity
clause on connected components, allowing new connected components outside `S`. -/
def CompNonMergingStrong {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ y : S, ∀ z : S, G.Reachable y.1 z.1 → (G.induce S).Reachable y z

@[simp]
lemma compNonMergingStrong_iff {V : Type u} {G : SimpleGraph V} {S : Set V} :
    CompNonMergingStrong G S ↔
      ∀ y : S, ∀ z : S, G.Reachable y.1 z.1 → (G.induce S).Reachable y z := by
  rfl

/-- The class `K^G` of all graphs with the literal relation `⪯` of Definition 2.4. -/
def allGraphsCompPreserving : GraphClass.{u} where
  mem _ := True
  strong G S := CompPreservingStrong G S

/-- The class of all nonempty graphs with the literal relation `⪯` of Definition 2.4. -/
def nonemptyGraphsCompPreserving : GraphClass.{u} where
  mem {V} _ := Nonempty V
  strong {V} G S := Nonempty S ∧ Nonempty V ∧ CompPreservingStrong G S

/-- The class `K^G` of all graphs with the repaired component-non-merging relation. -/
def allGraphsCompNonMerging : GraphClass.{u} where
  mem _ := True
  strong G S := CompNonMergingStrong G S

/-- The class `K^G` of all graphs with the induced subgraph relation `⊆`. -/
def allGraphsInduced : GraphClass.{u} :=
  inducedClass (fun _ => True)

@[simp] lemma allGraphsCompPreserving_mem {V : Type u} {G : SimpleGraph V} :
    allGraphsCompPreserving.mem G ↔ True := by rfl

@[simp] lemma allGraphsCompPreserving_strong {V : Type u} {G : SimpleGraph V} {S : Set V} :
    allGraphsCompPreserving.strong G S ↔ CompPreservingStrong G S := by rfl

@[simp] lemma nonemptyGraphsCompPreserving_mem {V : Type u} {G : SimpleGraph V} :
    nonemptyGraphsCompPreserving.mem G ↔ Nonempty V := by rfl

@[simp] lemma nonemptyGraphsCompPreserving_strong {V : Type u} {G : SimpleGraph V} {S : Set V} :
    nonemptyGraphsCompPreserving.strong G S ↔
      Nonempty S ∧ Nonempty V ∧ CompPreservingStrong G S := by rfl

@[simp] lemma allGraphsCompNonMerging_mem {V : Type u} {G : SimpleGraph V} :
    allGraphsCompNonMerging.mem G ↔ True := by rfl

@[simp] lemma allGraphsCompNonMerging_strong {V : Type u} {G : SimpleGraph V} {S : Set V} :
    allGraphsCompNonMerging.strong G S ↔ CompNonMergingStrong G S := by rfl

@[simp] lemma allGraphsInduced_mem {V : Type u} {G : SimpleGraph V} :
    allGraphsInduced.mem G ↔ True := by rfl

@[simp] lemma allGraphsInduced_strong {V : Type u} {G : SimpleGraph V} {S : Set V} :
    allGraphsInduced.strong G S ↔ True := by
  change (True ∧ True) ↔ True
  simp

/-! ## Graph Constructions: Join and Amalgamated Union -/

/-- Graph join `G ∨g H` on `V ⊕ W`: disjoint union with all edges between `V` and `W`. -/
def graphJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl v₁, .inl v₂ => G.Adj v₁ v₂
    | .inr w₁, .inr w₂ => H.Adj w₁ w₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact G.symm.symm _ _ h
    · trivial
    · trivial
    · exact H.symm.symm _ _ h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact G.loopless.irrefl _ h
    · exact H.loopless.irrefl _ h⟩

@[simp] lemma graphJoin_adj_inl_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₁ v₂ : V} : (graphJoin G H).Adj (.inl v₁) (.inl v₂) ↔ G.Adj v₁ v₂ := by rfl

@[simp] lemma graphJoin_adj_inr_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {w₁ w₂ : W} : (graphJoin G H).Adj (.inr w₁) (.inr w₂) ↔ H.Adj w₁ w₂ := by rfl

@[simp] lemma graphJoin_adj_inl_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} : (graphJoin G H).Adj (.inl v) (.inr w) := by trivial

@[simp] lemma graphJoin_adj_inr_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {w : W} {v : V} : (graphJoin G H).Adj (.inr w) (.inl v) := by trivial

/-- Embedding of `G` as the left summand of `graphJoin G H`. -/
def graphJoinInl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G ↪g graphJoin G H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Embedding of `H` as the right summand of `graphJoin G H`. -/
def graphJoinInr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    H ↪g graphJoin G H where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

@[simp] lemma graphJoinInl_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    graphJoinInl G H v = Sum.inl v := by rfl

@[simp] lemma graphJoinInr_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    graphJoinInr G H w = Sum.inr w := by rfl

/-- Vertex set of the free amalgamated union of `M₁` and `M₂` over `M₀`:
`V₁ ⊕ {y : V₂ // y ∉ Set.range e₂}`. -/
abbrev AmalgamVert {V₀ V₂ : Type u} (V₁ : Type u) {M₀ : SimpleGraph V₀}
    {M₂ : SimpleGraph V₂} (e₂ : M₀ ↪g M₂) : Type u :=
  V₁ ⊕ {y : V₂ // y ∉ Set.range e₂}

/-- Right injection from `V₂` into `AmalgamVert V₁ e₂`, mapping `e₂ x ↦ inl (e₁ x)`. -/
noncomputable def amalgamInrFun {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) (y : V₂) : AmalgamVert V₁ e₂ :=
  let _ := Classical.dec (y ∈ Set.range e₂)
  if h : y ∈ Set.range e₂ then Sum.inl (e₁ h.choose) else Sum.inr ⟨y, h⟩

lemma amalgamInrFun_apply_eq {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) (x : V₀) :
    amalgamInrFun e₁ e₂ (e₂ x) = Sum.inl (e₁ x) := by
  unfold amalgamInrFun
  split_ifs with h
  · exact congrArg (fun z => Sum.inl (e₁ z)) (e₂.injective h.choose_spec)
  · exact absurd ⟨x, rfl⟩ h

lemma amalgamInrFun_apply_notMem {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) {y : V₂} (hy : y ∉ Set.range e₂) :
    amalgamInrFun e₁ e₂ y = Sum.inr ⟨y, hy⟩ := by
  unfold amalgamInrFun
  split_ifs
  rfl

/-- Free amalgamated union graph `M₁ ∪_{M₀} M₂` (no edges between `V₁ \ e₁(V₀)` and
`V₂ \ e₂(V₀)`). -/
def amalgamGraph {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) : SimpleGraph (AmalgamVert V₁ e₂) where
  Adj
    | .inl u, .inl v => M₁.Adj u v
    | .inr y₁, .inr y₂ => M₂.Adj y₁.1 y₂.1
    | .inl u, .inr y => ∃ x : V₀, e₁ x = u ∧ M₂.Adj (e₂ x) y.1
    | .inr y, .inl u => ∃ x : V₀, e₁ x = u ∧ M₂.Adj y.1 (e₂ x)
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact M₁.symm.symm _ _ h
    · rcases h with ⟨x, hx, hadj⟩
      exact ⟨x, hx, M₂.symm.symm _ _ hadj⟩
    · rcases h with ⟨x, hx, hadj⟩
      exact ⟨x, hx, M₂.symm.symm _ _ hadj⟩
    · exact M₂.symm.symm _ _ h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact M₁.loopless.irrefl _ h
    · exact M₂.loopless.irrefl _ h⟩

@[simp]
lemma amalgamGraph_adj_inl_inl {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) {u v : V₁} :
    (amalgamGraph e₁ e₂).Adj (.inl u) (.inl v) ↔ M₁.Adj u v := by rfl

@[simp]
lemma amalgamGraph_adj_inr_inr {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) {y₁ y₂ : {y : V₂ // y ∉ Set.range e₂}} :
    (amalgamGraph e₁ e₂).Adj (.inr y₁) (.inr y₂) ↔ M₂.Adj y₁.1 y₂.1 := by rfl

@[simp]
lemma amalgamGraph_adj_inl_inr {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) {u : V₁} {y : {y : V₂ // y ∉ Set.range e₂}} :
    (amalgamGraph e₁ e₂).Adj (.inl u) (.inr y) ↔ ∃ x : V₀, e₁ x = u ∧ M₂.Adj (e₂ x) y.1 := by rfl

@[simp]
lemma amalgamGraph_adj_inr_inl {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) {y : {y : V₂ // y ∉ Set.range e₂}} {u : V₁} :
    (amalgamGraph e₁ e₂).Adj (.inr y) (.inl u) ↔ ∃ x : V₀, e₁ x = u ∧ M₂.Adj y.1 (e₂ x) := by rfl

/-- Left embedding `M₁ ↪g amalgamGraph e₁ e₂`. -/
def amalgamInl {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) : M₁ ↪g amalgamGraph e₁ e₂ where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma amalgamInl_apply {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) (u : V₁) :
    amalgamInl e₁ e₂ u = Sum.inl u := by rfl

/-- Right embedding `M₂ ↪g amalgamGraph e₁ e₂`. -/
noncomputable def amalgamInr {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) : M₂ ↪g amalgamGraph e₁ e₂ where
  toFun := amalgamInrFun e₁ e₂
  inj' := by
    intro y₁ y₂ h
    by_cases h₁ : y₁ ∈ Set.range e₂ <;> by_cases h₂ : y₂ ∈ Set.range e₂
    · rcases h₁ with ⟨x₁, rfl⟩
      rcases h₂ with ⟨x₂, rfl⟩
      rw [amalgamInrFun_apply_eq, amalgamInrFun_apply_eq] at h
      have hx : x₁ = x₂ := e₁.injective (Sum.inl.inj h)
      rw [hx]
    · rcases h₁ with ⟨x₁, rfl⟩
      rw [amalgamInrFun_apply_eq, amalgamInrFun_apply_notMem _ _ h₂] at h
      cases h
    · rcases h₂ with ⟨x₂, rfl⟩
      rw [amalgamInrFun_apply_notMem _ _ h₁, amalgamInrFun_apply_eq] at h
      cases h
    · rw [amalgamInrFun_apply_notMem _ _ h₁, amalgamInrFun_apply_notMem _ _ h₂] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
  map_rel_iff' := by
    intro y₁ y₂
    change (amalgamGraph e₁ e₂).Adj (amalgamInrFun e₁ e₂ y₁) (amalgamInrFun e₁ e₂ y₂) ↔
      M₂.Adj y₁ y₂
    by_cases h₁ : y₁ ∈ Set.range e₂ <;> by_cases h₂ : y₂ ∈ Set.range e₂
    · rcases h₁ with ⟨x₁, rfl⟩
      rcases h₂ with ⟨x₂, rfl⟩
      rw [amalgamInrFun_apply_eq, amalgamInrFun_apply_eq]
      change M₁.Adj (e₁ x₁) (e₁ x₂) ↔ M₂.Adj (e₂ x₁) (e₂ x₂)
      rw [e₁.map_rel_iff, e₂.map_rel_iff]
    · rcases h₁ with ⟨x₁, rfl⟩
      rw [amalgamInrFun_apply_eq, amalgamInrFun_apply_notMem _ _ h₂]
      change (∃ x, e₁ x = e₁ x₁ ∧ M₂.Adj (e₂ x) y₂) ↔ M₂.Adj (e₂ x₁) y₂
      exact ⟨fun ⟨x, hx, ha⟩ => e₁.injective hx ▸ ha, fun ha => ⟨x₁, rfl, ha⟩⟩
    · rcases h₂ with ⟨x₂, rfl⟩
      rw [amalgamInrFun_apply_notMem _ _ h₁, amalgamInrFun_apply_eq]
      change (∃ x, e₁ x = e₁ x₂ ∧ M₂.Adj y₁ (e₂ x)) ↔ M₂.Adj y₁ (e₂ x₂)
      exact ⟨fun ⟨x, hx, ha⟩ => e₁.injective hx ▸ ha, fun ha => ⟨x₂, rfl, ha⟩⟩
    · rw [amalgamInrFun_apply_notMem _ _ h₁, amalgamInrFun_apply_notMem _ _ h₂]
      rfl

@[simp]
lemma amalgamInr_apply_eq {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) (x : V₀) :
    amalgamInr e₁ e₂ (e₂ x) = Sum.inl (e₁ x) :=
  amalgamInrFun_apply_eq e₁ e₂ x

@[simp]
lemma amalgamInr_apply_notMem {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) {y : V₂} (hy : y ∉ Set.range e₂) :
    amalgamInr e₁ e₂ y = Sum.inr ⟨y, hy⟩ :=
  amalgamInrFun_apply_notMem e₁ e₂ hy

lemma amalgam_comm {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) (x : V₀) :
    amalgamInl e₁ e₂ (e₁ x) = amalgamInr e₁ e₂ (e₂ x) := by
  change Sum.inl (e₁ x) = amalgamInrFun e₁ e₂ (e₂ x)
  rw [amalgamInrFun_apply_eq]

lemma amalgam_disjoint {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂) :
    Set.range (amalgamInl e₁ e₂) ∩ Set.range (amalgamInr e₁ e₂) =
      Set.range ((amalgamInl e₁ e₂).comp e₁) := by
  ext z
  constructor
  · rintro ⟨⟨v, rfl⟩, ⟨y, hy⟩⟩
    by_cases h : y ∈ Set.range e₂
    · rcases h with ⟨x, rfl⟩
      rw [← amalgam_comm] at hy
      exact ⟨x, hy⟩
    · change amalgamInrFun e₁ e₂ y = Sum.inl v at hy
      rw [amalgamInrFun_apply_notMem _ _ h] at hy
      cases hy
  · rintro ⟨x, rfl⟩
    exact ⟨⟨e₁ x, rfl⟩, ⟨e₂ x, (amalgam_comm e₁ e₂ x).symm⟩⟩

/-! ## First-Order and Quantifier-Free 1-Types for Graphs (Section 4) -/

/-- The complete first-order `L_{ω,ω}` 1-type `tp_{L_{ω,ω}}(x / A; G)` of a vertex `x` over
parameters `f : α → V` in a graph `G`, using Mathlib's canonical
`FirstOrder.Language.Theory.simpleGraph.CompleteType (Option α)`. -/
def graphFOType {V α : Type*} (G : SimpleGraph V) (f : α → V) (x : V) :
    Language.Theory.simpleGraph.CompleteType (Option α) :=
  @Language.Theory.typeOf Language.graph Language.Theory.simpleGraph (Option α) V
    G.structure ⟨x⟩ (Language.simpleGraph_model G) (Option.elim' x f)

lemma formula_mem_graphFOType_iff {V α : Type*} (G : SimpleGraph V) (f : α → V) (x : V)
    (φ : Language.graph.Formula (Option α)) :
    Language.Formula.equivSentence φ ∈ graphFOType G f x ↔
      @Language.Formula.Realize Language.graph V G.structure (Option α) φ (Option.elim' x f) := by
  let _ : Nonempty V := ⟨x⟩
  let _ : Language.graph.Structure V := G.structure
  have _ : V ⊨ Language.Theory.simpleGraph := Language.simpleGraph_model G
  exact @Language.Theory.CompleteType.formula_mem_typeOf
    Language.graph Language.Theory.simpleGraph (Option α) V G.structure _ _
    (Option.elim' x f) φ

/-- A complete first-order 1-type `tp_{L_{ω,ω}}(x / A; N)` is realized in `G` over some
isomorphic copy `h : N.induce A ↪g G` of `A` in `G`. -/
def FOTypeRealizedIn {V W : Type*} (N : SimpleGraph V) (A : Set V) (x : V)
    (G : SimpleGraph W) : Prop :=
  ∃ (h : N.induce A ↪g G) (y : W),
    graphFOType N ((↑) : A → V) x = graphFOType G (fun a : A => h a) y

lemma foTypeRealizedIn_iff {V W : Type*} {N : SimpleGraph V} {A : Set V} {x : V}
    {G : SimpleGraph W} :
    FOTypeRealizedIn N A x G ↔
      ∃ (h : N.induce A ↪g G) (y : W),
        graphFOType N ((↑) : A → V) x = graphFOType G (fun a : A => h a) y := by rfl

/-- The quantifier-free (atomic) 1-type `tp_{qf}(x / A; G)` of `x` over `f : α → V` in `G`:
the set of quantifier-free `Language.graph`-formulas in `Option α` realized by `(x, f)`. -/
def graphQFType {V α : Type*} (G : SimpleGraph V) (f : α → V) (x : V) :
    Set (Language.graph.Formula (Option α)) :=
  {φ | φ.IsQF ∧
    @Language.Formula.Realize Language.graph V G.structure (Option α) φ (Option.elim' x f)}

lemma mem_graphQFType_iff {V α : Type*} {G : SimpleGraph V} {f : α → V} {x : V}
    {φ : Language.graph.Formula (Option α)} :
    φ ∈ graphQFType G f x ↔
      φ.IsQF ∧
      @Language.Formula.Realize Language.graph V G.structure (Option α) φ (Option.elim' x f) := by
  rfl

/-- Quantifier-free 1-type `tp_{qf}(x / A; N)` is realized in `G` over some embedding
`h : N.induce A ↪g G` of `A` into `G`. -/
def QFTypeRealizedIn {V W : Type*} (N : SimpleGraph V) (A : Set V) (x : V)
    (G : SimpleGraph W) : Prop :=
  ∃ (h : N.induce A ↪g G) (y : W),
    graphQFType N ((↑) : A → V) x = graphQFType G (fun a : A => h a) y

lemma qfTypeRealizedIn_iff {V W : Type*} {N : SimpleGraph V} {A : Set V} {x : V}
    {G : SimpleGraph W} :
    QFTypeRealizedIn N A x G ↔
      ∃ (h : N.induce A ↪g G) (y : W),
        graphQFType N ((↑) : A → V) x = graphQFType G (fun a : A => h a) y := by rfl

/-- Equality of quantifier-free 1-types over `A` agrees with equality and adjacency profiles
relative to `A`. -/
lemma graphQFType_eq_iff {V W α : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : α → V) (g : α → W) (x : V) (y : W)
    (hfg : ∀ a b, (f a = f b ↔ g a = g b) ∧ (G.Adj (f a) (f b) ↔ H.Adj (g a) (g b))) :
    graphQFType G f x = graphQFType H g y ↔
      ∀ a : α, (x = f a ↔ y = g a) ∧ (G.Adj x (f a) ↔ H.Adj y (g a)) := by
  constructor
  · intro heq a
    have hmem : ∀ φ : Language.graph.Formula (Option α), φ.IsQF →
        (@Language.Formula.Realize Language.graph V G.structure (Option α) φ (Option.elim' x f) ↔
         @Language.Formula.Realize Language.graph W H.structure (Option α) φ (Option.elim' y g)) :=
      fun φ hqf => by
        have h := Set.ext_iff.1 heq φ
        simp only [mem_graphQFType_iff, hqf, true_and] at h
        exact h
    constructor
    · let φeq : Language.graph.Formula (Option α) :=
        Language.Term.bdEqual (Language.Term.var (Sum.inl none))
          (Language.Term.var (Sum.inl (some a)))
      have h1 := hmem φeq
        (Language.BoundedFormula.IsAtomic.isQF (Language.BoundedFormula.IsAtomic.equal _ _))
      simpa [φeq, Language.Formula.Realize, Language.BoundedFormula.Realize] using h1
    · let φadj : Language.graph.Formula (Option α) :=
        Language.adj.formula ![Language.Term.var none, Language.Term.var (some a)]
      have h2 := hmem φadj
        (Language.BoundedFormula.IsAtomic.isQF (Language.BoundedFormula.IsAtomic.rel _ _))
      have hG : @Language.Formula.Realize Language.graph V G.structure (Option α) φadj
          (Option.elim' x f) ↔ G.Adj x (f a) := Iff.rfl
      have hH : @Language.Formula.Realize Language.graph W H.structure (Option α) φadj
          (Option.elim' y g) ↔ H.Adj y (g a) := Iff.rfl
      exact hG.symm.trans (h2.trans hH)
  · intro hxy
    have hpair : ∀ u v : Option α,
        (Option.elim' x f u = Option.elim' x f v ↔ Option.elim' y g u = Option.elim' y g v) ∧
        (G.Adj (Option.elim' x f u) (Option.elim' x f v) ↔
         H.Adj (Option.elim' y g u) (Option.elim' y g v)) := by
      rintro (_ | a) (_ | b)
      · exact ⟨by simp, by simp⟩
      · exact hxy b
      · refine ⟨⟨fun h => ((hxy a).1.1 h.symm).symm, fun h => ((hxy a).1.2 h.symm).symm⟩,
          ⟨fun h => H.symm.symm _ _ ((hxy a).2.1 (G.symm.symm _ _ h)),
           fun h => G.symm.symm _ _ ((hxy a).2.2 (H.symm.symm _ _ h))⟩⟩
      · exact hfg a b
    have hterm : ∀ {n : ℕ} (t : Language.graph.Term (Option α ⊕ Fin n)),
        ∃ u : Option α ⊕ Fin n, t = Language.Term.var u := by
      intro n t
      cases t with
      | var u => exact ⟨u, rfl⟩
      | func fn _ => exact Empty.elim fn
    have hqf_iff : ∀ {n : ℕ} (φ : Language.graph.BoundedFormula (Option α) n),
        φ.IsQF →
        ∀ (xs : Fin n → V) (ys : Fin n → W),
          (∀ i, ∃ u : Option α, xs i = Option.elim' x f u ∧ ys i = Option.elim' y g u) →
          (@Language.BoundedFormula.Realize Language.graph V G.structure (Option α) n φ
            (Option.elim' x f) xs ↔
           @Language.BoundedFormula.Realize Language.graph W H.structure (Option α) n φ
            (Option.elim' y g) ys) := by
      intro n φ hqf
      induction hqf with
      | falsum => intro _ _ _; exact Iff.rfl
      | of_isAtomic hA =>
        cases hA with
        | equal t₁ t₂ =>
          intro xs ys hxs
          rcases hterm t₁ with ⟨u₁, rfl⟩
          rcases hterm t₂ with ⟨u₂, rfl⟩
          have hu : ∀ u : Option α ⊕ Fin _, ∃ a : Option α,
              Sum.elim (Option.elim' x f) xs u = Option.elim' x f a ∧
              Sum.elim (Option.elim' y g) ys u = Option.elim' y g a := by
            rintro (a | i)
            · exact ⟨a, rfl, rfl⟩
            · exact hxs i
          rcases hu u₁ with ⟨a₁, ha₁, hb₁⟩
          rcases hu u₂ with ⟨a₂, ha₂, hb₂⟩
          change Sum.elim (Option.elim' x f) xs u₁ = Sum.elim (Option.elim' x f) xs u₂ ↔
            Sum.elim (Option.elim' y g) ys u₁ = Sum.elim (Option.elim' y g) ys u₂
          rw [ha₁, ha₂, hb₁, hb₂]
          exact (hpair a₁ a₂).1
        | rel R ts =>
          cases R with
          | adj =>
            intro xs ys hxs
            rcases hterm (ts 0) with ⟨u₁, hu₁⟩
            rcases hterm (ts 1) with ⟨u₂, hu₂⟩
            have hu : ∀ u : Option α ⊕ Fin _, ∃ a : Option α,
                Sum.elim (Option.elim' x f) xs u = Option.elim' x f a ∧
                Sum.elim (Option.elim' y g) ys u = Option.elim' y g a := by
              rintro (a | i)
              · exact ⟨a, rfl, rfl⟩
              · exact hxs i
            rcases hu u₁ with ⟨a₁, ha₁, hb₁⟩
            rcases hu u₂ with ⟨a₂, ha₂, hb₂⟩
            change G.Adj
                (@Language.Term.realize Language.graph V G.structure _
                  (Sum.elim (Option.elim' x f) xs) (ts 0))
                (@Language.Term.realize Language.graph V G.structure _
                  (Sum.elim (Option.elim' x f) xs) (ts 1)) ↔
              H.Adj
                (@Language.Term.realize Language.graph W H.structure _
                  (Sum.elim (Option.elim' y g) ys) (ts 0))
                (@Language.Term.realize Language.graph W H.structure _
                  (Sum.elim (Option.elim' y g) ys) (ts 1))
            rw [hu₁, hu₂]
            change G.Adj (Sum.elim (Option.elim' x f) xs u₁) (Sum.elim (Option.elim' x f) xs u₂) ↔
              H.Adj (Sum.elim (Option.elim' y g) ys u₁) (Sum.elim (Option.elim' y g) ys u₂)
            rw [ha₁, ha₂, hb₁, hb₂]
            exact (hpair a₁ a₂).2
      | imp _ _ ih₁ ih₂ =>
        intro xs ys hxs
        exact imp_congr (ih₁ xs ys hxs) (ih₂ xs ys hxs)
    ext φ
    simp only [mem_graphQFType_iff]
    constructor
    · rintro ⟨hqf, hreal⟩
      exact ⟨hqf, (hqf_iff φ hqf default default (fun i => Fin.elim0 i)).1 hreal⟩
    · rintro ⟨hqf, hreal⟩
      exact ⟨hqf, (hqf_iff φ hqf default default (fun i => Fin.elim0 i)).2 hreal⟩

end

end Papers.arxiv_2311_09801
