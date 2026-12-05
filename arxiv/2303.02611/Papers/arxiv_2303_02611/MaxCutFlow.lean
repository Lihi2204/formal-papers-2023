module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import TauCeti.Combinatorics.Network.Decomposition
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Maximum-Cut Auxiliary Flow Network

This module formalizes the maximum-cut auxiliary flow network method from Ralph Keusch,
*A solution to the 1-2-3 conjecture* (`arXiv:2303.02611`,
`123ConjectureRevisedVersion.tex`):

1. **Edge-subset orientations and auxiliary flow network**:
   `IsEdgeSubsetOrientation`, `orientOutDegree`, `orientInDegree`, `MaxCutFlowVertex`,
   `MaxCutFlowHom`, and unit integer capacities `maxCutFlowCap`.
2. **Cut-flipping inequality, algorithmic dichotomy, and maximum-cut flow lemma**:
   `card_add_cutEdgeCount_sub_le_arrowSum`, `exists_maxCutFlow_or_lt_cutEdgeCount`,
   `exists_maxCutFlow`, and `exists_maxCutFlow_paths`.
3. **Concrete nontrivial witnesses**:
   positive and negative orientation witnesses and an explicit maximum-cut flow witness on
   `⊤ : SimpleGraph (Fin 3)`.

All results are proved under standard Lean axioms.

## Paper correspondence

-  (`123ConjectureRevisedVersion.tex:140-148`, Lemma 2 in Keusch 2023):
  `IsEdgeSubsetOrientation`, `MaxCutFlowVertex`, `MaxCutFlowHom`, `maxCutFlowCap`,
  `exists_maxCutFlow`, and `exists_maxCutFlow_paths`.
- Concluding remarks (`123ConjectureRevisedVersion.tex:422-425`):
  `card_add_cutEdgeCount_sub_le_arrowSum` and `exists_maxCutFlow_or_lt_cutEdgeCount`.
-/

public section

namespace Papers.arxiv_2303_02611

open Finset SimpleGraph

/-! ### 1. Edge-Subset Orientations -/

section EdgeSubsetOrientation

variable {V : Type*} (G : SimpleGraph V)

/-- A finite set of ordered pairs `σ : Finset (V × V)` is an **orientation** of an edge subset
`F : Finset (Sym2 V)` of `G` if every edge in `F` belongs to `G.edgeSet`, every pair `(u, v) ∈ σ`
has underlying undirected edge `s(u, v) ∈ F`, and for every `u, v` with `s(u, v) ∈ F`,
`(u, v) ∈ σ ↔ (v, u) ∉ σ`. -/
def IsEdgeSubsetOrientation (F : Finset (Sym2 V)) (σ : Finset (V × V)) : Prop :=
  (∀ e ∈ F, e ∈ G.edgeSet) ∧
  (∀ p ∈ σ, s(p.1, p.2) ∈ F) ∧
  (∀ u v : V, s(u, v) ∈ F → ((u, v) ∈ σ ↔ (v, u) ∉ σ))

/-- Definitional expansion of `IsEdgeSubsetOrientation`. -/
lemma isEdgeSubsetOrientation_def (F : Finset (Sym2 V)) (σ : Finset (V × V)) :
    IsEdgeSubsetOrientation G F σ =
      ((∀ e ∈ F, e ∈ G.edgeSet) ∧
       (∀ p ∈ σ, s(p.1, p.2) ∈ F) ∧
       (∀ u v : V, s(u, v) ∈ F → ((u, v) ∈ σ ↔ (v, u) ∉ σ))) := by
  rfl

variable {G} in
/-- Characterization of `IsEdgeSubsetOrientation`. -/
@[grind =]
lemma isEdgeSubsetOrientation_iff {F : Finset (Sym2 V)} {σ : Finset (V × V)} :
    IsEdgeSubsetOrientation G F σ ↔
      (∀ e ∈ F, e ∈ G.edgeSet) ∧
      (∀ p ∈ σ, s(p.1, p.2) ∈ F) ∧
      (∀ u v : V, s(u, v) ∈ F → ((u, v) ∈ σ ↔ (v, u) ∉ σ)) := by
  rfl

/-- Out-degree of vertex `v` in an oriented edge set `σ`: the number of pairs `(u, w) ∈ σ` with
`u = v`. -/
def orientOutDegree [DecidableEq V] (σ : Finset (V × V)) (v : V) : ℕ :=
  (σ.filter fun p ↦ p.1 = v).card

/-- Definitional formula for `orientOutDegree`. -/
lemma orientOutDegree_def [DecidableEq V] (σ : Finset (V × V)) (v : V) :
    orientOutDegree σ v = (σ.filter fun p ↦ p.1 = v).card := by
  rfl

/-- In-degree of vertex `v` in an oriented edge set `σ`: the number of pairs `(u, w) ∈ σ` with
`w = v`. -/
def orientInDegree [DecidableEq V] (σ : Finset (V × V)) (v : V) : ℕ :=
  (σ.filter fun p ↦ p.2 = v).card

/-- Definitional formula for `orientInDegree`. -/
lemma orientInDegree_def [DecidableEq V] (σ : Finset (V × V)) (v : V) :
    orientInDegree σ v = (σ.filter fun p ↦ p.2 = v).card := by
  rfl

/-- The sum of out-degrees over all vertices equals `σ.card`. -/
theorem sum_orientOutDegree [Fintype V] [DecidableEq V] (σ : Finset (V × V)) :
    ∑ v : V, orientOutDegree σ v = σ.card := by
  simp only [orientOutDegree_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- The sum of in-degrees over all vertices equals `σ.card`. -/
theorem sum_orientInDegree [Fintype V] [DecidableEq V] (σ : Finset (V × V)) :
    ∑ v : V, orientInDegree σ v = σ.card := by
  simp only [orientInDegree_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

namespace IsEdgeSubsetOrientation

variable {G} {F : Finset (Sym2 V)} {σ : Finset (V × V)}

/-- Every pair `(u, v) ∈ σ` spans an edge of `G`. -/
theorem adj_of_mem (hσ : IsEdgeSubsetOrientation G F σ) {p : V × V} (hp : p ∈ σ) :
    G.Adj p.1 p.2 := by
  rw [isEdgeSubsetOrientation_iff] at hσ
  exact G.mem_edgeSet.mp (hσ.1 _ (hσ.2.1 p hp))

/-- Every pair `(u, v) ∈ σ` has distinct endpoints. -/
theorem ne_of_mem (hσ : IsEdgeSubsetOrientation G F σ) {p : V × V} (hp : p ∈ σ) : p.1 ≠ p.2 :=
  (hσ.adj_of_mem hp).ne

/-- No oriented edge and its reverse can both belong to `σ`. -/
theorem not_mem_swap (hσ : IsEdgeSubsetOrientation G F σ) {u v : V} (h : (u, v) ∈ σ) :
    (v, u) ∉ σ := by
  rw [isEdgeSubsetOrientation_iff] at hσ
  exact (hσ.2.2 u v (hσ.2.1 (u, v) h)).mp h

/-- The underlying undirected edge map `p ↦ s(p.1, p.2)` is injective on `σ`. -/
theorem injOn_sym2 (hσ : IsEdgeSubsetOrientation G F σ) :
    Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (σ : Set (V × V)) := by
  intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
  rw [Finset.mem_coe] at h₁ h₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd h₂ (hσ.not_mem_swap h₁)

/-- The image of `σ` under `p ↦ s(p.1, p.2)` equals `F`. -/
theorem image_sym2_eq [DecidableEq V] (hσ : IsEdgeSubsetOrientation G F σ) :
    σ.image (fun p : V × V ↦ s(p.1, p.2)) = F := by
  rw [isEdgeSubsetOrientation_iff] at hσ
  ext e; simp only [Finset.mem_image]
  refine ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ hσ.2.1 p hp, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  by_cases huv : (u, v) ∈ σ
  · exact ⟨(u, v), huv, rfl⟩
  · exact ⟨(v, u), by have := hσ.2.2 u v he; tauto, Sym2.eq_swap⟩

/-- An orientation `σ` of `F` has the same cardinality as `F`. -/
theorem card_eq (hσ : IsEdgeSubsetOrientation G F σ) : σ.card = F.card := by
  classical
  rw [← hσ.image_sym2_eq, Finset.card_image_of_injOn hσ.injOn_sym2]

end IsEdgeSubsetOrientation

end EdgeSubsetOrientation

/-! ### 2. Maximum-Cut Auxiliary Flow Network -/

section MaxCutFlowNetwork

universe u

/-- The vertex type of the maximum-cut auxiliary flow network on `V`: original graph vertices
`base v` together with distinct auxiliary terminals `source` and `sink`. -/
inductive MaxCutFlowVertex (V : Type u) where
  /-- An original vertex of `G`. -/
  | base (v : V)
  /-- The auxiliary source terminal `s`. -/
  | source
  /-- The auxiliary sink terminal `t`. -/
  | sink
  deriving DecidableEq

namespace MaxCutFlowVertex

/-- Equivalence between `MaxCutFlowVertex V` and `V ⊕ Bool`. -/
def equivSumBool (V : Type u) : MaxCutFlowVertex V ≃ V ⊕ Bool where
  toFun | .base v => .inl v | .source => .inr false | .sink => .inr true
  invFun | .inl v => .base v | .inr false => .source | .inr true => .sink
  left_inv | .base _ => rfl | .source => rfl | .sink => rfl
  right_inv | .inl _ => rfl | .inr false => rfl | .inr true => rfl

/-- `Fintype` instance on `MaxCutFlowVertex V` transported from `V ⊕ Bool`. -/
scoped instance instFintype {V : Type u} [Fintype V] : Fintype (MaxCutFlowVertex V) :=
  Fintype.ofEquiv (V ⊕ Bool) (equivSumBool V).symm

/-- `MaxCutFlowVertex.base` is injective. -/
theorem base_injective {V : Type u} : Function.Injective (MaxCutFlowVertex.base (V := V)) :=
  fun _ _ h ↦ by cases h; rfl

/-- The auxiliary source and sink terminals are distinct. -/
@[simp]
theorem source_ne_sink {V : Type u} :
    (MaxCutFlowVertex.source : MaxCutFlowVertex V) ≠ .sink := by intro h; cases h

/-- Every original graph vertex is distinct from the auxiliary source terminal. -/
@[simp]
theorem base_ne_source {V : Type u} (v : V) :
    (MaxCutFlowVertex.base v : MaxCutFlowVertex V) ≠ .source := by intro h; cases h

/-- Every original graph vertex is distinct from the auxiliary sink terminal. -/
@[simp]
theorem base_ne_sink {V : Type u} (v : V) :
    (MaxCutFlowVertex.base v : MaxCutFlowVertex V) ≠ .sink := by intro h; cases h

/-- Decomposition of a sum over `MaxCutFlowVertex V` into original vertices and terminals. -/
theorem sum_eq {V : Type u} [Fintype V] {M : Type*} [AddCommMonoid M]
    (f : MaxCutFlowVertex V → M) :
    ∑ x : MaxCutFlowVertex V, f x =
      (∑ v : V, f (.base v)) + f .source + f .sink := by
  let e := equivSumBool V
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [e, equivSumBool, Equiv.coe_fn_symm_mk]
  rw [add_comm (f .sink) (f .source), ← add_assoc]

end MaxCutFlowVertex

/-- The arrow family of the maximum-cut auxiliary flow network on `(G, S, T, σ)`:
- from `source` to `base u`: one parallel arrow per oriented edge `a ∈ σ` with tail `a.1 = u`;
- from `base v` to `sink`: one parallel arrow per oriented edge `a ∈ σ` with head `a.2 = v`;
- from `base u` to `base v`: one arrow whenever `G.Adj u v` and `{u, v}` crosses `(S, T)`;
- empty for all other endpoint pairs. -/
@[expose] def MaxCutFlowHom {V : Type u} (G : SimpleGraph V) (S T : Finset V)
    (σ : Finset (V × V)) : MaxCutFlowVertex V → MaxCutFlowVertex V → Type u
  | .source, .base u => {a : V × V // a ∈ σ ∧ a.1 = u}
  | .base v, .sink => {a : V × V // a ∈ σ ∧ a.2 = v}
  | .base u, .base v =>
      {_u : PUnit.{u + 1} // G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))}
  | _, _ => PEmpty

namespace MaxCutFlowHom

/-- `Fintype` instance on `MaxCutFlowHom G S T σ x y`. -/
scoped instance instFintype {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (σ : Finset (V × V)) :
    ∀ x y, Fintype (MaxCutFlowHom G S T σ x y)
  | .source, .base u =>
    Fintype.ofEquiv (σ.filter fun a : V × V ↦ a.1 = u)
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
        invFun := fun ⟨a, ha, h1⟩ ↦ ⟨a, Finset.mem_filter.mpr ⟨ha, h1⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  | .base v, .sink =>
    Fintype.ofEquiv (σ.filter fun a : V × V ↦ a.2 = v)
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
        invFun := fun ⟨a, ha, h2⟩ ↦ ⟨a, Finset.mem_filter.mpr ⟨ha, h2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  | .base u, .base v =>
    inferInstanceAs (Fintype {_u : PUnit.{u + 1} //
      G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))})
  | .source, .source | .source, .sink | .base _, .source
  | .sink, .base _ | .sink, .source | .sink, .sink =>
    inferInstanceAs (Fintype PEmpty)

/-- `DecidableEq` instance on `MaxCutFlowHom G S T σ x y`. -/
scoped instance instDecidableEq {V : Type u} [DecidableEq V] (G : SimpleGraph V) (S T : Finset V)
    (σ : Finset (V × V)) : ∀ x y, DecidableEq (MaxCutFlowHom G S T σ x y)
  | .source, .base u => inferInstanceAs (DecidableEq {a : V × V // a ∈ σ ∧ a.1 = u})
  | .base v, .sink => inferInstanceAs (DecidableEq {a : V × V // a ∈ σ ∧ a.2 = v})
  | .base u, .base v =>
    inferInstanceAs (DecidableEq {_u : PUnit.{u + 1} //
      G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))})
  | .source, .source | .source, .sink | .base _, .source
  | .sink, .base _ | .sink, .source | .sink, .sink =>
    inferInstanceAs (DecidableEq PEmpty)

/-- No arrow enters `source`. -/
scoped instance instIsEmptyToSource {V : Type u} (G : SimpleGraph V) (S T : Finset V)
    (σ : Finset (V × V)) : ∀ x, IsEmpty (MaxCutFlowHom G S T σ x .source)
  | .base _ | .source | .sink => inferInstanceAs (IsEmpty PEmpty)

/-- No arrow leaves `sink`. -/
scoped instance instIsEmptyFromSink {V : Type u} (G : SimpleGraph V) (S T : Finset V)
    (σ : Finset (V × V)) : ∀ y, IsEmpty (MaxCutFlowHom G S T σ .sink y)
  | .base _ | .source | .sink => inferInstanceAs (IsEmpty PEmpty)

/-- No direct arrow runs from `source` to `sink`. -/
scoped instance instIsEmptySourceSink {V : Type u} (G : SimpleGraph V) (S T : Finset V)
    (σ : Finset (V × V)) : IsEmpty (MaxCutFlowHom G S T σ .source .sink) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The number of parallel source arrows from `source` to `base u` equals `orientOutDegree σ u`. -/
theorem card_source_base {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (σ : Finset (V × V)) (u : V) :
    Fintype.card (MaxCutFlowHom G S T σ .source (.base u)) = orientOutDegree σ u := by
  rw [orientOutDegree_def]
  let e : (σ.filter fun a : V × V ↦ a.1 = u) ≃ MaxCutFlowHom G S T σ .source (.base u) :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨x.2.1, x.2.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_coe _)

/-- The number of parallel sink arrows from `base v` to `sink` equals `orientInDegree σ v`. -/
theorem card_base_sink {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (σ : Finset (V × V)) (v : V) :
    Fintype.card (MaxCutFlowHom G S T σ (.base v) .sink) = orientInDegree σ v := by
  rw [orientInDegree_def]
  let e : (σ.filter fun a : V × V ↦ a.2 = v) ≃ MaxCutFlowHom G S T σ (.base v) .sink :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨x.2.1, x.2.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_coe _)

end MaxCutFlowHom

/-- Unit integer capacity assignment on `MaxCutFlowHom G S T σ`: every arrow has capacity `1`. -/
def maxCutFlowCap {V : Type u} (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V)) :
    TauCeti.Assignment (MaxCutFlowHom G S T σ) ℤ :=
  fun _ _ _ ↦ 1

/-- Definitional formula for `maxCutFlowCap`. -/
lemma maxCutFlowCap_def {V : Type u} (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V)) :
    maxCutFlowCap G S T σ = fun _ _ _ ↦ 1 := by
  rfl

/-- Evaluation of `maxCutFlowCap` on any arrow of the auxiliary network. -/
@[simp, grind =]
lemma maxCutFlowCap_apply {V : Type u} (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V))
    {x y : MaxCutFlowVertex V} (e : MaxCutFlowHom G S T σ x y) :
    maxCutFlowCap G S T σ e = 1 := by
  rfl

/-- Unit capacities on `MaxCutFlowHom G S T σ` are nonnegative. -/
theorem maxCutFlowCap_nonneg {V : Type u} (G : SimpleGraph V) (S T : Finset V)
    (σ : Finset (V × V)) : (0 : TauCeti.Assignment (MaxCutFlowHom G S T σ) ℤ) ≤
      maxCutFlowCap G S T σ :=
  fun _ _ _ ↦ by simp

/-! ### 3. Cut-Flipping Inequality and Maximum-Cut Flow Lemma -/

section CutFlipAndFlow

open scoped MaxCutFlowVertex MaxCutFlowHom

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Flipping both sides of a bipartition `(S, T)` by symmetric difference with any subset `U`
produces another bipartition `(symmDiff S U, symmDiff T U)`. -/
theorem isBipartition_symmDiff_right {S T : Finset V} (hST : IsBipartition S T) (U : Finset V) :
    IsBipartition (symmDiff S U) (symmDiff T U) := by
  rw [isBipartition_iff] at hST ⊢
  refine ⟨Finset.disjoint_left.mpr fun v hvS hvT ↦ ?_, ?_⟩
  · rw [Finset.mem_symmDiff] at hvS hvT
    have hmem : v ∈ S ∨ v ∈ T := Finset.mem_union.mp (hST.2 ▸ Finset.mem_univ v)
    have hdisj : v ∈ S → v ∉ T := fun hs ↦ Finset.disjoint_left.mp hST.1 hs
    tauto
  · ext v
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_univ, iff_true]
    have hmem : v ∈ S ∨ v ∈ T := Finset.mem_union.mp (hST.2 ▸ Finset.mem_univ v)
    have hdisj : v ∈ S → v ∉ T := fun hs ↦ Finset.disjoint_left.mp hST.1 hs
    tauto

/-- Exact cut-size difference when flipping a bipartition `(S, T)` along `U`. -/
private theorem cutEdgeCount_sub_symmDiff {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) (U : Finset V) :
    (G.cutEdgeCount S T : ℤ) - (G.cutEdgeCount (symmDiff S U) (symmDiff T U) : ℤ) =
      ((G.cutEdgeCount (S ∩ U) (T \ U) : ℤ) + (G.cutEdgeCount (T ∩ U) (S \ U) : ℤ)) -
      ((G.cutEdgeCount (S ∩ U) (S \ U) : ℤ) + (G.cutEdgeCount (T ∩ U) (T \ U) : ℤ)) := by
  have hS : S = (S ∩ U) ∪ (S \ U) := by ext v; simp
  have hT : T = (T ∩ U) ∪ (T \ U) := by ext v; simp
  have hSdisj : Disjoint (S ∩ U) (S \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hTdisj : Disjoint (T ∩ U) (T \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hSU : symmDiff S U = (S \ U) ∪ (T ∩ U) := by
    ext v; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have hmem := hST.mem_or_mem v
    have hdisj : v ∈ S → v ∉ T := fun hs ↦ Finset.disjoint_left.mp hST.1 hs
    tauto
  have hTU : symmDiff T U = (T \ U) ∪ (S ∩ U) := by
    ext v; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have hmem := hST.mem_or_mem v
    have hdisj : v ∈ S → v ∉ T := fun hs ↦ Finset.disjoint_left.mp hST.1 hs
    tauto
  have hSUdisj : Disjoint (S \ U) (T ∩ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hTUdisj : Disjoint (T \ U) (S ∩ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : G.cutEdgeCount S T =
      G.cutEdgeCount (S ∩ U) (T ∩ U) + G.cutEdgeCount (S ∩ U) (T \ U) +
      G.cutEdgeCount (S \ U) (T ∩ U) + G.cutEdgeCount (S \ U) (T \ U) := by
    conv_lhs => rw [hS, hT]
    rw [G.cutEdgeCount_union_left hSdisj, G.cutEdgeCount_union_right _ hTdisj,
      G.cutEdgeCount_union_right _ hTdisj]; omega
  have h2 : G.cutEdgeCount (symmDiff S U) (symmDiff T U) =
      G.cutEdgeCount (S \ U) (T \ U) + G.cutEdgeCount (S \ U) (S ∩ U) +
      G.cutEdgeCount (T ∩ U) (T \ U) + G.cutEdgeCount (T ∩ U) (S ∩ U) := by
    rw [hSU, hTU, G.cutEdgeCount_union_left hSUdisj, G.cutEdgeCount_union_right _ hTUdisj,
      G.cutEdgeCount_union_right _ hTUdisj]; omega
  have hc1 := G.cutEdgeCount_comm (S \ U) (T ∩ U)
  have hc2 := G.cutEdgeCount_comm (S \ U) (S ∩ U)
  have hc3 := G.cutEdgeCount_comm (T ∩ U) (S ∩ U)
  omega

/-- Exact capacity of an `s`-`t` cut `X` in the maximum-cut auxiliary flow network. -/
private theorem arrowSum_maxCutFlowCap_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) (σ : Finset (V × V))
    {X : Finset (MaxCutFlowVertex V)} (hsrc : .source ∈ X) (hsink : .sink ∉ X) :
    let U : Finset V := Finset.univ.filter fun v ↦ MaxCutFlowVertex.base v ∈ X
    TauCeti.arrowSum (maxCutFlowCap G S T σ) X Xᶜ =
      (∑ a ∈ σ, ((if a.1 ∉ U then (1 : ℤ) else 0) + (if a.2 ∈ U then 1 else 0))) +
      (G.cutEdgeCount (S ∩ U) (T \ U) : ℤ) + (G.cutEdgeCount (T ∩ U) (S \ U) : ℤ) := by
  intro U
  have hU_mem : ∀ v : V, v ∈ U ↔ MaxCutFlowVertex.base v ∈ X := fun v ↦ by simp [U]
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp only [maxCutFlowCap_apply, Finset.mem_compl]
  rw [MaxCutFlowVertex.sum_eq]
  simp_rw [MaxCutFlowVertex.sum_eq, Fintype.sum_empty, add_zero]
  have hsrc_term :
      (∑ v : V, ∑ _e : MaxCutFlowHom G S T σ .source (.base v),
        if .source ∈ X ∧ .base v ∉ X then (1 : ℤ) else 0) =
      ∑ a ∈ σ, if a.1 ∉ U then (1 : ℤ) else 0 := by
    have hsum : ∀ v : V,
        (∑ _e : MaxCutFlowHom G S T σ .source (.base v),
          if .source ∈ X ∧ .base v ∉ X then (1 : ℤ) else 0) =
        ∑ a ∈ σ, if v ∉ U ∧ a.1 = v then (1 : ℤ) else 0 := fun v ↦ by
      rw [Finset.sum_const, Finset.card_univ, MaxCutFlowHom.card_source_base, orientOutDegree_def,
        Finset.card_filter]
      by_cases hv : v ∈ U
      · simp [hv, (hU_mem v).mp hv]
      · have hbx : MaxCutFlowVertex.base v ∉ X := fun h ↦ hv ((hU_mem v).mpr h)
        simp [hv, hsrc, hbx]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_eq_single a.1]
    · simp
    · intro v hv; simp [Ne.symm hv]
  have hsink_term :
      (∑ u : V, ∑ _e : MaxCutFlowHom G S T σ (.base u) .sink,
        if .base u ∈ X ∧ .sink ∉ X then (1 : ℤ) else 0) =
      ∑ a ∈ σ, if a.2 ∈ U then (1 : ℤ) else 0 := by
    have hsum : ∀ u : V,
        (∑ _e : MaxCutFlowHom G S T σ (.base u) .sink,
          if .base u ∈ X ∧ .sink ∉ X then (1 : ℤ) else 0) =
        ∑ a ∈ σ, if u ∈ U ∧ a.2 = u then (1 : ℤ) else 0 := fun u ↦ by
      rw [Finset.sum_const, Finset.card_univ, MaxCutFlowHom.card_base_sink, orientInDegree_def,
        Finset.card_filter]
      by_cases hu : u ∈ U
      · simp [hu, (hU_mem u).mp hu, hsink]
      · have hbx : MaxCutFlowVertex.base u ∉ X := fun h ↦ hu ((hU_mem u).mpr h)
        simp [hu, hbx]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_eq_single a.2]
    · simp
    · intro u hu; simp [Ne.symm hu]
  have hcut_term :
      (∑ u : V, ∑ v : V, ∑ _e : MaxCutFlowHom G S T σ (.base u) (.base v),
        if .base u ∈ X ∧ .base v ∉ X then (1 : ℤ) else 0) =
      (G.cutEdgeCount (S ∩ U) (T \ U) : ℤ) + (G.cutEdgeCount (T ∩ U) (S \ U) : ℤ) := by
    have hpoint : ∀ u v : V,
        (∑ _e : MaxCutFlowHom G S T σ (.base u) (.base v),
          if .base u ∈ X ∧ .base v ∉ X then (1 : ℤ) else 0) =
        (if u ∈ S ∩ U ∧ v ∈ T \ U ∧ G.Adj u v then (1 : ℤ) else 0) +
        (if u ∈ T ∩ U ∧ v ∈ S \ U ∧ G.Adj u v then (1 : ℤ) else 0) := fun u v ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (MaxCutFlowHom G S T σ (.base u) (.base v)) : ℤ) =
          if G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) then 1 else 0 := by
        by_cases hP : G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
        · have : Unique (MaxCutFlowHom G S T σ (.base u) (.base v)) :=
            ⟨⟨⟨PUnit.unit, hP⟩⟩, fun ⟨PUnit.unit, _⟩ ↦ rfl⟩
          simp [hP, Fintype.card_unique]
        · have : IsEmpty (MaxCutFlowHom G S T σ (.base u) (.base v)) := ⟨fun ⟨_, h⟩ ↦ hP h⟩
          simp [hP, Fintype.card_eq_zero]
      rw [hcard]
      have hdisj : ∀ x : V, x ∈ S → x ∉ T := fun _ hs ↦ Finset.disjoint_left.mp hST.1 hs
      have huBX : (MaxCutFlowVertex.base u ∈ X) ↔ (u ∈ U) := (hU_mem u).symm
      have hvBX : (MaxCutFlowVertex.base v ∈ X) ↔ (v ∈ U) := (hU_mem v).symm
      simp only [huBX, hvBX, Finset.mem_inter, Finset.mem_sdiff]
      rcases hST.mem_or_mem u with huS | huT <;> rcases hST.mem_or_mem v with hvS | hvT
      · have huNT := hdisj u huS; have hvNT := hdisj v hvS
        by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U <;> by_cases hadj : G.Adj u v <;>
          simp [huS, huNT, hvS, hvNT, huU, hvU, hadj]
      · have huNT := hdisj u huS; have hvNS : v ∉ S := fun h ↦ hdisj v h hvT
        by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U <;> by_cases hadj : G.Adj u v <;>
          simp [huS, huNT, hvNS, hvT, huU, hvU, hadj]
      · have huNS : u ∉ S := fun h ↦ hdisj u h huT; have hvNT := hdisj v hvS
        by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U <;> by_cases hadj : G.Adj u v <;>
          simp [huNS, huT, hvS, hvNT, huU, hvU, hadj]
      · have huNS : u ∉ S := fun h ↦ hdisj u h huT; have hvNS : v ∉ S := fun h ↦ hdisj v h hvT
        by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U <;> by_cases hadj : G.Adj u v <;>
          simp [huNS, huT, hvNS, hvT, huU, hvU, hadj]
    simp_rw [hpoint, Finset.sum_add_distrib]
    have hcount : ∀ A B : Finset V,
        (∑ u : V, ∑ v : V, if u ∈ A ∧ v ∈ B ∧ G.Adj u v then (1 : ℤ) else 0) =
        (G.cutEdgeCount A B : ℤ) := fun A B ↦ by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left, Nat.cast_sum]
      simp_rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h1 : ∀ u : V,
          (∑ v : V, if u ∈ A ∧ v ∈ B ∧ G.Adj u v then (1 : ℤ) else 0) =
          if u ∈ A then ∑ v ∈ B, if G.Adj u v then (1 : ℤ) else 0 else 0 := fun u ↦ by
        by_cases huA : u ∈ A
        · simp only [huA, true_and, ↓reduceIte]
          have h2 : ∀ v : V, (if v ∈ B ∧ G.Adj u v then (1 : ℤ) else 0) =
              if v ∈ B then (if G.Adj u v then (1 : ℤ) else 0) else 0 := fun v ↦ by
            by_cases hvB : v ∈ B <;> simp [hvB]
          simp_rw [h2, ← Finset.sum_filter]
          congr 1; ext v; simp
        · simp [huA]
      simp_rw [h1, ← Finset.sum_filter]
      congr 1; ext u; simp
    rw [hcount (S ∩ U) (T \ U), hcount (T ∩ U) (S \ U)]
  rw [Finset.sum_add_distrib, Finset.sum_const_zero, add_zero, hsrc_term, hsink_term, hcut_term,
    Finset.sum_add_distrib]
  omega

/-- **Cut-flipping lower bound for the maximum-cut auxiliary flow network.**
For any bipartition `(S, T)` of `G`, any set `F` of non-cut edges, any orientation `σ` of `F`,
and any `s`-`t` cut `X` of the auxiliary network, letting `U = {v | base v ∈ X}` and
`(S', T') = (symmDiff S U, symmDiff T U)`, the cut capacity of `X` is at least
`F.card + cutEdgeCount S T - cutEdgeCount S' T'`. -/
theorem card_add_cutEdgeCount_sub_le_arrowSum {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) {F : Finset (Sym2 V)}
    (hF : ∀ u v : V, s(u, v) ∈ F → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T))
    {σ : Finset (V × V)} (hσ : IsEdgeSubsetOrientation G F σ)
    {X : Finset (MaxCutFlowVertex V)} (hsrc : .source ∈ X) (hsink : .sink ∉ X) :
    let U : Finset V := Finset.univ.filter fun v ↦ MaxCutFlowVertex.base v ∈ X
    (F.card : ℤ) + (G.cutEdgeCount S T : ℤ) -
        (G.cutEdgeCount (symmDiff S U) (symmDiff T U) : ℤ) ≤
      TauCeti.arrowSum (maxCutFlowCap G S T σ) X Xᶜ := by
  intro U
  have hcap := arrowSum_maxCutFlowCap_eq (G := G) hST σ hsrc hsink
  have hdiff := cutEdgeCount_sub_symmDiff (G := G) hST U
  dsimp only at hcap
  change (F.card : ℤ) + (G.cutEdgeCount S T : ℤ) -
      (G.cutEdgeCount (symmDiff S U) (symmDiff T U) : ℤ) ≤ _
  have hpoint : ∀ a ∈ σ,
      (1 : ℤ) - (if a.1 ∈ U ∧ a.2 ∉ U then 1 else 0) ≤
        (if a.1 ∉ U then (1 : ℤ) else 0) + (if a.2 ∈ U then 1 else 0) := fun a _ ↦ by
    by_cases h1 : a.1 ∈ U <;> by_cases h2 : a.2 ∈ U <;> simp [h1, h2]
  have hsum_le : (σ.card : ℤ) - ((σ.filter fun a ↦ a.1 ∈ U ∧ a.2 ∉ U).card : ℤ) ≤
      ∑ a ∈ σ, ((if a.1 ∉ U then (1 : ℤ) else 0) + (if a.2 ∈ U then 1 else 0)) := by
    calc (σ.card : ℤ) - ((σ.filter fun a ↦ a.1 ∈ U ∧ a.2 ∉ U).card : ℤ)
        = ∑ a ∈ σ, ((1 : ℤ) - if a.1 ∈ U ∧ a.2 ∉ U then 1 else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Finset.card_filter,
              Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ ≤ _ := Finset.sum_le_sum hpoint
  have hcard_cross : (σ.filter fun a ↦ a.1 ∈ U ∧ a.2 ∉ U).card ≤
      G.cutEdgeCount (S ∩ U) (S \ U) + G.cutEdgeCount (T ∩ U) (T \ U) := by
    rw [G.cutEdgeCount_def, G.cutEdgeCount_def]
    have hdisj : Disjoint (G.interedges (S ∩ U) (S \ U)) (G.interedges (T ∩ U) (T \ U)) := by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      rw [SimpleGraph.mem_interedges_iff] at hp1 hp2
      exact Finset.disjoint_left.mp hST.1 (Finset.mem_inter.mp hp1.1).1
        (Finset.mem_inter.mp hp2.1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union, SimpleGraph.mem_interedges_iff, SimpleGraph.mem_interedges_iff]
    have hpF : s(p.1, p.2) ∈ F := (isEdgeSubsetOrientation_iff.mp hσ).2.1 p hp.1
    rcases hF p.1 p.2 hpF with ⟨h1S, h2S⟩ | ⟨h1T, h2T⟩
    · exact Or.inl ⟨Finset.mem_inter.mpr ⟨h1S, hp.2.1⟩, Finset.mem_sdiff.mpr ⟨h2S, hp.2.2⟩,
        hσ.adj_of_mem hp.1⟩
    · exact Or.inr ⟨Finset.mem_inter.mpr ⟨h1T, hp.2.1⟩, Finset.mem_sdiff.mpr ⟨h2T, hp.2.2⟩,
        hσ.adj_of_mem hp.1⟩
  have hcrossZ : ((σ.filter fun a ↦ a.1 ∈ U ∧ a.2 ∉ U).card : ℤ) ≤
      (G.cutEdgeCount (S ∩ U) (S \ U) : ℤ) + (G.cutEdgeCount (T ∩ U) (T \ U) : ℤ) := by
    exact_mod_cast hcard_cross
  have hcardZ : (σ.card : ℤ) = (F.card : ℤ) := by exact_mod_cast hσ.card_eq
  linarith [hcap, hdiff, hsum_le, hcrossZ, hcardZ]

/-- The trivial source cut `{.source}` has capacity `F.card`. -/
private theorem arrowSum_maxCutFlowCap_singleton_source {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) {F : Finset (Sym2 V)}
    {σ : Finset (V × V)} (hσ : IsEdgeSubsetOrientation G F σ) :
    TauCeti.arrowSum (maxCutFlowCap G S T σ) {.source} ({.source} : Finset _)ᶜ = (F.card : ℤ) := by
  rw [arrowSum_maxCutFlowCap_eq hST σ (Finset.mem_singleton_self _) (by simp)]
  have hU : (Finset.univ.filter fun v : V ↦
      MaxCutFlowVertex.base v ∈ ({.source} : Finset (MaxCutFlowVertex V))) = ∅ := by ext v; simp
  simp only [hU, Finset.notMem_empty, not_false_eq_true, ↓reduceIte, add_zero, Finset.inter_empty,
    Finset.sdiff_empty]
  have h0 : ∀ B : Finset V, G.cutEdgeCount ∅ B = 0 := fun B ↦ by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_empty]
  rw [h0, h0, Finset.sum_const, nsmul_one, hσ.card_eq]; omega

/-- Any `s`-`t` flow of value `F.card` in `MaxCutFlowHom G S T σ` takes values in `{0, 1}` and
saturates every source arrow leaving `.source` and every sink arrow entering `.sink`. -/
private theorem flow_saturates_source_sink {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {F : Finset (Sym2 V)} {σ : Finset (V × V)}
    (hσ : IsEdgeSubsetOrientation G F σ) (φ : TauCeti.Flow (maxCutFlowCap G S T σ) .source .sink)
    (hval : φ.val = (F.card : ℤ)) :
    (∀ x y (e : MaxCutFlowHom G S T σ x y), φ.toFun e = 0 ∨ φ.toFun e = 1) ∧
    (∀ (u : V) (e : MaxCutFlowHom G S T σ .source (.base u)), φ.toFun e = 1) ∧
    (∀ (v : V) (e : MaxCutFlowHom G S T σ (.base v) .sink), φ.toFun e = 1) := by
  refine ⟨fun x y e ↦ ?_, ?_, ?_⟩
  · have hlo := φ.nonneg e
    have hhi : φ.toFun e ≤ 1 := by simpa only [maxCutFlowCap_apply] using φ.le_upper e
    omega
  · have hsrc_sum : ∑ u : V, ∑ e : MaxCutFlowHom G S T σ .source (.base u), φ.toFun e =
        (F.card : ℤ) := by
      have hex := φ.toBoundedFlow.excessAt_source
      rw [hval, TauCeti.excessAt_def] at hex
      simpa only [Fintype.sum_empty, Finset.sum_const_zero, zero_sub, neg_inj,
        MaxCutFlowVertex.sum_eq, add_zero] using hex
    have hcap_sum : ∑ u : V, ∑ _e : MaxCutFlowHom G S T σ .source (.base u), (1 : ℤ) =
        (F.card : ℤ) := by
      simp_rw [Finset.sum_const, Finset.card_univ, MaxCutFlowHom.card_source_base, nsmul_one]
      rw [← Nat.cast_sum, sum_orientOutDegree, hσ.card_eq]
    have hdiff : ∑ u : V, ∑ e : MaxCutFlowHom G S T σ .source (.base u), (1 - φ.toFun e) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [hcap_sum, hsrc_sum, sub_self]
    intro u e
    have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      Finset.sum_nonneg fun e' _ ↦ sub_nonneg.mpr (φ.le_upper e')).mp hdiff u (Finset.mem_univ u)
    have he0 : 1 - φ.toFun e = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      sub_nonneg.mpr (φ.le_upper e')).mp hu0 e (Finset.mem_univ e)
    omega
  · have hsink_sum : ∑ v : V, ∑ e : MaxCutFlowHom G S T σ (.base v) .sink, φ.toFun e =
        (F.card : ℤ) := by
      have hex := φ.toBoundedFlow.val_def
      rw [hval, TauCeti.excessAt_def] at hex
      simpa only [Fintype.sum_empty, Finset.sum_const_zero, sub_zero,
        MaxCutFlowVertex.sum_eq, add_zero] using hex.symm
    have hcap_sum : ∑ v : V, ∑ _e : MaxCutFlowHom G S T σ (.base v) .sink, (1 : ℤ) =
        (F.card : ℤ) := by
      simp_rw [Finset.sum_const, Finset.card_univ, MaxCutFlowHom.card_base_sink, nsmul_one]
      rw [← Nat.cast_sum, sum_orientInDegree, hσ.card_eq]
    have hdiff : ∑ v : V, ∑ e : MaxCutFlowHom G S T σ (.base v) .sink, (1 - φ.toFun e) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [hcap_sum, hsink_sum, sub_self]
    intro v e
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      Finset.sum_nonneg fun e' _ ↦ sub_nonneg.mpr (φ.le_upper e')).mp hdiff v (Finset.mem_univ v)
    have he0 : 1 - φ.toFun e = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      sub_nonneg.mpr (φ.le_upper e')).mp hv0 e (Finset.mem_univ e)
    omega

/-- **Algorithmic cut-augmentation dichotomy.**
For any bipartition `(S, T)` of `G`, any set `F` of non-cut edges, and any orientation `σ` of `F`,
either the auxiliary flow network admits an integral `0`-`1` flow of value `F.card` saturating all
source and sink arrows, or there exists a flipped bipartition `(S', T')` with strictly more cut
edges than `(S, T)`. -/
theorem exists_maxCutFlow_or_lt_cutEdgeCount {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hST : IsBipartition S T)
    {F : Finset (Sym2 V)}
    (hF : ∀ u v : V, s(u, v) ∈ F → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T))
    {σ : Finset (V × V)} (hσ : IsEdgeSubsetOrientation G F σ) :
    (∃ φ : TauCeti.Flow (maxCutFlowCap G S T σ) .source .sink,
        φ.val = (F.card : ℤ) ∧
        (∀ x y (e : MaxCutFlowHom G S T σ x y), φ.toFun e = 0 ∨ φ.toFun e = 1) ∧
        (∀ (u : V) (e : MaxCutFlowHom G S T σ .source (.base u)), φ.toFun e = 1) ∧
        (∀ (v : V) (e : MaxCutFlowHom G S T σ (.base v) .sink), φ.toFun e = 1)) ∨
      ∃ S' T' : Finset V, IsBipartition S' T' ∧ G.cutEdgeCount S T < G.cutEdgeCount S' T' := by
  obtain ⟨φ, X, hsrc, hsink, hval_eq⟩ :=
    TauCeti.Flow.exists_val_eq_arrowSum (cap := maxCutFlowCap G S T σ)
      (s := MaxCutFlowVertex.source) (t := MaxCutFlowVertex.sink)
      MaxCutFlowVertex.source_ne_sink (maxCutFlowCap_nonneg G S T σ)
  have hle : φ.val ≤ (F.card : ℤ) :=
    (φ.val_le_arrowSum (Finset.mem_singleton_self _) (by simp)).trans_eq
      (arrowSum_maxCutFlowCap_singleton_source hST hσ)
  by_cases hge : (F.card : ℤ) ≤ φ.val
  · left
    have hval : φ.val = (F.card : ℤ) := le_antisymm hle hge
    obtain ⟨h01, hsrc_sat, hsink_sat⟩ := flow_saturates_source_sink hσ φ hval
    exact ⟨φ, hval, h01, hsrc_sat, hsink_sat⟩
  · right
    let U : Finset V := Finset.univ.filter fun v ↦ MaxCutFlowVertex.base v ∈ X
    have hbound := card_add_cutEdgeCount_sub_le_arrowSum hST hF hσ hsrc hsink
    dsimp only at hbound
    rw [← hval_eq] at hbound
    exact ⟨symmDiff S U, symmDiff T U, isBipartition_symmDiff_right hST U, by dsimp only [U]; omega⟩

/-- **Maximum-Cut Flow Lemma.**
If `(S, T)` is a maximum cut of `G`, `F` is a set of non-cut edges, and `σ` is an orientation of
`F`, then the maximum-cut auxiliary flow network admits an integral `0`-`1` flow `φ` of value
`F.card` saturating every source arrow and every sink arrow. -/
theorem exists_maxCutFlow {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hmax : G.IsMaxCut S T)
    {F : Finset (Sym2 V)}
    (hF : ∀ u v : V, s(u, v) ∈ F → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T))
    {σ : Finset (V × V)} (hσ : IsEdgeSubsetOrientation G F σ) :
    ∃ φ : TauCeti.Flow (maxCutFlowCap G S T σ) .source .sink,
      φ.val = (F.card : ℤ) ∧
      (∀ x y (e : MaxCutFlowHom G S T σ x y), φ.toFun e = 0 ∨ φ.toFun e = 1) ∧
      (∀ (u : V) (e : MaxCutFlowHom G S T σ .source (.base u)), φ.toFun e = 1) ∧
      (∀ (v : V) (e : MaxCutFlowHom G S T σ (.base v) .sink), φ.toFun e = 1) := by
  rcases exists_maxCutFlow_or_lt_cutEdgeCount hmax.1 hF hσ with hflow | ⟨S', T', hbip', hlt⟩
  · exact hflow
  · exact absurd hlt (not_lt.mpr (hmax.2 S' T' hbip'))

/-- **Maximum-Cut Arrow-Disjoint Paths Corollary.**
Under the hypotheses of `exists_maxCutFlow`, the auxiliary flow network contains `F.card` pairwise
arrow-disjoint directed `source`-`sink` paths. -/
theorem exists_maxCutFlow_paths {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hmax : G.IsMaxCut S T)
    {F : Finset (Sym2 V)}
    (hF : ∀ u v : V, s(u, v) ∈ F → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T))
    {σ : Finset (V × V)} (hσ : IsEdgeSubsetOrientation G F σ) :
    ∃ P : Fin F.card → TauCeti.ArrowWalk (MaxCutFlowHom G S T σ) .source .sink,
      (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  obtain ⟨φ, hval, _, _, _⟩ := exists_maxCutFlow hmax hF hσ
  obtain ⟨k, P, hk, hpath, _, hdisj⟩ :=
    φ.exists_paths_card_eq_val (fun _ _ e ↦ φ.le_upper e)
  have hkeq : k = F.card := by omega
  subst hkeq
  exact ⟨P, hpath, hdisj⟩

end CutFlipAndFlow

end MaxCutFlowNetwork

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

open scoped MaxCutFlowVertex MaxCutFlowHom

/-- Concrete positive witness for `IsEdgeSubsetOrientation` on `⊤ : SimpleGraph (Fin 3)`,
orienting the single edge `s(0, 1)` as `(0, 1)`. -/
theorem exists_isEdgeSubsetOrientation_top_fin3 :
    ∃ (F : Finset (Sym2 (Fin 3))) (σ : Finset (Fin 3 × Fin 3)),
      F.Nonempty ∧ IsEdgeSubsetOrientation (⊤ : SimpleGraph (Fin 3)) F σ := by
  refine ⟨{s((0 : Fin 3), (1 : Fin 3))}, {((0 : Fin 3), (1 : Fin 3))},
    Finset.singleton_nonempty _, ?_⟩
  rw [isEdgeSubsetOrientation_iff]
  refine ⟨fun e he ↦ by rw [Finset.mem_singleton] at he; subst he; simp,
    fun p hp ↦ by rw [Finset.mem_singleton] at hp; subst hp; simp,
    fun u v huv ↦ ?_⟩
  rw [Finset.mem_singleton, Sym2.eq_iff] at huv
  simp only [Finset.mem_singleton, Prod.mk.injEq]
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Concrete negative witness for `IsEdgeSubsetOrientation` on `⊤ : SimpleGraph (Fin 3)`:
including both orientations `(0, 1)` and `(1, 0)` of `s(0, 1)` fails `IsEdgeSubsetOrientation`. -/
theorem exists_not_isEdgeSubsetOrientation_top_fin3 :
    ∃ (F : Finset (Sym2 (Fin 3))) (σ : Finset (Fin 3 × Fin 3)),
      ¬ IsEdgeSubsetOrientation (⊤ : SimpleGraph (Fin 3)) F σ := by
  refine ⟨{s((0 : Fin 3), (1 : Fin 3))},
    {((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (0 : Fin 3))}, ?_⟩
  rw [isEdgeSubsetOrientation_iff]
  intro h
  exact ((h.2.2 0 1 (Finset.mem_singleton_self _)).mp (by simp)) (by simp)

/-- Concrete witness for `exists_maxCutFlow` on `⊤ : SimpleGraph (Fin 3)` with maximum cut
`({0, 1}, {2})`, non-cut edge set `F = {s(0, 1)}`, and orientation `σ = {(0, 1)}`. -/
theorem exists_maxCutFlow_witness_top_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let S : Finset (Fin 3) := {0, 1}
    let T : Finset (Fin 3) := {2}
    let σ : Finset (Fin 3 × Fin 3) := {(0, 1)}
    ∃ φ : TauCeti.Flow (maxCutFlowCap G S T σ) .source .sink,
      φ.val = 1 ∧
      (∀ x y (e : MaxCutFlowHom G S T σ x y), φ.toFun e = 0 ∨ φ.toFun e = 1) := by
  intro G S T σ
  let F : Finset (Sym2 (Fin 3)) := {s(0, 1)}
  have hmax : G.IsMaxCut S T := by
    rw [isMaxCut_iff]
    refine ⟨by rw [isBipartition_iff]; decide, fun A B hAB ↦ ?_⟩
    have hcut : G.cutEdgeCount A B = A.card * B.card := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left]
      have hdeg : ∀ v ∈ A, G.degreeIn B v = B.card := fun v hv ↦ by
        rw [G.degreeIn_def, G.neighborFinsetIn_def]
        have hvB : v ∉ B := Finset.disjoint_left.mp hAB.1 hv
        have hfilt : B.filter (G.Adj v) = B := by
          ext w; simp only [Finset.mem_filter, G, top_adj, and_iff_left_iff_imp]
          intro hw hvw; exact hvB (hvw ▸ hw)
        rw [hfilt]
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
    have hST : G.cutEdgeCount S T = 2 := by rw [G.cutEdgeCount_def]; decide
    have hsum : A.card + B.card = 3 := by simpa using hAB.card_add_card
    rw [hcut, hST]
    rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 by omega) with h | h | h | h <;>
      simp [h, show B.card = 3 - A.card by omega]
  have hF : ∀ u v : Fin 3, s(u, v) ∈ F → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
    intro u v huv; rw [Finset.mem_singleton, Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S]
  have hσ : IsEdgeSubsetOrientation G F σ := by
    rw [isEdgeSubsetOrientation_iff]
    refine ⟨fun e he ↦ by rw [Finset.mem_singleton] at he; subst he; simp [G],
      fun p hp ↦ by rw [Finset.mem_singleton] at hp; subst hp; simp [F],
      fun u v huv ↦ ?_⟩
    rw [Finset.mem_singleton, Sym2.eq_iff] at huv
    simp only [σ, Finset.mem_singleton, Prod.mk.injEq]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨φ, hval, h01, _, _⟩ := exists_maxCutFlow hmax hF hσ
  exact ⟨φ, by simpa [F] using hval, h01⟩

end Witnesses

end Papers.arxiv_2303_02611
