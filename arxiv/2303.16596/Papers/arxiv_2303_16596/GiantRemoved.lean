module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LocalComponentAsymptotics
public import Papers.arxiv_2303_16596.GiantBounds
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Vertex-Exploded Configuration Model and Leaf-Deletion Correspondence

Vertex-explosion construction $\tilde{G}(S)$, configuration-model distribution invariance under
vertex explosion, multigraph isomorphism under red-vertex deletion, and exact connected-component
vertex and edge correspondence between the removed graph and the exploded configuration model from
Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after centrality-based
vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Main declarations

- `ExplodedVert`, `isRedVert`, `explodedDeg`, `redCount`, `explodeStubEquiv`, `explodeConfigEquiv`,
  `configProb_explodeConfigEquiv`: vertex-explosion construction and configuration-model
  distribution invariance (`\label{still a configuration model after vertex explosion with respect
  to degree}`).
- `removedGraph`, `redVertSet`, `explodedDeleteRedIso`, `removedGraph_reachable_iff`,
  `redInComp`, `survivingInComp`, `card_componentVertFinset_le_two_of_empty`,
  `survivingInComp_eq_component_and_edges`, `componentEdgeCount_survivingInComp`,
  `maxComponentVertices`, `maxComponentOpt`, `maxComponentEdges`, `redInLargest`: multigraph
  isomorphism under red-vertex deletion and exact component vertex/edge correspondence.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`):
  `\label{Intermediate construction}`,
  `\label{still a configuration model after vertex explosion with respect to degree}`,
  `\label{n_k tilde}`, `\label{n +}`, `\label{n tilde}`, `\label{equation comparison}`
  (lines 460–478, 680–812).
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology Finset ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal Graph Sym2

universe u

/-! ### 1. Vertex-Explosion Construction, Distribution Invariance, and Leaf Deletion -/

section VertexExplosion

variable {V : Type*}

/-- Vertex set of the vertex-exploded configuration model $\tilde{G}(S)$: surviving vertices
$v \notin S$ retain their degree, while each $v \in S$ explodes into $d(v)$ red degree-$1$
vertices. -/
abbrev ExplodedVert (d : V → ℕ) (S : Finset V) : Type _ :=
  {v : V // v ∉ S} ⊕ (Σ v : S, Fin (d v.1))

/-- Predicate identifying the newly created red degree-$1$ vertices in `ExplodedVert d S`. -/
def isRedVert (d : V → ℕ) (S : Finset V) : ExplodedVert d S → Prop
  | .inl _ => False
  | .inr _ => True

@[simp] theorem isRedVert_inl (d : V → ℕ) (S : Finset V) (v : {v : V // v ∉ S}) :
    isRedVert d S (.inl v) ↔ False := by unfold isRedVert; rfl

@[simp] theorem isRedVert_inr (d : V → ℕ) (S : Finset V) (u : Σ v : S, Fin (d v.1)) :
    isRedVert d S (.inr u) ↔ True := by unfold isRedVert; rfl

instance instDecidablePredIsRedVert (d : V → ℕ) (S : Finset V) :
    DecidablePred (isRedVert d S) := fun x ↦ by
  cases x
  · exact decidable_of_iff False (isRedVert_inl d S _).symm
  · exact decidable_of_iff True (isRedVert_inr d S _).symm

/-- Degree sequence $\tilde{\boldsymbol{d}}$ of the vertex-exploded configuration model:
surviving vertices retain $d(v)$, and red vertices have degree $1$. -/
@[expose] def explodedDeg (d : V → ℕ) (S : Finset V) : ExplodedVert d S → ℕ
  | .inl v => d v.1
  | .inr _ => 1

@[simp] theorem explodedDeg_inl (d : V → ℕ) (S : Finset V) (v : {v : V // v ∉ S}) :
    explodedDeg d S (.inl v) = d v.1 := rfl

@[simp] theorem explodedDeg_inr (d : V → ℕ) (S : Finset V) (u : Σ v : S, Fin (d v.1)) :
    explodedDeg d S (.inr u) = 1 := rfl

/-- Total number of red vertices $n_+ = \sum_{v \in S} d(v)$. -/
def redCount (d : V → ℕ) (S : Finset V) : ℕ := ∑ v ∈ S, d v

theorem redCount_def (d : V → ℕ) (S : Finset V) : redCount d S = ∑ v ∈ S, d v := by
  unfold redCount; rfl

theorem card_redVert (d : V → ℕ) (S : Finset V) :
    Fintype.card (Σ v : S, Fin (d v.1)) = redCount d S := by
  rw [Fintype.card_sigma, redCount_def]
  simpa only [Fintype.card_fin] using (Finset.sum_coe_sort S d)

theorem card_explodedVert [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    Fintype.card (ExplodedVert d S) = Fintype.card V - #S + redCount d S := by
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_coe, card_redVert]

theorem card_explodedVert_of_one_le [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Finset V)
    (hpos : ∀ v ∈ S, 1 ≤ d v) :
    Fintype.card (ExplodedVert d S) = Fintype.card V + ∑ v ∈ S, (d v - 1) := by
  rw [card_explodedVert, redCount_def]
  have hle : #S ≤ Fintype.card V := Finset.card_le_univ S
  have hsum : ∑ v ∈ S, d v = #S + ∑ v ∈ S, (d v - 1) := by
    calc ∑ v ∈ S, d v = ∑ v ∈ S, (1 + (d v - 1)) :=
          Finset.sum_congr rfl fun v hv ↦ by have := hpos v hv; omega
      _ = #S + ∑ v ∈ S, (d v - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

theorem degreeSequenceSum_explodedDeg [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    degreeSequenceSum (explodedDeg d S) = degreeSequenceSum d := by
  rw [degreeSequenceSum_def, degreeSequenceSum_def, Fintype.sum_sum_type]
  have h1 : ∑ v : {v : V // v ∉ S}, explodedDeg d S (.inl v) = ∑ v ∈ univ \ S, d v := by
    rw [← Finset.sum_coe_sort (univ \ S) d]
    exact Fintype.sum_equiv
      ({ toFun := fun v ↦ ⟨v.1, mem_sdiff.mpr ⟨mem_univ _, v.2⟩⟩
         invFun := fun v ↦ ⟨v.1, (mem_sdiff.mp v.2).2⟩
         left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } :
        {v : V // v ∉ S} ≃ ↥(univ \ S)) _ _ fun _ ↦ rfl
  have h2 : ∑ u : (Σ v : S, Fin (d v.1)), explodedDeg d S (.inr u) = ∑ v ∈ S, d v := by
    simp only [explodedDeg_inr, sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_sigma,
      Fintype.card_fin]
    exact Finset.sum_coe_sort S d
  rw [h1, h2, Finset.sum_sdiff (Finset.subset_univ S)]

theorem degreeCount_explodedDeg_of_ne_one [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Finset V)
    {i : ℕ} (hi : i ≠ 1) :
    degreeCount (explodedDeg d S) i = degreeCount d i - #(S.filter (d · = i)) := by
  have heq : univ.filter (explodedDeg d S · = i) ≃ {v : V // v ∉ S ∧ d v = i} :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => ⟨v.1, v.2, by simpa using mem_filter.mp hx⟩
        | .inr u => absurd (by simpa using (mem_filter.mp hx).2) hi.symm
      invFun := fun ⟨v, hv1, hv2⟩ ↦ ⟨.inl ⟨v, hv1⟩, mem_filter.mpr ⟨mem_univ _, hv2⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => rfl
        | .inr u => absurd (by simpa using (mem_filter.mp hx).2) hi.symm
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [degreeCount_def, ← Fintype.card_coe, Fintype.card_congr heq]
  have hs : (univ.filter (d · = i)).filter (· ∉ S) ≃ {v : V // v ∉ S ∧ d v = i} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, (mem_filter.mp hv).2, (mem_filter.mp (mem_filter.mp hv).1).2⟩
      invFun := fun ⟨v, hv1, hv2⟩ ↦ ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv2⟩, hv1⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Fintype.card_congr hs, Fintype.card_coe]
  have hpart := Finset.card_filter_add_card_filter_not (s := univ.filter (d · = i)) (· ∈ S)
  have h1 : (univ.filter (d · = i)).filter (· ∈ S) = S.filter (d · = i) := by
    ext v; simp [and_comm]
  rw [h1, ← degreeCount_def] at hpart; omega

theorem degreeCount_explodedDeg_one [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    degreeCount (explodedDeg d S) 1 =
      redCount d S + (degreeCount d 1 - #(S.filter (d · = 1))) := by
  have heq : univ.filter (explodedDeg d S · = 1) ≃
      ({v : V // v ∉ S ∧ d v = 1} ⊕ (Σ v : S, Fin (d v.1))) :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => .inl ⟨v.1, v.2, by simpa using mem_filter.mp hx⟩
        | .inr u => .inr u
      invFun := fun x ↦ match x with
        | .inl ⟨v, hv1, hv2⟩ => ⟨.inl ⟨v, hv1⟩, mem_filter.mpr ⟨mem_univ _, hv2⟩⟩
        | .inr u => ⟨.inr u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [degreeCount_def, ← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_sum,
    card_redVert]
  have hs : (univ.filter (d · = 1)).filter (· ∉ S) ≃ {v : V // v ∉ S ∧ d v = 1} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, (mem_filter.mp hv).2, (mem_filter.mp (mem_filter.mp hv).1).2⟩
      invFun := fun ⟨v, hv1, hv2⟩ ↦ ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv2⟩, hv1⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Fintype.card_congr hs, Fintype.card_coe]
  have hpart := Finset.card_filter_add_card_filter_not (s := univ.filter (d · = 1)) (· ∈ S)
  have h1 : (univ.filter (d · = 1)).filter (· ∈ S) = S.filter (d · = 1) := by
    ext v; simp [and_comm]
  rw [h1, ← degreeCount_def] at hpart; omega

/-- Canonical stub bijection `Stub d ≃ Stub (explodedDeg d S)` mapping surviving stubs to
surviving stubs and each stub `(v, i)` of an exploded vertex `v ∈ S` to the unique stub of the
red vertex `(⟨v, hv⟩, i)`. -/
def explodeStubEquiv [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    Stub d ≃ Stub (explodedDeg d S) where
  toFun s :=
    if h : s.1 ∈ S then ⟨.inr ⟨⟨s.1, h⟩, s.2⟩, ⟨0, Nat.zero_lt_one⟩⟩
    else ⟨.inl ⟨s.1, h⟩, s.2⟩
  invFun s' := match s' with
    | ⟨.inl v, i⟩ => ⟨v.1, i⟩
    | ⟨.inr ⟨v, i⟩, _⟩ => ⟨v.1, i⟩
  left_inv s := by
    by_cases h : s.1 ∈ S <;> simp [h]
  right_inv s' := by
    rcases s' with ⟨w | ⟨v, i⟩, j⟩
    · dsimp; simp [w.2]
    · dsimp; simp [v.2, Fin.eq_zero j]

@[simp] theorem explodeStubEquiv_inl [DecidableEq V] (d : V → ℕ) (S : Finset V) (v : V)
    (hv : v ∉ S) (i : Fin (d v)) :
    explodeStubEquiv d S ⟨v, i⟩ = ⟨.inl ⟨v, hv⟩, i⟩ := by
  unfold explodeStubEquiv; simp [hv]

@[simp] theorem explodeStubEquiv_inr [DecidableEq V] (d : V → ℕ) (S : Finset V) (v : V)
    (hv : v ∈ S) (i : Fin (d v)) :
    explodeStubEquiv d S ⟨v, i⟩ = ⟨.inr ⟨⟨v, hv⟩, i⟩, ⟨0, Nat.zero_lt_one⟩⟩ := by
  unfold explodeStubEquiv; simp [hv]

@[simp] theorem explodeStubEquiv_symm_inl [DecidableEq V] (d : V → ℕ) (S : Finset V)
    (v : {v : V // v ∉ S}) (i : Fin (d v.1)) :
    (explodeStubEquiv d S).symm ⟨.inl v, i⟩ = ⟨v.1, i⟩ := by
  unfold explodeStubEquiv; rfl

@[simp] theorem explodeStubEquiv_symm_inr [DecidableEq V] (d : V → ℕ) (S : Finset V)
    (u : Σ v : S, Fin (d v.1)) (j : Fin 1) :
    (explodeStubEquiv d S).symm ⟨.inr u, j⟩ = ⟨u.1.1, u.2⟩ := by
  unfold explodeStubEquiv; rfl

/-- Canonical configuration bijection `Configuration d ≃ Configuration (explodedDeg d S)`
transporting half-edge pairings along `explodeStubEquiv d S`. -/
def explodeConfigEquiv [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    Configuration d ≃ Configuration (explodedDeg d S) where
  toFun C := FixedPointFreeInvolution.ofFun
    (fun s' ↦ explodeStubEquiv d S (C ((explodeStubEquiv d S).symm s')))
    (fun s' ↦ by simp)
    (fun s' h ↦ C.apply_ne_self ((explodeStubEquiv d S).symm s')
      ((explodeStubEquiv d S).injective
        (h.trans ((explodeStubEquiv d S).apply_symm_apply s').symm)))
  invFun C' := FixedPointFreeInvolution.ofFun
    (fun s ↦ (explodeStubEquiv d S).symm (C' (explodeStubEquiv d S s)))
    (fun s ↦ by simp)
    (fun s h ↦ C'.apply_ne_self (explodeStubEquiv d S s)
      ((explodeStubEquiv d S).symm.injective
        (h.trans ((explodeStubEquiv d S).symm_apply_apply s).symm)))
  left_inv _ := FixedPointFreeInvolution.ext fun _ ↦ by simp
  right_inv _ := FixedPointFreeInvolution.ext fun _ ↦ by simp

@[simp] theorem explodeConfigEquiv_apply [DecidableEq V] (d : V → ℕ) (S : Finset V)
    (C : Configuration d) (s' : Stub (explodedDeg d S)) :
    explodeConfigEquiv d S C s' =
      explodeStubEquiv d S (C ((explodeStubEquiv d S).symm s')) := by
  unfold explodeConfigEquiv; rfl

/-- **Lemma 1.19**: the vertex-exploded configuration `explodeConfigEquiv d S C` of $C \sim
\mathrm{CM}_n(\boldsymbol{d})$ has the exact distribution
$\mathrm{CM}_{\tilde{n}}(\tilde{\boldsymbol{d}})$. -/
theorem configProb_explodeConfigEquiv [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Finset V)
    (P : Configuration (explodedDeg d S) → Prop) [DecidablePred P] :
    configProb d (fun C ↦ P (explodeConfigEquiv d S C)) = configProb (explodedDeg d S) P := by
  classical
  rw [configProb_def, configProb_def, Fintype.card_congr (explodeConfigEquiv d S)]; congr 2
  exact Finset.card_bij (fun C _ ↦ explodeConfigEquiv d S C)
    (fun _ hC ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hC).2⟩)
    (fun _ _ _ _ h ↦ (explodeConfigEquiv d S).injective h)
    (fun C' hC' ↦ ⟨(explodeConfigEquiv d S).symm C',
      mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hC').2⟩,
      (explodeConfigEquiv d S).apply_symm_apply C'⟩)

/-- The vertex-removed multigraph obtained from `C.toGraph` by deleting `S`. -/
def removedGraph {d : V → ℕ} (C : Configuration d) (S : Finset V) :
    Graph V (Sym2 (Stub d)) :=
  C.toGraph.deleteVerts (S : Set V)

theorem removedGraph_def {d : V → ℕ} (C : Configuration d) (S : Finset V) :
    removedGraph C S = C.toGraph.deleteVerts (S : Set V) := by
  unfold removedGraph; rfl

/-- The set of red degree-$1$ vertices in `ExplodedVert d S`. -/
def redVertSet (d : V → ℕ) (S : Finset V) : Set (ExplodedVert d S) :=
  {x : ExplodedVert d S | isRedVert d S x}

theorem redVertSet_def (d : V → ℕ) (S : Finset V) :
    redVertSet d S = {x : ExplodedVert d S | isRedVert d S x} := by
  unfold redVertSet; rfl

private theorem map_sym2_explodeStubEquiv_pair [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) (s : Stub d) :
    Sym2.map (explodeStubEquiv d S) s(s, C s) =
      s(explodeStubEquiv d S s, explodeConfigEquiv d S C (explodeStubEquiv d S s)) := by
  rw [Sym2.map_mk]; simp

/-- Canonical multigraph isomorphism between the red-vertex-deleted exploded multigraph
`(explodeConfigEquiv d S C).toGraph.deleteVerts (redVertSet d S)` and the vertex-removed
multigraph `removedGraph C S`. -/
noncomputable def explodedDeleteRedIso [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) :
    Graph.Iso ((explodeConfigEquiv d S C).toGraph.deleteVerts (redVertSet d S))
      (removedGraph C S) := by
  classical
  let G₁ := (explodeConfigEquiv d S C).toGraph.deleteVerts (redVertSet d S)
  let G₂ := removedGraph C S
  let eStub := explodeStubEquiv d S
  have hmemV₁ : ∀ x, x ∈ V(G₁) ↔ ¬ isRedVert d S x := fun x ↦ by
    simp [G₁, Graph.vertexSet_deleteVerts, redVertSet_def]
  have hmemV₂ : ∀ v, v ∈ V(G₂) ↔ v ∉ S := fun v ↦ by
    simp [G₂, removedGraph_def, Graph.vertexSet_deleteVerts]
  have hE₁ : ∀ e, e ∈ E(G₁) ↔ ∃ s : Stub d,
      e = s(eStub s, explodeConfigEquiv d S C (eStub s)) ∧ s.1 ∉ S ∧ (C s).1 ∉ S := fun e ↦ by
    simp only [G₁, Graph.edgeSet_deleteVerts, Configuration.toGraph_isLink, redVertSet_def,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, ⟨s', rfl, hs'⟩, hx, hy⟩
      obtain ⟨s, rfl⟩ := eStub.surjective s'
      have hnot_red : ∀ (a : Stub d), ¬ isRedVert d S (eStub a).1 → a.1 ∉ S := fun a ha hmem ↦ by
        apply ha
        change isRedVert d S (explodeStubEquiv d S a).1
        rw [explodeStubEquiv_inr d S a.1 hmem a.2]; exact trivial
      rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨s, rfl, hnot_red s hx, hnot_red (C s) (by simpa [eStub] using hy)⟩
      · exact ⟨s, rfl, hnot_red s hy, hnot_red (C s) (by simpa [eStub] using hx)⟩
    · rintro ⟨s, rfl, hs1, hs2⟩
      refine ⟨.inl ⟨s.1, hs1⟩, .inl ⟨(C s).1, hs2⟩,
        ⟨eStub s, rfl, .inl ⟨?_, ?_⟩⟩, by simp, by simp⟩
      · exact congrArg Sigma.fst (explodeStubEquiv_inl d S s.1 hs1 s.2)
      · change (explodeConfigEquiv d S C (explodeStubEquiv d S s)).1 = Sum.inl ⟨(C s).1, hs2⟩
        rw [explodeConfigEquiv_apply, Equiv.symm_apply_apply]
        exact congrArg Sigma.fst (explodeStubEquiv_inl d S (C s).1 hs2 (C s).2)
  have hE₂ : ∀ e, e ∈ E(G₂) ↔ ∃ s : Stub d, e = s(s, C s) ∧ s.1 ∉ S ∧ (C s).1 ∉ S := fun e ↦ by
    simp only [G₂, removedGraph_def, Graph.edgeSet_deleteVerts, Configuration.toGraph_isLink,
      SetLike.mem_coe]
    constructor
    · rintro ⟨x, y, ⟨s, rfl, hs⟩, hx, hy⟩
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨s, rfl, hx, hy⟩
      · exact ⟨s, rfl, hy, hx⟩
    · rintro ⟨s, rfl, hs1, hs2⟩
      exact ⟨s.1, (C s).1, ⟨s, rfl, .inl ⟨rfl, rfl⟩⟩, hs1, hs2⟩
  let toSurv : ∀ x : ExplodedVert d S, ¬ isRedVert d S x → {v : V // v ∉ S}
    | .inl v, _ => v
    | .inr u, h => False.elim (h (by simp))
  let vEquiv : V(G₁) ≃ V(G₂) :=
    { toFun := fun x ↦ ⟨(toSurv x.1 ((hmemV₁ x.1).mp x.2)).1,
        (hmemV₂ _).mpr (toSurv x.1 ((hmemV₁ x.1).mp x.2)).2⟩
      invFun := fun v ↦ ⟨.inl ⟨v.1, (hmemV₂ v.1).mp v.2⟩, (hmemV₁ _).mpr (by simp)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with v | u
        · rfl
        · exact absurd (by simp : isRedVert d S (.inr u)) ((hmemV₁ _).mp hx)
      right_inv := fun ⟨v, hv⟩ ↦ rfl }
  have hMap_mem : ∀ e : Sym2 (Stub d), e ∈ E(G₂) → Sym2.map eStub e ∈ E(G₁) := by
    intro e he; obtain ⟨s, rfl, hs1, hs2⟩ := (hE₂ e).mp he
    rw [hE₁]; exact ⟨s, map_sym2_explodeStubEquiv_pair C S s, hs1, hs2⟩
  have hSymmMap_mem : ∀ e' : Sym2 (Stub (explodedDeg d S)),
      e' ∈ E(G₁) → Sym2.map eStub.symm e' ∈ E(G₂) := by
    intro e' he'; obtain ⟨s, rfl, hs1, hs2⟩ := (hE₁ e').mp he'
    rw [hE₂]; refine ⟨s, ?_, hs1, hs2⟩
    rw [Sym2.map_mk]; simp [eStub]
  let eEquiv : E(G₁) ≃ E(G₂) :=
    { toFun := fun e' ↦ ⟨Sym2.map eStub.symm e'.1, hSymmMap_mem e'.1 e'.2⟩
      invFun := fun e ↦ ⟨Sym2.map eStub e.1, hMap_mem e.1 e.2⟩
      left_inv := fun e' ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun e ↦ Subtype.ext (by simp [Sym2.map_map]) }
  refine
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      map_isLink_iff := fun e' x y ↦ ?_ }
  have hx_inl : ∃ v : {v : V // v ∉ S}, x.1 = .inl v := by
    rcases h : x.1 with v | u
    · exact ⟨v, rfl⟩
    · exact False.elim ((hmemV₁ x.1).mp x.2 (by simp [h]))
  have hy_inl : ∃ w : {v : V // v ∉ S}, y.1 = .inl w := by
    rcases h : y.1 with w | u
    · exact ⟨w, rfl⟩
    · exact False.elim ((hmemV₁ y.1).mp y.2 (by simp [h]))
  obtain ⟨v, hxv⟩ := hx_inl
  obtain ⟨w, hyw⟩ := hy_inl
  have hvx : (vEquiv x).1 = v.1 := by
    rcases x with ⟨x1, hx1⟩; dsimp [vEquiv]
    rcases x1 with v' | u
    · simp only [Sum.inl.injEq] at hxv; subst hxv; rfl
    · cases hxv
  have hwy : (vEquiv y).1 = w.1 := by
    rcases y with ⟨y1, hy1⟩; dsimp [vEquiv]
    rcases y1 with w' | u
    · simp only [Sum.inl.injEq] at hyw; subst hyw; rfl
    · cases hyw
  have he_symm : Sym2.map eStub (eEquiv e').1 = e'.1 := by
    change Sym2.map eStub (Sym2.map eStub.symm e'.1) = e'.1
    simp [Sym2.map_map]
  simp only [G₁, G₂, removedGraph_def, Graph.deleteVerts_isLink, Configuration.toGraph_isLink,
    redVertSet_def, Set.mem_ofPred_eq, SetLike.mem_coe, hvx, hwy]
  constructor
  · rintro ⟨⟨s, hs_eq, hs_end⟩, hns, hnt⟩
    have he'_eq : e'.1 = s(eStub s, explodeConfigEquiv d S C (eStub s)) := by
      have hs' := congrArg (Sym2.map eStub) hs_eq
      rw [he_symm, map_sym2_explodeStubEquiv_pair] at hs'; exact hs'
    refine ⟨⟨eStub s, he'_eq, ?_⟩, ?_, ?_⟩
    · have hs_end' : (s.1 = v.1 ∧ (C s).1 = w.1) ∨ (s.1 = w.1 ∧ (C s).1 = v.1) := hs_end
      have he1 : ∀ {a : Stub d} {u : {z : V // z ∉ S}}, a.1 = u.1 →
          (eStub a).1 = .inl u := fun {a} {u} ha ↦ by
        have hau : a.1 ∉ S := ha ▸ u.2
        change (explodeStubEquiv d S a).1 = Sum.inl u
        rw [explodeStubEquiv_inl d S a.1 hau a.2]
        exact congrArg Sum.inl (Subtype.ext ha)
      have he2 : ∀ {a : Stub d} {u : {z : V // z ∉ S}}, (C a).1 = u.1 →
          (explodeConfigEquiv d S C (eStub a)).1 = .inl u := fun {a} {u} ha ↦ by
        have hau : (C a).1 ∉ S := ha ▸ u.2
        rw [explodeConfigEquiv_apply, Equiv.symm_apply_apply,
          explodeStubEquiv_inl d S (C a).1 hau (C a).2]
        exact congrArg Sum.inl (Subtype.ext ha)
      rcases hs_end' with ⟨hsv, hcw⟩ | ⟨hsw, hcv⟩
      · left; exact ⟨hxv ▸ he1 hsv, hyw ▸ he2 hcw⟩
      · right; exact ⟨hyw ▸ he1 hsw, hxv ▸ he2 hcv⟩
    · rw [hxv]; simp
    · rw [hyw]; simp
  · rintro ⟨⟨s', hs'_eq, hs'_end⟩, _, _⟩
    obtain ⟨s, rfl⟩ := eStub.surjective s'
    refine ⟨⟨s, ?_, ?_⟩, v.2, w.2⟩
    · change Sym2.map eStub.symm e'.1 = s(s, C s)
      rw [hs'_eq, Sym2.map_mk]; simp [eStub]
    · rcases hs'_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hxv] at h1; rw [hyw] at h2
        rw [explodeConfigEquiv_apply, Equiv.symm_apply_apply] at h2
        have hs1 : s.1 ∉ S := fun hs ↦ by
          change (explodeStubEquiv d S s).1 = Sum.inl v at h1
          rw [explodeStubEquiv_inr d S s.1 hs s.2] at h1; cases h1
        have hs2 : (C s).1 ∉ S := fun hs ↦ by
          change (explodeStubEquiv d S (C s)).1 = Sum.inl w at h2
          rw [explodeStubEquiv_inr d S (C s).1 hs (C s).2] at h2; cases h2
        left
        rw [explodeStubEquiv_inl d S s.1 hs1 s.2] at h1
        rw [explodeStubEquiv_inl d S (C s).1 hs2 (C s).2] at h2
        exact ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩
      · rw [hyw] at h1; rw [hxv] at h2
        rw [explodeConfigEquiv_apply, Equiv.symm_apply_apply] at h2
        have hs1 : s.1 ∉ S := fun hs ↦ by
          change (explodeStubEquiv d S s).1 = Sum.inl w at h1
          rw [explodeStubEquiv_inr d S s.1 hs s.2] at h1; cases h1
        have hs2 : (C s).1 ∉ S := fun hs ↦ by
          change (explodeStubEquiv d S (C s)).1 = Sum.inl v at h2
          rw [explodeStubEquiv_inr d S (C s).1 hs (C s).2] at h2; cases h2
        right
        rw [explodeStubEquiv_inl d S s.1 hs1 s.2] at h1
        rw [explodeStubEquiv_inl d S (C s).1 hs2 (C s).2] at h2
        exact ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩

private theorem toSimpleGraph_adj_of_deg_one {W : Type*} {d' : W → ℕ}
    (C' : Configuration d') {z : W} (hz : d' z = 1) {a b : W}
    (ha : C'.toSimpleGraph.Adj a z) (hb : C'.toSimpleGraph.Adj z b) : a = b := by
  have ha' := (Configuration.toSimpleGraph_adj C' z a).mp ha.symm
  have hb' := (Configuration.toSimpleGraph_adj C' z b).mp hb
  obtain ⟨sa, hsa⟩ := ha'.2
  obtain ⟨sb, hsb⟩ := hb'.2
  have hfin : sa = sb := Fin.val_injective (by omega : sa.1 = sb.1)
  rw [← hsa, ← hsb, hfin]

private theorem walk_deg_one_no_red_internal {V : Type*} [DecidableEq V] {d : V → ℕ}
    {S : Finset V} (C : Configuration d) :
    ∀ {a b : ExplodedVert d S} (p : (explodeConfigEquiv d S C).toSimpleGraph.Walk a b),
      p.IsPath → ¬ isRedVert d S a → ¬ isRedVert d S b →
      ∀ x ∈ p.support, ¬ isRedVert d S x := by
  intro a b p
  induction p with
  | nil =>
    intro _ ha _ x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rwa [hx]
  | @cons a c b hadj q ih =>
    intro hp ha hb x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_q
    · exact ha
    · have hc_nored : ¬ isRedVert d S c := fun hred ↦ by
        cases q with
        | nil => exact hb hred
        | @cons _ e _ he q' =>
          rcases c with _ | z
          · simp at hred
          · have hae : a = e := toSimpleGraph_adj_of_deg_one (explodeConfigEquiv d S C)
              (explodedDeg_inr d S z) hadj he
            have hnodup :
                (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons he q')).support.Nodup :=
              hp.support_nodup
            rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
              List.nodup_cons] at hnodup
            apply hnodup.1
            subst hae; simp
      exact ih hp.of_cons hc_nored hb x hx_q

private theorem walk_toGraph_deleteVerts {W : Type*} {d' : W → ℕ} (C' : Configuration d')
    (R : Set W) :
    ∀ {a b : W} (p : C'.toSimpleGraph.Walk a b),
      (∀ x ∈ p.support, x ∉ R) → (C'.toGraph.deleteVerts R).Reachable a b := by
  intro a b p
  induction p with
  | @nil a =>
    intro hmem
    exact Graph.Reachable.refl (by simp [Graph.vertexSet_deleteVerts, hmem a (by simp)])
  | @cons a c b hadj q ih =>
    intro hmem
    have ha : a ∉ R := hmem a (by simp)
    have hc : c ∉ R := hmem c (by simp)
    have hlink : (C'.toGraph.deleteVerts R).Adj a c := by
      rw [Graph.Adj]
      obtain ⟨hne, s, hs⟩ := (Configuration.toSimpleGraph_adj C' a c).mp hadj
      exact ⟨s(⟨a, s⟩, C' ⟨a, s⟩), (Graph.deleteVerts_isLink _ _).mpr
        ⟨(Configuration.toGraph_isLink _ _ _ _).mpr ⟨⟨a, s⟩, rfl, .inl ⟨rfl, hs⟩⟩, ha, hc⟩⟩
    obtain ⟨e, he⟩ := hlink
    exact (he.toWalk.reachable (by simp [Graph.vertexSet_deleteVerts, ha])).trans
      (ih fun x hx ↦ hmem x (by simp [hx]))

/-- Reachability of surviving vertices `u, w ∉ S` in `removedGraph C S` coincides with
reachability of `Sum.inl u` and `Sum.inl w` in `(explodeConfigEquiv d S C).toSimpleGraph`. -/
theorem removedGraph_reachable_iff [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) (u w : {v : V // v ∉ S}) :
    (removedGraph C S).Reachable u.1 w.1 ↔
      (explodeConfigEquiv d S C).toSimpleGraph.Reachable (.inl u) (.inl w) := by
  let Ctilde := explodeConfigEquiv d S C
  let iso := explodedDeleteRedIso C S
  let G₁ := Ctilde.toGraph.deleteVerts (redVertSet d S)
  have hu₁ : (.inl u : ExplodedVert d S) ∈ V(G₁) := by
    simp [G₁, Graph.vertexSet_deleteVerts, redVertSet_def]
  have hw₁ : (.inl w : ExplodedVert d S) ∈ V(G₁) := by
    simp [G₁, Graph.vertexSet_deleteVerts, redVertSet_def]
  have hiso_u : (iso.vertexEquiv ⟨.inl u, hu₁⟩ : V) = u.1 := rfl
  have hiso_w : (iso.vertexEquiv ⟨.inl w, hw₁⟩ : V) = w.1 := rfl
  have hG₁_iff : (removedGraph C S).Reachable u.1 w.1 ↔
      G₁.Reachable (.inl u) (.inl w) := by
    have hr := iso.reachable_iff ⟨.inl u, hu₁⟩ ⟨.inl w, hw₁⟩
    dsimp only [G₁, Ctilde]; simpa only [hiso_u, hiso_w] using hr
  rw [hG₁_iff]
  constructor
  · intro hr
    exact (Configuration.toGraph_reachable_iff Ctilde (.inl u) (.inl w)).mp
      (hr.mono (Graph.deleteVerts_le))
  · intro hr
    obtain ⟨p, hp⟩ := hr.exists_isPath
    exact walk_toGraph_deleteVerts Ctilde (redVertSet d S) p
      (fun x hx hxred ↦ walk_deg_one_no_red_internal C p hp (by simp) (by simp) x hx
        (by simpa [redVertSet_def] using hxred))

/-- Number of red vertices in a connected component `K` of `explodeConfigEquiv d S C`. -/
noncomputable def redInComp [Fintype V] [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent) : ℕ :=
  #((componentVertFinset (explodeConfigEquiv d S C) K).filter fun x ↦ isRedVert d S x)

theorem redInComp_def [Fintype V] [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent) :
    redInComp C S K =
      #((componentVertFinset (explodeConfigEquiv d S C) K).filter fun x ↦ isRedVert d S x) := by
  unfold redInComp; rfl

/-- Surviving vertex set in `V` matching a connected component `K` of `explodeConfigEquiv d S C`. -/
noncomputable def survivingInComp [Fintype V] [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent) :
    Finset V := by
  classical
  exact (univ.filter fun u : {v : V // v ∉ S} ↦ (.inl u : ExplodedVert d S) ∈ K.supp).image
    Subtype.val

theorem mem_survivingInComp [Fintype V] [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent) (v : V) :
    v ∈ survivingInComp C S K ↔
      ∃ hv : v ∉ S, (.inl ⟨v, hv⟩ : ExplodedVert d S) ∈ K.supp := by
  classical
  simp only [survivingInComp, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨huv ▸ u.2, by subst huv; exact hu⟩,
    fun ⟨hv, hsupp⟩ ↦ ⟨⟨v, hv⟩, hsupp, rfl⟩⟩

theorem card_survivingInComp [Fintype V] [DecidableEq V] {d : V → ℕ} (C : Configuration d)
    (S : Finset V) (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent) :
    #(survivingInComp C S K) =
      #(componentVertFinset (explodeConfigEquiv d S C) K) - redInComp C S K := by
  classical
  let Ctilde := explodeConfigEquiv d S C
  have hpart := Finset.card_filter_add_card_filter_not
    (s := componentVertFinset Ctilde K) (fun x ↦ isRedVert d S x)
  rw [← redInComp_def C S K] at hpart
  have heq : (componentVertFinset Ctilde K).filter (fun x ↦ ¬ isRedVert d S x) ≃
      survivingInComp C S K :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => ⟨v.1, (mem_survivingInComp C S K v.1).mpr
            ⟨v.2, (mem_componentVertFinset Ctilde K _).mp (mem_filter.mp hx).1⟩⟩
        | .inr u => absurd (by simp : isRedVert d S (.inr u)) (mem_filter.mp hx).2
      invFun := fun ⟨v, hv⟩ ↦
        let h := (mem_survivingInComp C S K v).mp hv
        ⟨.inl ⟨v, h.1⟩, mem_filter.mpr ⟨(mem_componentVertFinset Ctilde K _).mpr h.2, by simp⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with v | u
        · rfl
        · exact absurd (by simp : isRedVert d S (.inr u)) (mem_filter.mp hx).2
      right_inv := fun ⟨v, hv⟩ ↦ rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr heq, Fintype.card_coe]
  dsimp only [Ctilde] at *
  omega

private theorem reachable_of_mem_supp {W : Type*} {G : SimpleGraph W}
    {K : G.ConnectedComponent} {x y : W} (hx : x ∈ K.supp) (hy : y ∈ K.supp) :
    G.Reachable x y := by
  have h1 : G.connectedComponentMk x = K := (SimpleGraph.ConnectedComponent.mem_supp_iff K x).mp hx
  have h2 : G.connectedComponentMk y = K := (SimpleGraph.ConnectedComponent.mem_supp_iff K y).mp hy
  exact SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)

/-- A purely red connected component of `explodeConfigEquiv d S C` has at most `2` vertices. -/
theorem card_componentVertFinset_le_two_of_empty [Fintype V] [DecidableEq V] {d : V → ℕ}
    (C : Configuration d) (S : Finset V)
    (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent)
    (hem : survivingInComp C S K = ∅) :
    #(componentVertFinset (explodeConfigEquiv d S C) K) ≤ 2 := by
  classical
  let Ctilde := explodeConfigEquiv d S C
  obtain ⟨z0, hz0⟩ := K.nonempty_supp
  have hred_all : ∀ x ∈ componentVertFinset Ctilde K, isRedVert d S x := by
    intro x hx
    rcases x with v | u
    · exfalso
      have hv : v.1 ∈ survivingInComp C S K := (mem_survivingInComp C S K v.1).mpr
        ⟨v.2, (mem_componentVertFinset Ctilde K _).mp hx⟩
      rw [hem] at hv; exact Finset.notMem_empty _ hv
    · simp
  rcases z0 with v0 | u0
  · exfalso; exact hred_all (.inl v0) ((mem_componentVertFinset Ctilde K _).mpr hz0)
  · have hsub : componentVertFinset Ctilde K ⊆
        {.inr u0, (Ctilde ⟨.inr u0, ⟨0, Nat.zero_lt_one⟩⟩).1} := by
      intro x hx
      have hx_supp := (mem_componentVertFinset Ctilde K x).mp hx
      obtain ⟨p, hp⟩ := (reachable_of_mem_supp hz0 hx_supp).exists_isPath
      cases p with
      | nil => simp
      | @cons _ y _ hadj q =>
        have hyeq : y = (Ctilde ⟨.inr u0, ⟨0, Nat.zero_lt_one⟩⟩).1 := by
          obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj Ctilde (.inr u0) y).mp hadj
          rw [Fin.eq_zero s] at hs; exact hs.symm
        cases q with
        | nil => simp [hyeq]
        | @cons _ w _ hadj2 q2 =>
          exfalso
          have hyred : isRedVert d S y :=
            hred_all y ((mem_componentVertFinset Ctilde K y).mpr
              (K.mem_supp_of_adj_mem_supp hz0 hadj))
          rcases y with _ | uy
          · simp at hyred
          · have hzw : (.inr u0 : ExplodedVert d S) = w := toSimpleGraph_adj_of_deg_one Ctilde
              (explodedDeg_inr d S uy) hadj hadj2
            have hnodup := hp.support_nodup
            rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
              List.nodup_cons] at hnodup
            apply hnodup.1
            subst hzw; simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- If `survivingInComp C S K` is nonempty, it equals the vertex set of a connected component of
`removedGraph C S`, and every surviving component of `removedGraph C S` arises this way with
matching vertex count `#K - redInComp C S K` and edge count `e(K) - redInComp C S K`. -/
theorem survivingInComp_eq_component_and_edges [Fintype V] [DecidableEq V] {d : V → ℕ}
    (C : Configuration d) (S : Finset V)
    (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent)
    {v₀ : V} (hv₀ : v₀ ∈ survivingInComp C S K) :
    (∀ v : V, v ∈ survivingInComp C S K ↔ (removedGraph C S).Reachable v₀ v) ∧
      (∀ v ∈ survivingInComp C S K, v ∉ S) ∧
      (∀ v, (removedGraph C S).Reachable v₀ v → v ∈ survivingInComp C S K) ∧
      #(survivingInComp C S K) =
        #(componentVertFinset (explodeConfigEquiv d S C) K) - redInComp C S K := by
  obtain ⟨hv₀_ns, hv₀_supp⟩ := (mem_survivingInComp C S K v₀).mp hv₀
  let Ctilde := explodeConfigEquiv d S C
  have hiff : ∀ v : V, v ∈ survivingInComp C S K ↔ (removedGraph C S).Reachable v₀ v := fun v ↦ by
    constructor
    · intro hv
      obtain ⟨hv_ns, hv_supp⟩ := (mem_survivingInComp C S K v).mp hv
      exact (removedGraph_reachable_iff C S ⟨v₀, hv₀_ns⟩ ⟨v, hv_ns⟩).mpr
        (reachable_of_mem_supp hv₀_supp hv_supp)
    · intro hreach
      have hv_mem : v ∈ V(removedGraph C S) := hreach.right_mem
      have hv_ns : v ∉ S := by
        simpa [removedGraph_def, Graph.vertexSet_deleteVerts] using hv_mem
      have hreach_sg :
          Ctilde.toSimpleGraph.Reachable (.inl ⟨v₀, hv₀_ns⟩) (.inl ⟨v, hv_ns⟩) :=
        (removedGraph_reachable_iff C S ⟨v₀, hv₀_ns⟩ ⟨v, hv_ns⟩).mp hreach
      refine (mem_survivingInComp C S K v).mpr ⟨hv_ns, ?_⟩
      have hmk : Ctilde.toSimpleGraph.connectedComponentMk (.inl ⟨v, hv_ns⟩) = K :=
        (SimpleGraph.ConnectedComponent.sound hreach_sg).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff K _).mp hv₀_supp)
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff K _).mpr hmk
  refine ⟨hiff, fun v hv ↦ ((mem_survivingInComp C S K v).mp hv).1,
    fun v hv ↦ (hiff v).mpr hv, card_survivingInComp C S K⟩

/-- Exact edge-count identity for `survivingInComp C S K`: when `survivingInComp C S K` is
nonempty, removing the `redInComp C S K` red degree-$1$ vertices deletes `redInComp C S K`
edges, leaving `componentEdgeCount (explodeConfigEquiv d S C) K - redInComp C S K` edges. -/
theorem componentEdgeCount_survivingInComp [Fintype V] [DecidableEq V] {d : V → ℕ}
    (C : Configuration d) (S : Finset V)
    (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent)
    (hne : (survivingInComp C S K).Nonempty) :
    2 * (componentEdgeCount (explodeConfigEquiv d S C) K - redInComp C S K) =
      (∑ x ∈ (componentVertFinset (explodeConfigEquiv d S C) K).filter
          (fun x ↦ ¬ isRedVert d S x),
        explodedDeg d S x) - redInComp C S K ∧
    redInComp C S K ≤ componentEdgeCount (explodeConfigEquiv d S C) K := by
  classical
  let Ctilde := explodeConfigEquiv d S C
  have h2e := two_mul_componentEdgeCount Ctilde K
  have hsplit : ∑ x ∈ componentVertFinset Ctilde K, explodedDeg d S x =
      (∑ x ∈ (componentVertFinset Ctilde K).filter (fun x ↦ ¬ isRedVert d S x),
          explodedDeg d S x) +
        ∑ x ∈ (componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x),
          explodedDeg d S x := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (componentVertFinset Ctilde K)
      (fun x ↦ isRedVert d S x) (explodedDeg d S)).symm
  have hred_sum : ∑ x ∈ (componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x),
      explodedDeg d S x = redInComp C S K := by
    rw [redInComp_def]
    calc ∑ x ∈ (componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x),
            explodedDeg d S x
        = ∑ x ∈ (componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x), 1 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rcases x with _ | u
          · exfalso; simp at hx
          · rfl
      _ = #((componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x)) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hpartner : ∀ x ∈ (componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x),
      ∃ y ∈ (componentVertFinset Ctilde K).filter (fun x ↦ ¬ isRedVert d S x),
        Ctilde.toSimpleGraph.Adj x y := by
    intro x hx
    have hx_supp : x ∈ K.supp := (mem_componentVertFinset Ctilde K x).mp (mem_filter.mp hx).1
    have hx_red : isRedVert d S x := (mem_filter.mp hx).2
    obtain ⟨v0, hv0⟩ := hne
    obtain ⟨hv0_ns, hv0_supp⟩ := (mem_survivingInComp C S K v0).mp hv0
    obtain ⟨p, hp⟩ := (reachable_of_mem_supp hx_supp hv0_supp).exists_isPath
    cases p with
    | nil => simp at hx_red
    | @cons _ y _ hadj q =>
      have hy_supp : y ∈ K.supp := K.mem_supp_of_adj_mem_supp hx_supp hadj
      have hy_nored : ¬ isRedVert d S y := by
        intro hy_red
        cases q with
        | nil => simp at hy_red
        | @cons _ w _ hadj2 q2 =>
          rcases y with _ | uy
          · simp at hy_red
          · have hxw : x = w := toSimpleGraph_adj_of_deg_one Ctilde
              (explodedDeg_inr d S uy) hadj hadj2
            have hnodup := hp.support_nodup
            rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
              List.nodup_cons] at hnodup
            apply hnodup.1
            subst hxw; simp
      exact ⟨y, mem_filter.mpr ⟨(mem_componentVertFinset Ctilde K y).mpr hy_supp, hy_nored⟩, hadj⟩
  have hred_le_surv : redInComp C S K ≤
      ∑ x ∈ (componentVertFinset Ctilde K).filter (fun x ↦ ¬ isRedVert d S x),
        explodedDeg d S x := by
    have hcard_stub_red : redInComp C S K ≤
        #(univ.filter (fun s : Stub (explodedDeg d S) ↦
          s.1 ∈ (componentVertFinset Ctilde K).filter (fun x ↦ ¬ isRedVert d S x))) := by
      rw [redInComp_def]
      let rSub : Finset (Σ v : S, Fin (d v.1)) :=
        univ.filter (fun u ↦ (.inr u : ExplodedVert d S) ∈ componentVertFinset Ctilde K)
      have hr_eq : #((componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x)) = #rSub := by
        symm
        refine Finset.card_bij (fun u _ ↦ (.inr u : ExplodedVert d S))
          (fun u hu ↦ mem_filter.mpr ⟨(mem_filter.mp hu).2, by simp⟩)
          (fun _ _ _ _ h ↦ Sum.inr.inj h)
          (fun x hx ↦ match x with
            | .inl v => False.elim (by simp at hx)
            | .inr u => ⟨u, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).1⟩, rfl⟩)
      rw [hr_eq]
      refine Finset.card_le_card_of_injOn (fun u ↦ Ctilde ⟨.inr u, ⟨0, Nat.zero_lt_one⟩⟩) ?_ ?_
      · intro u hu
        have hx : (.inr u : ExplodedVert d S) ∈
            (componentVertFinset Ctilde K).filter (fun x ↦ isRedVert d S x) :=
          mem_filter.mpr ⟨(mem_filter.mp hu).2, by simp⟩
        obtain ⟨y, hy, hadj⟩ := hpartner (.inr u) hx
        have hC : (Ctilde ⟨.inr u, ⟨0, Nat.zero_lt_one⟩⟩).1 = y := by
          obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj Ctilde (.inr u) y).mp hadj
          rw [Fin.eq_zero s] at hs; exact hs
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hC ▸ hy⟩)
      · intro u₁ _ u₂ _ hxy
        have h0 := congrArg Ctilde hxy
        simp only [Ctilde.apply_apply] at h0
        exact Sum.inr.inj (congrArg Sigma.fst h0)
    rw [card_filter_stub_fst_mem] at hcard_stub_red
    exact hcard_stub_red
  dsimp only [Ctilde] at *
  have hmain : 2 * componentEdgeCount (explodeConfigEquiv d S C) K =
      (∑ x ∈ (componentVertFinset (explodeConfigEquiv d S C) K).filter
          (fun x ↦ ¬ isRedVert d S x),
        explodedDeg d S x) + redInComp C S K := by
    rw [h2e, hsplit, hred_sum]
  have hle : redInComp C S K ≤ componentEdgeCount (explodeConfigEquiv d S C) K := by omega
  refine ⟨by omega, hle⟩

/-- Vertex count of the largest connected component of the vertex-removed multigraph
`removedGraph C S`. -/
noncomputable def maxComponentVertices {d : V → ℕ}
    (C : Configuration d) (S : Finset V) : ℕ :=
  (removedGraph C S).maxComponentCard

theorem maxComponentVertices_def {d : V → ℕ}
    (C : Configuration d) (S : Finset V) :
    maxComponentVertices C S = (removedGraph C S).maxComponentCard := by
  unfold maxComponentVertices; rfl

/-- Selected largest connected component of `removedGraph C S` (or `none` when all vertices are
removed). -/
noncomputable def maxComponentOpt {d : V → ℕ}
    (C : Configuration d) (S : Finset V) : Option (removedGraph C S).ConnectedComponent := by
  classical
  exact if h : ∃ K : (removedGraph C S).ConnectedComponent,
      V(K.1).ncard = maxComponentVertices C S then some h.choose else none

theorem maxComponentOpt_def {d : V → ℕ}
    (C : Configuration d) (S : Finset V) :
    maxComponentOpt C S = by
      classical
      exact if h : ∃ K : (removedGraph C S).ConnectedComponent,
          V(K.1).ncard = maxComponentVertices C S then some h.choose else none := by
  unfold maxComponentOpt; rfl

/-- Edge count of the selected largest connected component of `removedGraph C S`. -/
noncomputable def maxComponentEdges {d : V → ℕ}
    (C : Configuration d) (S : Finset V) : ℕ :=
  match maxComponentOpt C S with
  | some K => E(K.1).ncard
  | none => 0

theorem maxComponentEdges_def {d : V → ℕ}
    (C : Configuration d) (S : Finset V) :
    maxComponentEdges C S = match maxComponentOpt C S with
      | some K => E(K.1).ncard
      | none => 0 := by
  unfold maxComponentEdges; rfl

/-- Number of red degree-$1$ vertices in the selected largest component of
`explodeConfigEquiv d S C`. -/
noncomputable def redInLargest [Fintype V] [DecidableEq V] {d : V → ℕ}
    (C : Configuration d) (S : Finset V) : ℕ :=
  match (explodeConfigEquiv d S C).largestComponentOpt with
  | some K => redInComp C S K
  | none => 0

end VertexExplosion

end Papers.arxiv_2303_16596

end
