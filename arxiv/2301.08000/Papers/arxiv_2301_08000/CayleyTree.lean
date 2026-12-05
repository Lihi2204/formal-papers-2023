module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Miranda, Mattia Frasca, Ernesto
   Estrada, "Topologically-induced suppression of explosive synchronization", arXiv:2301.08000
   (v2), https://arxiv.org/abs/2301.08000, DOI: https://doi.org/10.1063/5.0142418. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_08000.Model
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Irregular Cayley Trees and Degree Orbit Clusters

This module formalizes the irregular Cayley graph (finite Bethe-like rooted tree) of maximum
degree `k` introduced by Miranda, Frasca, and Estrada (`arXiv:2301.08000v2`, Section IV.A.1):
a central root vertex of degree `k`, surrounded by concentric orbits at depth `d ∈ {1, …, k - 1}`
whose vertices have degree `k - d`, terminating in leaves of degree `1` at depth `k - 1`.

## Main declarations

* `Papers.arxiv_2301_08000.CayleyNode` and `Papers.arxiv_2301_08000.CayleyVertex`:
  depth-indexed vertices of the irregular Cayley tree of maximum degree `k`.
* `Papers.arxiv_2301_08000.irregularCayleyGraph`: the undirected adjacency relation connecting
  each non-root vertex to its unique parent.
* `Papers.arxiv_2301_08000.irregularCayleyGraph_isTree`: proof that `irregularCayleyGraph k` is
  a tree for every `1 ≤ k`.
* `Papers.arxiv_2301_08000.irregularCayleyGraph_degree_root` and
  `Papers.arxiv_2301_08000.irregularCayleyGraph_degree_of_pos_depth`: exact vertex degrees
  `k` at the root and `k - d` at depth `d > 0`.
* `Papers.arxiv_2301_08000.degreeCluster_irregularCayleyGraph`: identification of the
  degree cluster `C_{k - d}` with the `d`-th depth orbit.
* `Papers.arxiv_2301_08000.card_cayleyVertex_five`: vertex count `|V| = 81` at `k = 5`.

## Source correspondence

* Section IV.A.1 (`DraftCayley.tex`): irregular Cayley graph of maximum degree `k` (with
  numerical study at `k = 5`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2301_08000

section CayleyVertices

/-- Depth-indexed nodes of the irregular Cayley tree of maximum degree `k`: `.root` sits at depth
`0` with `k` children, and each node at depth `0 < d < k - 1` has `k - d - 1` children. -/
inductive CayleyNode (k : ℕ) : ℕ → Type
  | root : CayleyNode k 0
  | step {d : ℕ} (hd : d + 1 < k) (p : CayleyNode k d)
      (i : Fin (if d = 0 then k else k - d - 1)) : CayleyNode k (d + 1)

/-- Vertex type of the irregular Cayley tree of maximum degree `k`, pairing depth `d : Fin k`
with a node at depth `d`. -/
abbrev CayleyVertex (k : ℕ) := Σ d : Fin k, CayleyNode k d.1

/-- Structural decidable equality on `CayleyNode k d`. -/
def decEqCayleyNode {k : ℕ} : ∀ {d : ℕ} (a b : CayleyNode k d), Decidable (a = b)
  | 0, .root, .root => isTrue rfl
  | _ + 1, .step _ p₁ i₁, .step _ p₂ i₂ =>
    match decEqCayleyNode p₁ p₂, decEq i₁ i₂ with
    | isTrue hp, isTrue hi => isTrue (by subst hp; subst hi; rfl)
    | isFalse hp, _ => isFalse (fun h ↦ by cases h; exact hp rfl)
    | _, isFalse hi => isFalse (fun h ↦ by cases h; exact hi rfl)

instance instDecidableEqCayleyNode (k d : ℕ) : DecidableEq (CayleyNode k d) :=
  decEqCayleyNode

/-- Layer-by-layer `Fintype` structure on `CayleyNode k d`. -/
instance instFintypeCayleyNode (k : ℕ) : ∀ d : ℕ, Fintype (CayleyNode k d)
  | 0 => Fintype.ofEquiv Unit
    { toFun := fun _ ↦ .root
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun | .root => rfl }
  | d + 1 =>
    if hd : d + 1 < k then
      let _ : Fintype (CayleyNode k d) := instFintypeCayleyNode k d
      Fintype.ofEquiv (CayleyNode k d × Fin (if d = 0 then k else k - d - 1))
        { toFun := fun ⟨p, i⟩ ↦ .step hd p i
          invFun := fun | .step _ p i => ⟨p, i⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun | .step _ _ _ => rfl }
    else
      Fintype.ofEquiv Empty
        { toFun := fun e ↦ e.elim
          invFun := fun | .step h _ _ => absurd h hd
          left_inv := fun e ↦ e.elim
          right_inv := fun | .step h _ _ => absurd h hd }

/-- Cardinality of the depth-`0` layer of `CayleyNode k`. -/
theorem card_cayleyNode_zero (k : ℕ) : Fintype.card (CayleyNode k 0) = 1 := by
  have e : CayleyNode k 0 ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ .root
      left_inv := fun | .root => rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_unit]

/-- Recurrence for the cardinality of the depth-`(d + 1)` layer of `CayleyNode k`. -/
theorem card_cayleyNode_succ (k d : ℕ) :
    Fintype.card (CayleyNode k (d + 1)) =
      if d + 1 < k then
        Fintype.card (CayleyNode k d) * (if d = 0 then k else k - d - 1)
      else 0 := by
  by_cases hd : d + 1 < k
  · have e : CayleyNode k (d + 1) ≃ CayleyNode k d × Fin (if d = 0 then k else k - d - 1) :=
      { toFun := fun | .step _ p i => ⟨p, i⟩
        invFun := fun ⟨p, i⟩ ↦ .step hd p i
        left_inv := fun | .step _ _ _ => rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    simp [Fintype.card_congr e, hd]
  · have e : CayleyNode k (d + 1) ≃ Empty :=
      { toFun := fun | .step h _ _ => absurd h hd
        invFun := fun x ↦ x.elim
        left_inv := fun | .step h _ _ => absurd h hd
        right_inv := fun x ↦ x.elim }
    simp [Fintype.card_congr e, hd]

/-- For `k = 5` (`DraftCayley.tex` Section IV.A.1), the irregular Cayley tree has
`1 + 5 + 15 + 30 + 30 = 81` vertices. -/
theorem card_cayleyVertex_five : Fintype.card (CayleyVertex 5) = 81 := by
  rw [Fintype.card_sigma, Fin.sum_univ_five]
  have hv3 : (3 : Fin 5).1 = 3 := rfl
  have hv4 : (4 : Fin 5).1 = 4 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4]
  have h0 : Fintype.card (CayleyNode 5 0) = 1 := card_cayleyNode_zero 5
  have h1 : Fintype.card (CayleyNode 5 1) = 5 := by
    rw [card_cayleyNode_succ, h0]; decide
  have h2 : Fintype.card (CayleyNode 5 2) = 15 := by
    rw [card_cayleyNode_succ, h1]; decide
  have h3 : Fintype.card (CayleyNode 5 3) = 30 := by
    rw [card_cayleyNode_succ, h2]; decide
  have h4 : Fintype.card (CayleyNode 5 4) = 30 := by
    rw [card_cayleyNode_succ, h3]; decide
  omega

/-- Immediate parent of a vertex in the irregular Cayley tree (`none` for the root). -/
@[expose]
def cayleyParent {k : ℕ} : CayleyVertex k → Option (CayleyVertex k)
  | ⟨⟨0, _⟩, .root⟩ => none
  | ⟨⟨d + 1, hd⟩, .step _ p _⟩ => some ⟨⟨d, Nat.lt_of_succ_lt hd⟩, p⟩

@[simp]
theorem cayleyParent_root {k : ℕ} (hk : 0 < k) :
    cayleyParent (⟨⟨0, hk⟩, .root⟩ : CayleyVertex k) = none := rfl

@[simp]
theorem cayleyParent_step {k d : ℕ} (hd : d + 1 < k) (hd' : d + 1 < k) (p : CayleyNode k d)
    (i : Fin (if d = 0 then k else k - d - 1)) :
    cayleyParent (⟨⟨d + 1, hd⟩, .step hd' p i⟩ : CayleyVertex k) =
      some ⟨⟨d, Nat.lt_of_succ_lt hd⟩, p⟩ := rfl

private lemma cayleyParent_eq_some_depth {k : ℕ} {u v : CayleyVertex k}
    (h : cayleyParent u = some v) : u.1.1 = v.1.1 + 1 := by
  rcases u with ⟨⟨_ | d, hd⟩, node⟩
  · cases node
    simp at h
  · cases node with
    | step hd' p i =>
      simp only [cayleyParent_step, Option.some.injEq] at h
      subst h
      rfl

/-- `i`-th child of a vertex `v` at depth `v.1.1` when `v.1.1 + 1 < k`. -/
def cayleyChild {k : ℕ} (v : CayleyVertex k) (hd : v.1.1 + 1 < k)
    (i : Fin (if v.1.1 = 0 then k else k - v.1.1 - 1)) : CayleyVertex k :=
  ⟨⟨v.1.1 + 1, hd⟩, .step hd v.2 i⟩

@[simp]
theorem cayleyParent_cayleyChild {k : ℕ} (v : CayleyVertex k) (hd : v.1.1 + 1 < k)
    (i : Fin (if v.1.1 = 0 then k else k - v.1.1 - 1)) :
    cayleyParent (cayleyChild v hd i) = some v := by
  rcases v with ⟨⟨d, hd₀⟩, node⟩
  rfl

theorem cayleyChild_injective {k : ℕ} (v : CayleyVertex k) (hd : v.1.1 + 1 < k) :
    Function.Injective (cayleyChild v hd) := by
  intro i j hij
  rcases v with ⟨⟨d, hd₀⟩, node⟩
  simp only [cayleyChild, Sigma.mk.injEq, heq_eq_eq, true_and] at hij
  cases hij
  rfl

end CayleyVertices

section CayleyGraph

/-- The irregular Cayley graph of maximum degree `k` (`DraftCayley.tex` Section IV.A.1):
two vertices are adjacent iff one is the immediate parent of the other. -/
def irregularCayleyGraph (k : ℕ) : SimpleGraph (CayleyVertex k) where
  Adj u v := cayleyParent u = some v ∨ cayleyParent v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h <;>
    · have hd := cayleyParent_eq_some_depth h
      omega⟩

/-- Unfolding lemma for `irregularCayleyGraph`. -/
theorem irregularCayleyGraph_def (k : ℕ) :
    irregularCayleyGraph k =
      { Adj := fun u v ↦ cayleyParent u = some v ∨ cayleyParent v = some u
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with h | h <;>
          · have hd := cayleyParent_eq_some_depth h
            omega⟩ } := by
  rw [irregularCayleyGraph]

@[simp]
theorem irregularCayleyGraph_adj_iff (k : ℕ) (u v : CayleyVertex k) :
    (irregularCayleyGraph k).Adj u v ↔ cayleyParent u = some v ∨ cayleyParent v = some u := by
  rw [irregularCayleyGraph]

instance instDecidableRelIrregularCayleyGraphAdj (k : ℕ) :
    DecidableRel (irregularCayleyGraph k).Adj :=
  fun u v ↦ decidable_of_iff (cayleyParent u = some v ∨ cayleyParent v = some u)
    (irregularCayleyGraph_adj_iff k u v).symm

private lemma reachable_root_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ} (hd : d < k) (node : CayleyNode k d),
      (irregularCayleyGraph k).Reachable ⟨⟨0, hk⟩, .root⟩ ⟨⟨d, hd⟩, node⟩
  | 0, _, .root => Reachable.refl _
  | d + 1, hd, .step hd' p i => by
    have hadj : (irregularCayleyGraph k).Adj ⟨⟨d, Nat.lt_of_succ_lt hd⟩, p⟩
        ⟨⟨d + 1, hd⟩, .step hd' p i⟩ :=
      (irregularCayleyGraph_adj_iff k _ _).mpr (Or.inr (cayleyParent_step hd hd' p i))
    exact (reachable_root_aux hk (Nat.lt_of_succ_lt hd) p).trans hadj.reachable

private lemma cayleyParent_eq_some_of_adj_of_depth_le {k : ℕ} {w u : CayleyVertex k}
    (hadj : (irregularCayleyGraph k).Adj w u) (hle : u.1.1 ≤ w.1.1) :
    cayleyParent w = some u := by
  rcases (irregularCayleyGraph_adj_iff k w u).mp hadj with h | h
  · exact h
  · have hd := cayleyParent_eq_some_depth h
    omega

/-- For every `1 ≤ k`, the irregular Cayley graph `irregularCayleyGraph k` is a tree. -/
theorem irregularCayleyGraph_isTree {k : ℕ} (hk : 1 ≤ k) :
    (irregularCayleyGraph k).IsTree where
  connected :=
    let _ : Nonempty (CayleyVertex k) := ⟨⟨⟨0, hk⟩, .root⟩⟩
    Connected.mk fun u v ↦
      (reachable_root_aux hk u.1.2 u.2).symm.trans (reachable_root_aux hk v.1.2 v.2)
  isAcyclic v c hc := by
    have hsupp_ne : c.support.toFinset.Nonempty :=
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    let S := c.support.toFinset.image (fun u : CayleyVertex k ↦ u.1.1)
    have hS_ne : S.Nonempty := hsupp_ne.image _
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
    have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
    have hle_all : ∀ u ∈ c.support, u.1.1 ≤ w.1.1 := by
      intro u hu
      rw [hw_max]
      exact Finset.le_max' S u.1.1
        (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu))
    let c' := c.rotate w hw
    have hc' : c'.IsCycle := hc.rotate hw
    have hsnd_mem : c'.snd ∈ c'.support :=
      c'.getVert_mem_support 1
    have hpen_mem : c'.penultimate ∈ c'.support :=
      c'.getVert_mem_support (c'.length - 1)
    have hsnd_le : c'.snd.1.1 ≤ w.1.1 :=
      hle_all c'.snd ((Walk.mem_support_rotate_iff c w hw).mp hsnd_mem)
    have hpen_le : c'.penultimate.1.1 ≤ w.1.1 :=
      hle_all c'.penultimate ((Walk.mem_support_rotate_iff c w hw).mp hpen_mem)
    have hsnd_parent : cayleyParent w = some c'.snd :=
      cayleyParent_eq_some_of_adj_of_depth_le (c'.adj_snd hc'.not_nil) hsnd_le
    have hpen_parent : cayleyParent w = some c'.penultimate :=
      cayleyParent_eq_some_of_adj_of_depth_le (c'.adj_penultimate hc'.not_nil).symm hpen_le
    have heq : c'.snd = c'.penultimate :=
      Option.some.inj (hsnd_parent.symm.trans hpen_parent)
    exact hc'.snd_ne_penultimate heq

private lemma cayleyParent_eq_some_iff_exists_child {k : ℕ} (v w : CayleyVertex k) :
    cayleyParent w = some v ↔
      ∃ (hd : v.1.1 + 1 < k) (i : Fin (if v.1.1 = 0 then k else k - v.1.1 - 1)),
        w = cayleyChild v hd i := by
  constructor
  · intro h
    rcases w with ⟨⟨_ | d, hd⟩, node⟩
    · cases node
      simp at h
    · cases node with
      | step hd' p i =>
        simp only [cayleyParent_step, Option.some.injEq] at h
        subst h
        exact ⟨hd, i, rfl⟩
  · rintro ⟨hd, i, rfl⟩
    exact cayleyParent_cayleyChild v hd i

private lemma neighborFinset_eq_image_children_of_depth_zero {k : ℕ} (hk : 2 ≤ k) :
    (irregularCayleyGraph k).neighborFinset ⟨⟨0, by omega⟩, .root⟩ =
      Finset.univ.image (cayleyChild (⟨⟨0, by omega⟩, .root⟩ : CayleyVertex k) (by simpa)) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, irregularCayleyGraph_adj_iff, cayleyParent_root,
    reduceCtorEq, false_or, Finset.mem_image, Finset.mem_univ, true_and,
    cayleyParent_eq_some_iff_exists_child]
  constructor
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨by simpa, i, rfl⟩

/-- The root of `irregularCayleyGraph k` (`2 ≤ k`) has degree `k`. -/
theorem irregularCayleyGraph_degree_root {k : ℕ} (hk : 2 ≤ k) :
    (irregularCayleyGraph k).degree ⟨⟨0, by omega⟩, .root⟩ = k := by
  let r : CayleyVertex k := ⟨⟨0, by omega⟩, .root⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_eq_image_children_of_depth_zero hk,
    Finset.card_image_of_injective _ (cayleyChild_injective r _), Finset.card_fin]
  simp

private lemma neighborFinset_of_pos_depth_lt {k : ℕ} (v : CayleyVertex k) (hv : 0 < v.1.1)
    (hchild : v.1.1 + 1 < k) :
    ∃ p : CayleyVertex k,
      cayleyParent v = some p ∧
      (irregularCayleyGraph k).neighborFinset v =
        insert p (Finset.univ.image (cayleyChild v hchild)) ∧
      p ∉ Finset.univ.image (cayleyChild v hchild) := by
  rcases v with ⟨⟨_ | d, hd⟩, node⟩
  · simp at hv
  · cases node with
    | step hd' p₀ idx =>
      let par : CayleyVertex k := ⟨⟨d, Nat.lt_of_succ_lt hd⟩, p₀⟩
      refine ⟨par, rfl, ?_, ?_⟩
      · ext w
        simp only [SimpleGraph.mem_neighborFinset, irregularCayleyGraph_adj_iff,
          cayleyParent_step, Option.some.injEq, Finset.mem_insert,
          Finset.mem_image, Finset.mem_univ, true_and, cayleyParent_eq_some_iff_exists_child]
        constructor
        · rintro (hpar | ⟨_, i, rfl⟩)
          · exact Or.inl hpar.symm
          · exact Or.inr ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hchild, i, rfl⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        have hdepth := congrArg (fun u : CayleyVertex k ↦ u.1.1) hi
        simp [par, cayleyChild] at hdepth
        omega

private lemma neighborFinset_of_pos_depth_not_lt {k : ℕ} (v : CayleyVertex k) (hv : 0 < v.1.1)
    (hnochild : ¬ v.1.1 + 1 < k) :
    ∃ p : CayleyVertex k,
      cayleyParent v = some p ∧
      (irregularCayleyGraph k).neighborFinset v = {p} := by
  rcases v with ⟨⟨_ | d, hd⟩, node⟩
  · simp at hv
  · cases node with
    | step hd' p₀ idx =>
      let par : CayleyVertex k := ⟨⟨d, Nat.lt_of_succ_lt hd⟩, p₀⟩
      refine ⟨par, rfl, ?_⟩
      ext w
      simp only [SimpleGraph.mem_neighborFinset, irregularCayleyGraph_adj_iff,
        cayleyParent_step, Option.some.injEq, Finset.mem_singleton,
        cayleyParent_eq_some_iff_exists_child]
      constructor
      · rintro (hpar | ⟨hlt, _, _⟩)
        · exact hpar.symm
        · exact absurd hlt hnochild
      · rintro rfl
        exact Or.inl rfl

/-- Every vertex `v` at positive depth `d = v.1.1 > 0` in `irregularCayleyGraph k` has degree
`k - d` (`1` parent plus `k - d - 1` children when `d + 1 < k`, and `1` parent when
`d = k - 1`). -/
theorem irregularCayleyGraph_degree_of_pos_depth {k : ℕ} (v : CayleyVertex k) (hv : 0 < v.1.1) :
    (irregularCayleyGraph k).degree v = k - v.1.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hchild : v.1.1 + 1 < k
  · obtain ⟨p, _, hnf, hp_not_mem⟩ := neighborFinset_of_pos_depth_lt v hv hchild
    rw [hnf, Finset.card_insert_of_notMem hp_not_mem,
      Finset.card_image_of_injective _ (cayleyChild_injective v hchild), Finset.card_fin,
      ite_eq_right_iff.mpr (by omega)]
    omega
  · obtain ⟨p, _, hnf⟩ := neighborFinset_of_pos_depth_not_lt v hv hchild
    have hd_lt : v.1.1 < k := v.1.2
    rw [hnf, Finset.card_singleton]
    omega

/-- For `2 ≤ k` and each depth `d : Fin k`, the degree cluster `C_{k - d}` in
`irregularCayleyGraph k` coincides with the `d`-th depth orbit `{v | v.1 = d}`. -/
theorem degreeCluster_irregularCayleyGraph {k : ℕ} (hk : 2 ≤ k) (d : Fin k) :
    degreeCluster (irregularCayleyGraph k) (k - d.1) =
      Finset.univ.filter (fun v : CayleyVertex k ↦ v.1 = d) := by
  ext v
  simp only [mem_degreeCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  have hv_lt : v.1.1 < k := v.1.2
  have hd_lt : d.1 < k := d.2
  rcases Nat.eq_zero_or_pos v.1.1 with hv0 | hvpos
  · have hv_root : v = ⟨⟨0, by omega⟩, .root⟩ := by
      rcases v with ⟨⟨_ | _, _⟩, node⟩
      · cases node; rfl
      · simp at hv0
    rw [hv_root, irregularCayleyGraph_degree_root hk]
    constructor
    · intro hdeg
      ext
      simp only
      omega
    · intro hvd
      rw [← hvd]
      simp
  · rw [irregularCayleyGraph_degree_of_pos_depth v hvpos]
    constructor
    · intro hdeg
      ext
      omega
    · rintro rfl
      rfl

end CayleyGraph

end Papers.arxiv_2301_08000
