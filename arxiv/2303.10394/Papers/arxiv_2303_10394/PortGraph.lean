module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Port-Numbered Graphs and Finite Port-Table Realizations (`arXiv:2303.10394`)

Foundational graph-theoretic definitions for Andrzej Pelc, *"Explorable families of graphs"*
(`arXiv:2303.10394`, Sections 1–2):

* Port-traversal primitives (`stepVertex`, `entryPort`) and port-preserving graph isomorphisms
  (`PortIso`) on arbitrary `SimpleGraph V` equipped with
  `Cslib.Distributed.LocalGraph.PortNumbering`.
* Concrete finite connected port-numbered graphs (`FinPortGraph`) represented by port-ordered
  neighbor lists, equipped with canonical `SimpleGraph` and `PortNumbering` realizations,
  size-then-lexicographic `LinearOrder`, and `Primcodable` encoding.
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-! ### General port-numbered graph traversal and port-preserving isomorphism -/

section GeneralPortGraph

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Neighbor reached from vertex `u` by leaving through local port `p`. -/
def stepVertex (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) : V :=
  ((N.port u).symm p).1

/-- Leaving `u` via port `p` moves to an adjacent vertex. -/
theorem stepAdj (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    G.Adj u (stepVertex N u p) :=
  ((N.port u).symm p).2

/-- Entry port at `stepVertex N u p` when arriving from `u` via port `p`. -/
def entryPort (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    Fin (G.degree (stepVertex N u p)) :=
  N.port (stepVertex N u p) ⟨u, (stepAdj N u p).symm⟩

/-- Stepping back along the entry port returns to the original vertex. -/
@[simp]
theorem stepVertex_entryPort (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    stepVertex N (stepVertex N u p) (entryPort N u p) = u := by
  let w := stepVertex N u p
  have h : stepVertex N w (N.port w ⟨u, (stepAdj N u p).symm⟩) = u := by
    change ((N.port w).symm (N.port w ⟨u, (stepAdj N u p).symm⟩)).1 = u
    rw [Equiv.symm_apply_apply]
  exact h

/-- Stepping back along the entry port re-enters the original vertex at port `p`. -/
@[simp]
theorem entryPort_entryPort_val (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    (entryPort N (stepVertex N u p) (entryPort N u p)).val = p.val := by
  have hret : stepVertex N (stepVertex N u p) (entryPort N u p) = u :=
    stepVertex_entryPort N u p
  have hcast : ∀ (v : V) (hv : v = u) (hadj : G.Adj v (stepVertex N u p)),
      (N.port v ⟨stepVertex N u p, hadj⟩).val = p.val := by
    intro v hv hadj
    subst hv
    have hsub : (⟨stepVertex N v p, hadj⟩ : G.neighborSet v) = (N.port v).symm p := rfl
    rw [hsub, Equiv.apply_symm_apply]
  exact hcast (stepVertex N (stepVertex N u p) (entryPort N u p)) hret
    (stepAdj N (stepVertex N u p) (entryPort N u p)).symm

/-- Distinct outgoing ports at `u` lead to distinct neighbors. -/
theorem stepVertex_injective (N : PortNumbering G) (u : V) :
    Function.Injective (stepVertex N u) := by
  intro p₁ p₂ h
  exact (N.port u).symm.injective (Subtype.ext h)

/-- Every neighbor `w` of `u` is reached via a unique outgoing port at `u`. -/
theorem exists_port_of_adj (N : PortNumbering G) {u w : V} (h : G.Adj u w) :
    ∃ p : Fin (G.degree u), stepVertex N u p = w := by
  refine ⟨N.port u ⟨w, h⟩, ?_⟩
  change ((N.port u).symm (N.port u ⟨w, h⟩)).1 = w
  rw [Equiv.symm_apply_apply]

/-- Stepping through `N.port u ⟨w, h⟩` reaches `w`. -/
@[simp]
theorem stepVertex_port (N : PortNumbering G) {u w : V} (h : G.Adj u w) :
    stepVertex N u (N.port u ⟨w, h⟩) = w := by
  change ((N.port u).symm (N.port u ⟨w, h⟩)).1 = w
  rw [Equiv.symm_apply_apply]

/-- A `Cslib.Distributed.LocalGraph.PortCovering` commutes with `stepVertex`. -/
theorem portCovering_map_stepVertex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ) (u : V₁) (p : Fin (G₁.degree u)) :
    stepVertex N₂ (φ u) ⟨p.val, hφ.degree_eq u ▸ p.isLt⟩ = φ (stepVertex N₁ u p) := by
  let w₁ := (N₁.port u).symm p
  have hport : N₂.port (φ u) ⟨φ w₁.1, hφ.adj w₁.2⟩ = ⟨p.val, hφ.degree_eq u ▸ p.isLt⟩ := by
    apply Fin.ext
    rw [hφ.port_val_eq u w₁]
    simp only [w₁, Equiv.apply_symm_apply]
  rw [← hport, stepVertex_port]
  rfl

/-- A `Cslib.Distributed.LocalGraph.PortCovering` preserves entry ports. -/
theorem portCovering_map_entryPort_val {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ) (u : V₁) (p : Fin (G₁.degree u)) :
    (entryPort N₂ (φ u) ⟨p.val, hφ.degree_eq u ▸ p.isLt⟩).val = (entryPort N₁ u p).val := by
  have hstep := portCovering_map_stepVertex hφ u p
  have h1 := hφ.port_val_eq (stepVertex N₁ u p) ⟨u, (stepAdj N₁ u p).symm⟩
  dsimp only [entryPort]
  have hcast : ∀ (v : V₂) (hv : v = φ (stepVertex N₁ u p)) (hadj : G₂.Adj v (φ u)),
      (N₂.port v ⟨φ u, hadj⟩).val =
        (N₁.port (stepVertex N₁ u p) ⟨u, (stepAdj N₁ u p).symm⟩).val := by
    rintro _ rfl _
    exact h1
  exact hcast _ hstep _

/-- A port-preserving isomorphism between two port-numbered simple graphs. -/
structure PortIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite]
    (N₁ : PortNumbering G₁) (N₂ : PortNumbering G₂) where
  /-- Underlying bijection on vertex sets. -/
  toEquiv : V₁ ≃ V₂
  /-- Adjacency preservation in both directions. -/
  adj_iff : ∀ u v, G₁.Adj u v ↔ G₂.Adj (toEquiv u) (toEquiv v)
  /-- Degree preservation. -/
  degree_eq : ∀ u, G₁.degree u = G₂.degree (toEquiv u)
  /-- Port-number preservation on every incident edge. -/
  port_val_eq : ∀ (u : V₁) (w : G₁.neighborSet u),
    (N₂.port (toEquiv u) ⟨toEquiv w.1, (adj_iff u w.1).1 w.2⟩).val = (N₁.port u w).val

namespace PortIso

/-- Identity port-preserving isomorphism. -/
def refl (N : PortNumbering G) : PortIso N N where
  toEquiv := Equiv.refl V
  adj_iff _ _ := Iff.rfl
  degree_eq _ := rfl
  port_val_eq _ _ := rfl

/-- Inverse of a port-preserving isomorphism. -/
def symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} (e : PortIso N₁ N₂) : PortIso N₂ N₁ where
  toEquiv := e.toEquiv.symm
  adj_iff u v := by
    have h := e.adj_iff (e.toEquiv.symm u) (e.toEquiv.symm v)
    simpa only [Equiv.apply_symm_apply] using h.symm
  degree_eq u := by
    have h := e.degree_eq (e.toEquiv.symm u)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  port_val_eq u w := by
    rcases w with ⟨v, hv⟩
    have hu : e.toEquiv (e.toEquiv.symm u) = u := Equiv.apply_symm_apply _ _
    have hv' : e.toEquiv (e.toEquiv.symm v) = v := Equiv.apply_symm_apply _ _
    have hadj : G₁.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := by
      have h := e.adj_iff (e.toEquiv.symm u) (e.toEquiv.symm v)
      rw [hu, hv'] at h
      exact h.2 hv
    have h := e.port_val_eq (e.toEquiv.symm u) ⟨e.toEquiv.symm v, hadj⟩
    have hcast : ∀ (u₂ v₂ : V₂) (hu₂ : u₂ = u) (hv₂ : v₂ = v) (h₂ : G₂.Adj u₂ v₂),
        (N₂.port u₂ ⟨v₂, h₂⟩).val = (N₂.port u ⟨v, hv⟩).val := by
      rintro _ _ rfl rfl _
      rfl
    have hEq := hcast _ _ hu hv' ((e.adj_iff (e.toEquiv.symm u) (e.toEquiv.symm v)).1 hadj)
    exact h.symm.trans hEq

/-- Composition of port-preserving isomorphisms. -/
def trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    [G₁.LocallyFinite] [G₂.LocallyFinite] [G₃.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} {N₃ : PortNumbering G₃}
    (e₁ : PortIso N₁ N₂) (e₂ : PortIso N₂ N₃) : PortIso N₁ N₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  adj_iff u v := (e₁.adj_iff u v).trans (e₂.adj_iff _ _)
  degree_eq u := (e₁.degree_eq u).trans (e₂.degree_eq _)
  port_val_eq u w := by
    have h2 := e₂.port_val_eq (e₁.toEquiv u) ⟨e₁.toEquiv w.1, (e₁.adj_iff u w.1).1 w.2⟩
    have h1 := e₁.port_val_eq u w
    exact h2.trans h1

/-- Every `PortIso` induces a `Cslib.Distributed.LocalGraph.PortCovering`. -/
theorem toPortCovering {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} (e : PortIso N₁ N₂) :
    PortCovering N₁ N₂ e.toEquiv where
  surjective := e.toEquiv.surjective
  adj h := (e.adj_iff _ _).1 h
  degree_eq := e.degree_eq
  port_val_eq := e.port_val_eq

/-- A `PortIso` commutes with `stepVertex`. -/
theorem map_stepVertex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} (e : PortIso N₁ N₂)
    (u : V₁) (p : Fin (G₁.degree u)) :
    e.toEquiv (stepVertex N₁ u p) =
      stepVertex N₂ (e.toEquiv u) ⟨p.val, (e.degree_eq u) ▸ p.isLt⟩ := by
  let w := (N₁.port u).symm p
  have hw2 : (N₂.port (e.toEquiv u) ⟨e.toEquiv w.1, (e.adj_iff u w.1).1 w.2⟩) =
      ⟨p.val, (e.degree_eq u) ▸ p.isLt⟩ := by
    apply Fin.ext
    rw [e.port_val_eq u w]
    simp only [w, Equiv.apply_symm_apply]
  have hsymm := congrArg (N₂.port (e.toEquiv u)).symm hw2
  rw [Equiv.symm_apply_apply] at hsymm
  exact congrArg Subtype.val hsymm

/-- A `PortIso` preserves entry port numbers. -/
theorem map_entryPort_val {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} (e : PortIso N₁ N₂)
    (u : V₁) (p : Fin (G₁.degree u)) :
    (entryPort N₂ (e.toEquiv u) ⟨p.val, (e.degree_eq u) ▸ p.isLt⟩).val =
      (entryPort N₁ u p).val := by
  have hstep := e.map_stepVertex u p
  have h1 := e.port_val_eq (stepVertex N₁ u p) ⟨u, (stepAdj N₁ u p).symm⟩
  dsimp only [entryPort]
  have hcast : ∀ (v : V₂) (hv : v = e.toEquiv (stepVertex N₁ u p)) (hadj : G₂.Adj v (e.toEquiv u)),
      (N₂.port v ⟨e.toEquiv u, hadj⟩).val =
        (N₁.port (stepVertex N₁ u p) ⟨u, (stepAdj N₁ u p).symm⟩).val := by
    rintro _ rfl _
    exact h1
  exact hcast _ hstep.symm _

end PortIso

end GeneralPortGraph

/-! ### Helper lemmas for `List` indexing and primitive recursion -/

/-- In a duplicate-free list, `idxOf` recovers the index of any element. -/
theorem nodup_idxOf_getElem {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.2 (List.getElem_mem hi)
  have hget : l[l.idxOf l[i]]'hlt = l[i]'hi := List.getElem_idxOf hlt
  exact (List.Nodup.getElem_inj_iff hnd).1 hget

/-- Membership in `List ℕ` is a primitive recursive predicate. -/
theorem primrecPred_list_mem_nat : PrimrecPred fun p : ℕ × List ℕ => p.1 ∈ p.2 := by
  have h : Primrec fun p : ℕ × List ℕ => p.2.any fun x => decide (x = p.1) :=
    Primrec.list_any Primrec.snd
      (Primrec.to₂ (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide)
  refine Primrec.primrecPred (h.of_eq fun p => ?_)
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hp => ⟨p.1, hp, rfl⟩⟩

/-- `List.Nodup` on `List ℕ` is a primitive recursive predicate. -/
theorem primrecPred_list_nodup_nat : PrimrecPred fun l : List ℕ => l.Nodup := by
  have h : Primrec fun l : List ℕ =>
      (List.range l.length).all fun i =>
        (List.range l.length).all fun j =>
          decide (i = j) || !(decide (l.getD i 0 = l.getD j 0)) := by
    have hget : Primrec₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0 := Primrec.list_getD 0
    have inner : Primrec₂ fun (p : List ℕ × ℕ) (j : ℕ) =>
        decide (p.2 = j) || !(decide (p.1.getD p.2 0 = p.1.getD j 0)) :=
      Primrec₂.mk (Primrec.or.comp
        (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide
        (Primrec.not.comp
          (Primrec.eq.comp
            (hget.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
            (hget.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).decide))
    have outer : Primrec₂ fun (l : List ℕ) (i : ℕ) =>
        (List.range l.length).all fun j =>
          decide (i = j) || !(decide (l.getD i 0 = l.getD j 0)) :=
      Primrec₂.mk (Primrec.list_all
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) inner)
    exact Primrec.list_all (Primrec.list_range.comp Primrec.list_length) outer
  refine Primrec.primrecPred (h.of_eq fun l => ?_)
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.nodup_iff_injective_getElem]
  constructor
  · intro hall ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    rcases hall i hi j hj with rfl | hne
    · rfl
    · exfalso
      apply hne
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using heq
  · intro hinj i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr fun heq => hij ?_
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
      exact congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

/-! ### Concrete finite connected port-numbered graphs (`FinPortGraph`) -/

/-- Simple graph on `Fin L.length` induced by a raw adjacency table `L : List (List ℕ)`. -/
@[expose] def adjListGraph (L : List (List ℕ)) : SimpleGraph (Fin L.length) where
  Adj u v := v.val ∈ L[u.val] ∧ u.val ∈ L[v.val] ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

/-- Computable decidability of adjacency for `adjListGraph L`. -/
instance instDecidableRelAdjListGraph (L : List (List ℕ)) :
    DecidableRel (adjListGraph L).Adj :=
  fun u v => inferInstanceAs (Decidable (v.val ∈ L[u.val] ∧ u.val ∈ L[v.val] ∧ u ≠ v))

/-- Validity predicate for a port-ordered adjacency list `L : List (List ℕ)` defining a finite
simple connected port-numbered graph on `Fin L.length`. -/
structure IsValidAdjList (L : List (List ℕ)) : Prop where
  /-- Nonempty vertex set. -/
  nonempty : 0 < L.length
  /-- Every listed neighbor is a valid vertex index. -/
  mem_lt : ∀ u (hu : u < L.length), ∀ v ∈ L[u], v < L.length
  /-- Distinct neighbors in each port list. -/
  nodup : ∀ u (hu : u < L.length), L[u].Nodup
  /-- No self-loops. -/
  loopless : ∀ u (hu : u < L.length), u ∉ L[u]
  /-- Undirected symmetry of adjacency lists. -/
  symm : ∀ u (hu : u < L.length) v (hv : v < L.length), v ∈ L[u] → u ∈ L[v]
  /-- Connectedness of the induced simple graph. -/
  connected : (adjListGraph L).Connected

/-- Bounded BFS reachability list from vertex `0` in `L` for `t` steps. -/
def reachList (L : List (List ℕ)) : ℕ → List ℕ
  | 0 => [0]
  | t + 1 =>
    let cur := reachList L t
    cur ++ cur.flatMap fun u => L.getD u []

private theorem mem_reachList_mono (L : List (List ℕ)) {t₁ t₂ x : ℕ} (hle : t₁ ≤ t₂)
    (hx : x ∈ reachList L t₁) : x ∈ reachList L t₂ := by
  induction hle with
  | refl => exact hx
  | @step m _ ih => exact List.mem_append_left _ ih

private theorem mem_reachList_step (L : List (List ℕ)) {t u v : ℕ} (hu : u < L.length)
    (hmem : u ∈ reachList L t) (hv : v ∈ L[u]) : v ∈ reachList L (t + 1) := by
  refine List.mem_append_right _ ?_
  rw [List.mem_flatMap]
  refine ⟨u, hmem, ?_⟩
  rw [List.getD_eq_getElem _ _ hu]
  exact hv

private theorem reachList_sound (L : List (List ℕ))
    (hpos : 0 < L.length)
    (hmem_lt : ∀ u (hu : u < L.length), ∀ v ∈ L[u], v < L.length)
    (hloopless : ∀ u (hu : u < L.length), u ∉ L[u])
    (hsymm : ∀ u (hu : u < L.length) v (hv : v < L.length), v ∈ L[u] → u ∈ L[v])
    (t : ℕ) :
    ∀ x ∈ reachList L t, ∃ (hx : x < L.length),
      (adjListGraph L).Reachable ⟨0, hpos⟩ ⟨x, hx⟩ := by
  induction t with
  | zero =>
    intro x hx
    simp only [reachList, List.mem_singleton] at hx
    subst hx
    exact ⟨hpos, SimpleGraph.Reachable.refl _⟩
  | succ t ih =>
    intro x hx
    rcases List.mem_append.1 hx with h1 | h2
    · exact ih x h1
    · rw [List.mem_flatMap] at h2
      rcases h2 with ⟨u, hu_mem, hxu⟩
      obtain ⟨hu_lt, hreach⟩ := ih u hu_mem
      rw [List.getD_eq_getElem _ _ hu_lt] at hxu
      have hx_lt : x < L.length := hmem_lt u hu_lt x hxu
      have hne : (⟨u, hu_lt⟩ : Fin L.length) ≠ ⟨x, hx_lt⟩ := by
        intro heq
        have hux : u = x := congrArg Fin.val heq
        subst hux
        exact hloopless u hu_lt hxu
      have hadj : (adjListGraph L).Adj ⟨u, hu_lt⟩ ⟨x, hx_lt⟩ :=
        ⟨hxu, hsymm u hu_lt x hx_lt hxu, hne⟩
      exact ⟨hx_lt, hreach.trans hadj.reachable⟩

private theorem reachList_complete (L : List (List ℕ)) {u v : Fin L.length}
    (p : (adjListGraph L).Walk u v) (t : ℕ) (hu : u.val ∈ reachList L t) :
    v.val ∈ reachList L (t + p.length) := by
  induction p generalizing t with
  | nil => exact hu
  | @cons a b c hab p ih =>
    have hb : b.val ∈ reachList L (t + 1) := mem_reachList_step L a.isLt hu hab.1
    have hc := ih (t + 1) hb
    simpa only [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using hc

/-- Computable Boolean checker deciding `IsValidAdjList L`. -/
def checkValidAdjList (L : List (List ℕ)) : Bool :=
  decide (0 < L.length) &&
  (List.range L.length).all (fun u =>
    let row := L.getD u []
    row.all (fun v => decide (v < L.length)) &&
    decide row.Nodup &&
    !(decide (u ∈ row)) &&
    row.all (fun v => decide (u ∈ L.getD v []))) &&
  (List.range L.length).all (fun v => decide (v ∈ reachList L L.length))

/-- Correctness of `checkValidAdjList`. -/
theorem checkValidAdjList_eq_true_iff (L : List (List ℕ)) :
    checkValidAdjList L = true ↔ IsValidAdjList L := by
  simp only [checkValidAdjList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hpos, hrows⟩, hreach⟩
    have hmem_lt : ∀ u (hu : u < L.length), ∀ v ∈ L[u], v < L.length := by
      intro u hu v hv
      have h := (hrows u hu).1.1.1 v
      rw [List.getD_eq_getElem _ _ hu] at h
      exact h hv
    have hnodup : ∀ u (hu : u < L.length), L[u].Nodup := by
      intro u hu
      have h := (hrows u hu).1.1.2
      rwa [List.getD_eq_getElem _ _ hu] at h
    have hloopless : ∀ u (hu : u < L.length), u ∉ L[u] := by
      intro u hu
      have h := (hrows u hu).1.2
      rwa [List.getD_eq_getElem _ _ hu] at h
    have hsymm : ∀ u (hu : u < L.length) v (hv : v < L.length), v ∈ L[u] → u ∈ L[v] := by
      intro u hu v hv hvu
      have h := (hrows u hu).2 v
      rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at h
      exact h hvu
    have hconn : (adjListGraph L).Connected := by
      have : Nonempty (Fin L.length) := ⟨⟨0, hpos⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hu := reachList_sound L hpos hmem_lt hloopless hsymm L.length u.val (hreach u.val u.isLt)
      have hv := reachList_sound L hpos hmem_lt hloopless hsymm L.length v.val (hreach v.val v.isLt)
      exact hu.2.symm.trans hv.2
    exact ⟨hpos, hmem_lt, hnodup, hloopless, hsymm, hconn⟩
  · intro h
    refine ⟨⟨h.nonempty, fun u hu => ?_⟩, fun v hv => ?_⟩
    · rw [List.getD_eq_getElem _ _ hu]
      refine ⟨⟨⟨fun v hv => h.mem_lt u hu v hv, h.nodup u hu⟩, h.loopless u hu⟩, fun v hv => ?_⟩
      have hv_lt := h.mem_lt u hu v hv
      rw [List.getD_eq_getElem _ _ hv_lt]
      exact h.symm u hu v hv_lt hv
    · obtain ⟨p⟩ := h.connected.preconnected ⟨0, h.nonempty⟩ ⟨v, hv⟩
      let q := p.toPath
      have hlen : q.1.length ≤ L.length := by
        have hnd := q.2.support_nodup.length_le_card
        simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hnd
        omega
      have hmem : v ∈ reachList L q.1.length := by
        simpa only [Nat.zero_add] using reachList_complete L q.1 0 (by simp [reachList])
      exact mem_reachList_mono L hlen hmem

/-- Computable decidability of `IsValidAdjList`. -/
instance instDecidablePredIsValidAdjList : DecidablePred IsValidAdjList :=
  fun L => decidable_of_iff (checkValidAdjList L = true) (checkValidAdjList_eq_true_iff L)

private theorem primrec₂_reachList : Primrec₂ reachList := by
  have hstep : Primrec₂ fun (L : List (List ℕ)) (p : ℕ × List ℕ) =>
      p.2 ++ p.2.flatMap fun u => L.getD u [] :=
    Primrec₂.mk (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
        (Primrec₂.mk ((Primrec.list_getD ([] : List ℕ)).comp
          (Primrec.fst.comp Primrec.fst) Primrec.snd))))
  exact (Primrec.nat_rec (Primrec.const [0]) hstep).of_eq fun L t => by
    induction t with
    | zero => rfl
    | succ t ih => simp only [reachList, ← ih]

/-- `IsValidAdjList` is a primitive recursive predicate on `List (List ℕ)`. -/
theorem primrecPred_isValidAdjList : PrimrecPred IsValidAdjList := by
  have hget : Primrec₂ fun (L : List (List ℕ)) (u : ℕ) => L.getD u [] := Primrec.list_getD []
  have hpos : Primrec fun L : List (List ℕ) => decide (0 < L.length) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.list_length).decide
  have hrows : Primrec fun L : List (List ℕ) =>
      (List.range L.length).all fun u =>
        let row := L.getD u []
        row.all (fun v => decide (v < L.length)) &&
        decide row.Nodup &&
        !(decide (u ∈ row)) &&
        row.all (fun v => decide (u ∈ L.getD v [])) := by
    have hrow : Primrec fun p : List (List ℕ) × ℕ => p.1.getD p.2 [] :=
      hget.comp Primrec.fst Primrec.snd
    have h1 : Primrec fun p : List (List ℕ) × ℕ =>
        (p.1.getD p.2 []).all fun v => decide (v < p.1.length) :=
      Primrec.list_all hrow
        (Primrec₂.mk (Primrec.nat_lt.comp Primrec.snd
          (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).decide)
    have h2 : Primrec fun p : List (List ℕ) × ℕ => decide (p.1.getD p.2 []).Nodup :=
      (primrecPred_list_nodup_nat.comp hrow).decide
    have h3 : Primrec fun p : List (List ℕ) × ℕ => !(decide (p.2 ∈ p.1.getD p.2 [])) :=
      Primrec.not.comp (primrecPred_list_mem_nat.comp (Primrec.snd.pair hrow)).decide
    have h4 : Primrec fun p : List (List ℕ) × ℕ =>
        (p.1.getD p.2 []).all fun v => decide (p.2 ∈ p.1.getD v []) :=
      Primrec.list_all hrow
        (Primrec₂.mk (primrecPred_list_mem_nat.comp
          ((Primrec.snd.comp Primrec.fst).pair
            (hget.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).decide)
    exact Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
      (Primrec₂.mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4))
  have hreach : Primrec fun L : List (List ℕ) =>
      (List.range L.length).all fun v => decide (v ∈ reachList L L.length) :=
    Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
      (Primrec₂.mk (primrecPred_list_mem_nat.comp
        (Primrec.snd.pair (primrec₂_reachList.comp Primrec.fst
          (Primrec.list_length.comp Primrec.fst)))).decide)
  have hchk : Primrec checkValidAdjList :=
    Primrec.and.comp (Primrec.and.comp hpos hrows) hreach
  refine Primrec.primrecPred (hchk.of_eq fun L => ?_)
  exact Bool.eq_iff_iff.2 (by
    rw [decide_eq_true_eq]
    exact checkValidAdjList_eq_true_iff L)

/-- A finite simple connected port-numbered graph on `Fin adjList.length`, specified by its
port-ordered neighbor lists. -/
@[ext]
structure FinPortGraph where
  /-- Port-ordered neighbor lists `adjList[u]` for each vertex `u : Fin adjList.length`. -/
  adjList : List (List ℕ)
  /-- Proof that `adjList` defines a valid finite simple connected port-numbered graph. -/
  valid : IsValidAdjList adjList

namespace FinPortGraph

/-- Number of vertices of `H`. -/
@[expose] def size (H : FinPortGraph) : ℕ := H.adjList.length

/-- The size of `H` equals the length of `H.adjList`. -/
theorem size_eq_adjList_length (H : FinPortGraph) : H.size = H.adjList.length := rfl

/-- Every `FinPortGraph` has strictly positive size. -/
theorem size_pos (H : FinPortGraph) : 0 < H.size := H.valid.nonempty

/-- Underlying `SimpleGraph (Fin H.size)` of `H`. -/
@[expose] def toSimpleGraph (H : FinPortGraph) : SimpleGraph (Fin H.size) :=
  adjListGraph H.adjList

/-- Characterization of adjacency in `H.toSimpleGraph` via `H.adjList`. -/
theorem adj_iff {H : FinPortGraph} {u v : Fin H.size} :
    H.toSimpleGraph.Adj u v ↔
      v.val ∈ H.adjList[u.val] ∧ u.val ∈ H.adjList[v.val] ∧ u ≠ v :=
  Iff.rfl

/-- Computable adjacency decidability for `H.toSimpleGraph`. -/
instance instDecidableRelToSimpleGraph (H : FinPortGraph) :
    DecidableRel H.toSimpleGraph.Adj :=
  instDecidableRelAdjListGraph H.adjList

/-- Adjacency in `H.toSimpleGraph` is membership in `H.adjList[u.val]`. -/
theorem toSimpleGraph_adj_iff (H : FinPortGraph) (u v : Fin H.size) :
    H.toSimpleGraph.Adj u v ↔ v.val ∈ H.adjList[u.val] := by
  refine ⟨fun h => h.1, fun hv => ⟨hv, H.valid.symm u.val u.isLt v.val v.isLt hv, fun heq => ?_⟩⟩
  subst heq
  exact H.valid.loopless u.val u.isLt hv

/-- `H.toSimpleGraph` is connected. -/
theorem toSimpleGraph_connected (H : FinPortGraph) : H.toSimpleGraph.Connected :=
  H.valid.connected

/-- Local port bijection at vertex `u` between `H.toSimpleGraph.neighborSet u` and
`Fin H.adjList[u.val].length`. -/
private def neighborEquivRow (H : FinPortGraph) (u : Fin H.size) :
    H.toSimpleGraph.neighborSet u ≃ Fin H.adjList[u.val].length where
  toFun w := ⟨H.adjList[u.val].idxOf w.1.val,
    List.idxOf_lt_length_iff.2 ((H.toSimpleGraph_adj_iff u w.1).1 w.2)⟩
  invFun p :=
    let v : Fin H.size := ⟨H.adjList[u.val][p.val],
      H.valid.mem_lt u.val u.isLt _ (List.getElem_mem p.isLt)⟩
    ⟨v, (H.toSimpleGraph_adj_iff u v).2 (List.getElem_mem p.isLt)⟩
  left_inv w := by
    apply Subtype.ext
    apply Fin.ext
    exact List.getElem_idxOf _
  right_inv p := by
    apply Fin.ext
    exact nodup_idxOf_getElem (H.valid.nodup u.val u.isLt) p.val p.isLt

/-- Degree of vertex `u` in `H.toSimpleGraph` equals the length of its port list. -/
theorem degree_eq_row_length (H : FinPortGraph) (u : Fin H.size) :
    H.toSimpleGraph.degree u = H.adjList[u.val].length := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr (H.neighborEquivRow u),
    Fintype.card_fin]

/-- Canonical `Cslib.Distributed.LocalGraph.PortNumbering` on `H.toSimpleGraph`. -/
def toPortNumbering (H : FinPortGraph) : PortNumbering H.toSimpleGraph where
  port u := (H.neighborEquivRow u).trans (finCongr (H.degree_eq_row_length u).symm)

/-- Leaving `u` via port `p` in `H.toPortNumbering` reaches `H.adjList[u.val][p.val]`. -/
theorem stepVertex_val (H : FinPortGraph) (u : Fin H.size)
    (p : Fin (H.toSimpleGraph.degree u)) :
    (stepVertex H.toPortNumbering u p).val =
      H.adjList[u.val][p.val]'(by rw [← H.degree_eq_row_length u]; exact p.isLt) := by
  rfl

/-- Port index of neighbor `v` at `u` is its position in `H.adjList[u.val]`. -/
theorem port_val_eq_idxOf (H : FinPortGraph) (u : Fin H.size)
    (w : H.toSimpleGraph.neighborSet u) :
    (H.toPortNumbering.port u w).val = H.adjList[u.val].idxOf w.1.val := by
  rfl

/-- Equivalence between `FinPortGraph` and `{ L : List (List ℕ) // IsValidAdjList L }`. -/
def equivSubtype : FinPortGraph ≃ { L : List (List ℕ) // IsValidAdjList L } where
  toFun H := ⟨H.adjList, H.valid⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable decidable equality on `FinPortGraph`. -/
instance instDecidableEq : DecidableEq FinPortGraph :=
  fun H₁ H₂ => decidable_of_iff (H₁.adjList = H₂.adjList)
    ⟨fun h => FinPortGraph.ext h, fun h => congrArg FinPortGraph.adjList h⟩

/-- `Primcodable` instance on `{ L : List (List ℕ) // IsValidAdjList L }`. -/
instance instPrimcodableValidAdjList :
    Primcodable { L : List (List ℕ) // IsValidAdjList L } :=
  Primcodable.subtype primrecPred_isValidAdjList

/-- `Primcodable` instance on `FinPortGraph` via `equivSubtype`. -/
instance instPrimcodable : Primcodable FinPortGraph :=
  Primcodable.ofEquiv _ equivSubtype

/-- `adjList` extraction is primitive recursive. -/
theorem primrec_adjList : Primrec FinPortGraph.adjList :=
  (Primrec.subtype_val (hp := primrecPred_isValidAdjList)).comp
    (Primrec.of_equiv (e := equivSubtype))

/-- A function into `FinPortGraph` is primitive recursive iff its `adjList` is. -/
theorem primrec_iff_adjList {α : Type*} [Primcodable α] {f : α → FinPortGraph} :
    Primrec f ↔ Primrec fun a => (f a).adjList :=
  ⟨fun hf => primrec_adjList.comp hf, fun hf =>
    (Primrec.of_equiv_iff equivSubtype).1
      ((Primrec.subtype_val_iff (hp := primrecPred_isValidAdjList)).1 hf)⟩

/-- Canonical sort key: vertex count first, then lexicographic order on `adjList`. -/
@[expose] def orderKey (H : FinPortGraph) : ℕ ×ₗ List (List ℕ) :=
  toLex (H.size, H.adjList)

/-- `orderKey` is injective. -/
theorem orderKey_injective : Function.Injective orderKey := by
  intro H₁ H₂ h
  have h2 : H₁.adjList = H₂.adjList := by
    have hp := congrArg ofLex h
    exact (Prod.mk.inj hp).2
  exact FinPortGraph.ext h2

/-- Size-then-lexicographic linear order on `FinPortGraph`. -/
instance instLinearOrder : LinearOrder FinPortGraph :=
  LinearOrder.lift' orderKey orderKey_injective

/-- Characterization of `≤` on `FinPortGraph` via `orderKey`. -/
theorem le_iff_orderKey {H₁ H₂ : FinPortGraph} : H₁ ≤ H₂ ↔ orderKey H₁ ≤ orderKey H₂ :=
  Iff.rfl

/-- Characterization of `<` on `FinPortGraph` via `orderKey`. -/
theorem lt_iff_orderKey {H₁ H₂ : FinPortGraph} : H₁ < H₂ ↔ orderKey H₁ < orderKey H₂ :=
  Iff.rfl

/-- `H₁ ≤ H₂` implies `H₁.size ≤ H₂.size`. -/
theorem size_le_of_le {H₁ H₂ : FinPortGraph} (h : H₁ ≤ H₂) : H₁.size ≤ H₂.size := by
  rw [le_iff_orderKey] at h
  rcases h.eq_or_lt with heq | hlt
  · exact le_of_eq (congrArg (fun x => (ofLex x).1) heq)
  · rcases Prod.Lex.lt_iff.1 hlt with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1

/-- Strictly smaller size implies strictly smaller in the canonical order. -/
theorem lt_of_size_lt {H₁ H₂ : FinPortGraph} (h : H₁.size < H₂.size) : H₁ < H₂ :=
  lt_iff_orderKey.2 (Prod.Lex.lt_iff.2 (Or.inl h))

/-- Equal size and lexicographically `≤` adjacency lists imply `H₁ ≤ H₂`. -/
theorem le_of_size_eq_adjList_le {H₁ H₂ : FinPortGraph}
    (hs : H₁.size = H₂.size) (ha : H₁.adjList ≤ H₂.adjList) : H₁ ≤ H₂ := by
  rw [le_iff_orderKey]
  rcases ha.eq_or_lt with heq | hlt
  · exact le_of_eq (by simp [orderKey, hs, heq])
  · exact le_of_lt (Prod.Lex.lt_iff.2 (Or.inr ⟨hs, hlt⟩))

/-- Port-preserving isomorphism relation on `FinPortGraph`. -/
def IsPortIso (H₁ H₂ : FinPortGraph) : Prop :=
  Nonempty (PortIso H₁.toPortNumbering H₂.toPortNumbering)

/-- Characterization of `IsPortIso` as existence of a `PortIso`. -/
theorem isPortIso_iff {H₁ H₂ : FinPortGraph} :
    IsPortIso H₁ H₂ ↔ Nonempty (PortIso H₁.toPortNumbering H₂.toPortNumbering) :=
  Iff.rfl

/-- Reflexivity of `IsPortIso`. -/
theorem isPortIso_refl (H : FinPortGraph) : IsPortIso H H :=
  ⟨PortIso.refl H.toPortNumbering⟩

/-- Symmetry of `IsPortIso`. -/
theorem isPortIso_symm {H₁ H₂ : FinPortGraph} (h : IsPortIso H₁ H₂) : IsPortIso H₂ H₁ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `IsPortIso`. -/
theorem isPortIso_trans {H₁ H₂ H₃ : FinPortGraph} (h₁ : IsPortIso H₁ H₂)
    (h₂ : IsPortIso H₂ H₃) : IsPortIso H₁ H₃ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Every finite connected port-numbered graph is port-isomorphic to a `FinPortGraph`. -/
theorem exists_finPortGraph_portIso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (N : PortNumbering G) :
    ∃ H : FinPortGraph, Nonempty (PortIso N H.toPortNumbering) := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  have hn : 0 < n := Fintype.card_pos_iff.2 hConn.nonempty
  let L : List (List ℕ) := List.ofFn fun u : Fin n =>
    List.ofFn fun p : Fin (G.degree (e.symm u)) => (e (stepVertex N (e.symm u) p)).val
  have hLlen : L.length = n := List.length_ofFn
  have hrow : ∀ u (hu : u < L.length), L[u] =
      List.ofFn fun p : Fin (G.degree (e.symm ⟨u, hLlen ▸ hu⟩)) =>
        (e (stepVertex N (e.symm ⟨u, hLlen ▸ hu⟩) p)).val := by
    intro u hu
    simp only [L, List.getElem_ofFn]
  have hrow_v : ∀ (x : V), L[(e x).val]'(by omega) =
      List.ofFn fun p : Fin (G.degree x) => (e (stepVertex N x p)).val := by
    intro x
    rw [hrow (e x).val (by omega)]
    rw [show (⟨(e x).val, _⟩ : Fin n) = e x from Fin.eta (e x) _]
    have hsymm : e.symm (e x) = x := e.symm_apply_apply x
    revert hsymm
    generalize e.symm (e x) = y
    rintro rfl
    rfl
  have hmem_iff : ∀ (u : Fin n) (v : ℕ),
      v ∈ L[u.val]'(by omega) ↔ ∃ hv : v < n, G.Adj (e.symm u) (e.symm ⟨v, hv⟩) := by
    intro u v
    rw [hrow u.val (by omega), List.mem_ofFn]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(e (stepVertex N (e.symm u) p)).isLt, ?_⟩
      simpa only [Fin.eta, Equiv.symm_apply_apply] using stepAdj N (e.symm u) p
    · rintro ⟨hv, hadj⟩
      obtain ⟨p, hp⟩ := exists_port_of_adj N hadj
      refine ⟨p, ?_⟩
      rw [hp, Equiv.apply_symm_apply]
  have hvalid : IsValidAdjList L := by
    have hmem_lt : ∀ u (hu : u < L.length), ∀ v ∈ L[u], v < L.length := by
      intro u hu v hv
      obtain ⟨hv', _⟩ := (hmem_iff ⟨u, hLlen ▸ hu⟩ v).1 hv
      exact hLlen.symm ▸ hv'
    have hnodup : ∀ u (hu : u < L.length), L[u].Nodup := by
      intro u hu
      rw [hrow u hu, List.nodup_ofFn]
      intro p₁ p₂ h
      exact stepVertex_injective N _ (e.injective (Fin.ext h))
    have hloopless : ∀ u (hu : u < L.length), u ∉ L[u] := by
      intro u hu hmem
      obtain ⟨_, hadj⟩ := (hmem_iff ⟨u, hLlen ▸ hu⟩ u).1 hmem
      exact G.loopless.irrefl _ hadj
    have hsymm : ∀ u (hu : u < L.length) v (hv : v < L.length), v ∈ L[u] → u ∈ L[v] := by
      intro u hu v hv hvu
      obtain ⟨_, hadj⟩ := (hmem_iff ⟨u, hLlen ▸ hu⟩ v).1 hvu
      exact (hmem_iff ⟨v, hLlen ▸ hv⟩ u).2 ⟨hLlen ▸ hu, hadj.symm⟩
    let e' : V ≃ Fin L.length := e.trans (finCongr hLlen.symm)
    have hadj_e : ∀ x y : V, G.Adj x y ↔ (adjListGraph L).Adj (e' x) (e' y) := by
      intro x y
      constructor
      · intro hxy
        have h1 : (e' y).val ∈ L[(e' x).val] :=
          (hmem_iff (e x) (e y).val).2 ⟨(e y).isLt, by
            simpa only [Fin.eta, Equiv.symm_apply_apply] using hxy⟩
        have h2 : (e' x).val ∈ L[(e' y).val] :=
          (hmem_iff (e y) (e x).val).2 ⟨(e x).isLt, by
            simpa only [Fin.eta, Equiv.symm_apply_apply] using hxy.symm⟩
        have hne : e' x ≠ e' y := fun h => G.ne_of_adj hxy (e'.injective h)
        exact ⟨h1, h2, hne⟩
      · intro h
        have h1 : (e y).val ∈ L[(e x).val]'(by omega) := h.1
        obtain ⟨_, hadj⟩ := (hmem_iff (e x) (e y).val).1 h1
        simpa only [Fin.eta, Equiv.symm_apply_apply] using hadj
    have hconnL : (adjListGraph L).Connected := by
      have : Nonempty (Fin L.length) := ⟨⟨0, hLlen.symm ▸ hn⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain ⟨p⟩ := hConn.preconnected (e'.symm u) (e'.symm v)
      have hmap : ∀ {a b : V}, G.Walk a b → (adjListGraph L).Reachable (e' a) (e' b) := by
        intro a b w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hab _ ih => exact ((hadj_e _ _).1 hab).reachable.trans ih
      simpa only [Equiv.apply_symm_apply] using hmap p
    exact ⟨hLlen.symm ▸ hn, hmem_lt, hnodup, hloopless, hsymm, hconnL⟩
  let H : FinPortGraph := ⟨L, hvalid⟩
  let e' : V ≃ Fin H.size := e.trans (finCongr hLlen.symm)
  refine ⟨H, ⟨{
    toEquiv := e'
    adj_iff := fun x y => by
      rw [H.toSimpleGraph_adj_iff]
      change G.Adj x y ↔ (e y).val ∈ L[(e x).val]'(by omega)
      rw [hmem_iff (e x) (e y).val]
      exact ⟨fun h => ⟨(e y).isLt, by simpa only [Fin.eta, Equiv.symm_apply_apply] using h⟩,
        fun ⟨_, h⟩ => by simpa only [Fin.eta, Equiv.symm_apply_apply] using h⟩
    degree_eq := fun x => by
      rw [H.degree_eq_row_length]
      change G.degree x = (L[(e x).val]'(by omega)).length
      rw [hrow_v x, List.length_ofFn]
    port_val_eq := fun x w => by
      rw [H.port_val_eq_idxOf]
      change (L[(e x).val]'(by omega)).idxOf (e w.1).val = (N.port x w).val
      rw [hrow_v x]
      let row := List.ofFn fun p : Fin (G.degree x) => (e (stepVertex N x p)).val
      have hnd : row.Nodup := by
        rw [List.nodup_ofFn]
        intro p₁ p₂ h
        exact stepVertex_injective N x (e.injective (Fin.ext h))
      have hlt : (N.port x w).val < row.length := by simp [row]
      have hget : row[(N.port x w).val]'hlt = (e w.1).val := by
        simp only [row, List.getElem_ofFn, Fin.eta, stepVertex, Equiv.symm_apply_apply]
      rw [← hget]
      exact nodup_idxOf_getElem hnd (N.port x w).val hlt
  }⟩⟩

end FinPortGraph

end Papers.arxiv_2303_10394

end
