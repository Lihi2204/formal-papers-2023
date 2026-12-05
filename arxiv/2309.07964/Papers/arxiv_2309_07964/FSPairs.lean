module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.WalkPartitions

import Mathlib.Combinatorics.Hall.Finite

/-!
# Fault-Subpath Pairs and Hall Reduction (`arXiv:2309.07964v1`, Section 4.2)

Shortcuts, computable first-fault extraction along a walk, left and right base faults, left and
right Fault-Subpath (FS) pairs, Hall reduction preserving replacement-path validity, and
existence of saturating FS-pair matchings for minimal valid fault sets.

## Main declarations

- `Papers.arxiv_2309_07964.IsShortcut`: strict length-decreasing alternate walk predicate.
- `Papers.arxiv_2309_07964.firstFaultWalk` and `Papers.arxiv_2309_07964.firstFaultEdge`:
  computable extraction of the first faulty edge in `F` along a walk and its fault-free prefix.
- `Papers.arxiv_2309_07964.IsLeftBaseFault` and
  `Papers.arxiv_2309_07964.IsRightBaseFault`: left and right base-fault relations between
  faults `e_b ∈ F` and generating faults `e`.
- `Papers.arxiv_2309_07964.IsLeftFSPair` and `Papers.arxiv_2309_07964.IsRightFSPair`:
  left and right FS-pair predicates (`isLeftFSPair_of_isLeftBaseFault`,
  `isRightFSPair_of_isRightBaseFault`).
- `Papers.arxiv_2309_07964.hall_reduce_valid_left` and
  `Papers.arxiv_2309_07964.hall_reduce_valid_right`: replacing `A` by its base-fault
  neighborhood `B` preserves replacement-path validity.
- `Papers.arxiv_2309_07964.hall_matching_left` and
  `Papers.arxiv_2309_07964.hall_matching_right`: minimal valid fault sets satisfy Hall's
  condition and admit injective maps into left and right base faults.
- `Papers.arxiv_2309_07964.exists_minimal_faultSet_and_injections`: extraction of a minimal
  valid fault subset of `F` together with saturating left and right base-fault injections.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v1`, Section 4.2):
- Section 4.2 Definition (Shortcut): `IsShortcut`.
- Section 4.2 Definition (Right/Left FS-pair): `IsLeftFSPair`, `IsRightFSPair`.
- Section 4.2 `\label{lem:hallreduce2}`: `hall_reduce_valid_left`, `hall_reduce_valid_right`.
- Section 4.2 `\label{lem:hall}`: `hall_matching_left`, `hall_matching_right`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section ShortcutsAndFirstFault

variable {V : Type*} (G : SimpleGraph V)

/-- A walk `w : G.Walk u v` is a shortcut of `p' : G.Walk u v` if `w.length < p'.length`. -/
def IsShortcut {u v : V} (p' w : G.Walk u v) : Prop := w.length < p'.length

lemma isShortcut_def {u v : V} (p' w : G.Walk u v) :
    IsShortcut G p' w = (w.length < p'.length) := rfl

@[simp, grind =]
lemma isShortcut_iff {u v : V} (p' w : G.Walk u v) :
    IsShortcut G p' w ↔ w.length < p'.length := Iff.rfl

variable {G}

/-- Computable decomposition of a walk `w : G.Walk u v` containing at least one edge in `F`
at its first faulty edge `e_b = s(a, b) ∈ F`: `w = pref.append (Walk.cons hadj suff)` where
`pref` avoids `F`. -/
def firstFaultWalk (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] :
    ∀ {u v : V} (w : G.Walk u v), (∃ e ∈ w.edges, e ∈ F) →
      Σ' (e_b : Sym2 V) (a b : V) (pref : G.Walk u a) (hadj : G.Adj a b) (suff : G.Walk b v),
        s(a, b) = e_b ∧ e_b ∈ F ∧ (∀ e' ∈ pref.edges, e' ∉ F) ∧
        w = pref.append (Walk.cons hadj suff)
  | _, _, .nil, hne => False.elim (by obtain ⟨_, h, _⟩ := hne; simp at h)
  | u, _, .cons (v := z) hadj w', hne =>
    if hmem : s(u, z) ∈ F then
      ⟨s(u, z), u, z, .nil, hadj, w', rfl, hmem, fun _ h ↦ by simp at h, rfl⟩
    else
      have hne' : ∃ e ∈ w'.edges, e ∈ F := by
        obtain ⟨e, he, heF⟩ := hne
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact absurd heF hmem
        · exact ⟨e, he', heF⟩
      let res := firstFaultWalk F w' hne'
      ⟨res.1, res.2.1, res.2.2.1, .cons hadj res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
        res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.1,
        fun e' he' ↦ by
          rw [Walk.edges_cons, List.mem_cons] at he'
          rcases he' with rfl | he''
          · exact hmem
          · exact res.2.2.2.2.2.2.2.2.1 e' he'',
        by
          rw [Walk.cons_append]
          exact congrArg (Walk.cons hadj) res.2.2.2.2.2.2.2.2.2⟩

/-- The first faulty edge in `F` encountered along a walk `w` containing at least one fault. -/
def firstFaultEdge (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (w : G.Walk u v) (hne : ∃ e ∈ w.edges, e ∈ F) : Sym2 V :=
  (firstFaultWalk F w hne).1

lemma firstFaultEdge_def (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (w : G.Walk u v) (hne : ∃ e ∈ w.edges, e ∈ F) :
    firstFaultEdge F w hne = (firstFaultWalk F w hne).1 := rfl

lemma firstFaultWalk_fst_irrel (F : Finset (Sym2 V)) (d₁ d₂ : DecidablePred (· ∈ F)) :
    ∀ {u v : V} (w : G.Walk u v) (h₁ h₂ : ∃ e ∈ w.edges, e ∈ F),
      (@firstFaultWalk V G F d₁ u v w h₁).1 = (@firstFaultWalk V G F d₂ u v w h₂).1
  | _, _, .nil, h₁, _ => False.elim (by obtain ⟨_, h, _⟩ := h₁; simp at h)
  | u, _, .cons (v := z) hadj w', h₁, h₂ => by
    dsimp only [firstFaultWalk]
    by_cases hmem : s(u, z) ∈ F
    · simp [hmem]
    · simp only [hmem, ↓reduceDIte]
      exact firstFaultWalk_fst_irrel F d₁ d₂ w' _ _

lemma firstFaultEdge_irrel (F : Finset (Sym2 V)) (d₁ d₂ : DecidablePred (· ∈ F))
    {u v : V} (w : G.Walk u v) (h₁ h₂ : ∃ e ∈ w.edges, e ∈ F) :
    @firstFaultEdge V G F d₁ u v w h₁ = @firstFaultEdge V G F d₂ u v w h₂ :=
  firstFaultWalk_fst_irrel F d₁ d₂ w h₁ h₂

lemma firstFaultEdge_mem (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (w : G.Walk u v) (hne : ∃ e ∈ w.edges, e ∈ F) :
    firstFaultEdge F w hne ∈ F :=
  (firstFaultWalk F w hne).2.2.2.2.2.2.2.1

lemma firstFaultEdge_mem_edges (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (w : G.Walk u v) (hne : ∃ e ∈ w.edges, e ∈ F) :
    firstFaultEdge F w hne ∈ w.edges := by
  rw [firstFaultEdge_def]
  rcases hres : firstFaultWalk F w hne with ⟨e_b, a, b, pref, hadj, suff, hab, _, _, heq⟩
  simp [heq, Walk.edges_append, Walk.edges_cons, hab]

lemma length_firstFaultWalk_prefix (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (w : G.Walk u v) (hne : ∃ e ∈ w.edges, e ∈ F) :
    (firstFaultWalk F w hne).2.2.2.1.length + 1 ≤ w.length := by
  have heq := (firstFaultWalk F w hne).2.2.2.2.2.2.2.2.2
  have hlen := congrArg Walk.length heq
  rw [Walk.length_append, Walk.length_cons] at hlen
  omega

end ShortcutsAndFirstFault

section BaseFaultsAndFSPairs

variable {V : Type*} {G : SimpleGraph V}

/-- Edge `e_b ∈ F` is a **left base fault** of `e` for walk `π'` if there is a shortcut `w` of
`π'` containing `e` whose first fault in `F` is `e_b`. -/
def IsLeftBaseFault (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b e : Sym2 V) : Prop :=
  ∃ w : G.Walk u v, IsShortcut G π' w ∧ e ∈ w.edges ∧
    ∃ hne : (∃ e' ∈ w.edges, e' ∈ F),
      (@firstFaultWalk V G F (Classical.decPred _) u v w hne).1 = e_b

lemma isLeftBaseFault_def (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b e : Sym2 V) :
    IsLeftBaseFault G F π' e_b e =
      (∃ w : G.Walk u v, IsShortcut G π' w ∧ e ∈ w.edges ∧
        ∃ hne : (∃ e' ∈ w.edges, e' ∈ F),
          (@firstFaultWalk V G F (Classical.decPred _) u v w hne).1 = e_b) := rfl

/-- Edge `e_b ∈ F` is a **right base fault** of `e` for walk `π'` if there is a shortcut `w` of
`π'.reverse` containing `e` whose first fault in `F` is `e_b`. -/
def IsRightBaseFault (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b e : Sym2 V) : Prop :=
  IsLeftBaseFault G F π'.reverse e_b e

lemma isRightBaseFault_def (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b e : Sym2 V) :
    IsRightBaseFault G F π' e_b e = IsLeftBaseFault G F π'.reverse e_b e := rfl

lemma isLeftBaseFault_iff_dec (G : SimpleGraph V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) :
    IsLeftBaseFault G F π' e_b e ↔
      ∃ w : G.Walk u v, w.length < π'.length ∧ e ∈ w.edges ∧
        ∃ hne : (∃ e' ∈ w.edges, e' ∈ F), (firstFaultWalk F w hne).1 = e_b := by
  simp only [IsLeftBaseFault, isShortcut_iff]
  constructor <;>
  · rintro ⟨w, hlen, he, hne, hfst⟩
    exact ⟨w, hlen, he, hne, by rw [firstFaultWalk_fst_irrel]; exact hfst⟩

lemma isRightBaseFault_iff_dec (G : SimpleGraph V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) :
    IsRightBaseFault G F π' e_b e ↔
      ∃ w : G.Walk v u, w.length < π'.length ∧ e ∈ w.edges ∧
        ∃ hne : (∃ e' ∈ w.edges, e' ∈ F), (firstFaultWalk F w hne).1 = e_b := by
  rw [isRightBaseFault_def, isLeftBaseFault_iff_dec, Walk.length_reverse]

lemma IsLeftBaseFault.mem_faults {F : Finset (Sym2 V)} {u v : V} {π' : G.Walk u v}
    {e_b e : Sym2 V} (h : IsLeftBaseFault G F π' e_b e) : e_b ∈ F := by
  obtain ⟨w, _, _, hne, hfst⟩ := h
  rw [← hfst]
  exact @firstFaultEdge_mem V G F (Classical.decPred _) u v w hne

lemma IsRightBaseFault.mem_faults {F : Finset (Sym2 V)} {u v : V} {π' : G.Walk u v}
    {e_b e : Sym2 V} (h : IsRightBaseFault G F π' e_b e) : e_b ∈ F :=
  IsLeftBaseFault.mem_faults h

/-- `(e_b, π')` is a **left FS-pair** if `e_b ∈ F` and there is a fault-free walk in `G \ F` from
the left endpoint `u` of `π'` to an endpoint `z ∈ e_b` of length at most `π'.length - 2`. -/
def IsLeftFSPair (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b : Sym2 V) : Prop :=
  e_b ∈ F ∧ ∃ z ∈ e_b, ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk u z,
    p.length + 2 ≤ π'.length

lemma isLeftFSPair_def (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b : Sym2 V) :
    IsLeftFSPair G F π' e_b =
      (e_b ∈ F ∧ ∃ z ∈ e_b, ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk u z,
        p.length + 2 ≤ π'.length) := rfl

@[grind =]
lemma isLeftFSPair_iff (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b : Sym2 V) :
    IsLeftFSPair G F π' e_b ↔
      e_b ∈ F ∧ ∃ z ∈ e_b, ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk u z,
        p.length + 2 ≤ π'.length := Iff.rfl

/-- `(e_b, π')` is a **right FS-pair** if `e_b ∈ F` and there is a fault-free walk in `G \ F` from
the right endpoint `v` of `π'` to an endpoint `z ∈ e_b` of length at most `π'.length - 2`. -/
def IsRightFSPair (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b : Sym2 V) : Prop :=
  e_b ∈ F ∧ ∃ z ∈ e_b, ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk v z,
    p.length + 2 ≤ π'.length

lemma isRightFSPair_def (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b : Sym2 V) :
    IsRightFSPair G F π' e_b =
      (e_b ∈ F ∧ ∃ z ∈ e_b, ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk v z,
        p.length + 2 ≤ π'.length) := rfl

@[grind =]
lemma isRightFSPair_iff (G : SimpleGraph V) (F : Finset (Sym2 V)) {u v : V}
    (π' : G.Walk u v) (e_b : Sym2 V) :
    IsRightFSPair G F π' e_b ↔
      e_b ∈ F ∧ ∃ z ∈ e_b, ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk v z,
        p.length + 2 ≤ π'.length := Iff.rfl

lemma isRightFSPair_iff_isLeftFSPair_reverse (G : SimpleGraph V) (F : Finset (Sym2 V))
    {u v : V} (π' : G.Walk u v) (e_b : Sym2 V) :
    IsRightFSPair G F π' e_b ↔ IsLeftFSPair G F π'.reverse e_b := by
  simp [IsRightFSPair, IsLeftFSPair]

/-- Every left base fault of any edge along a shortcut of `π'` yields a left FS-pair for `π'`. -/
theorem isLeftFSPair_of_isLeftBaseFault {F : Finset (Sym2 V)} {u v : V} {π' : G.Walk u v}
    {e_b e : Sym2 V} (h : IsLeftBaseFault G F π' e_b e) :
    IsLeftFSPair G F π' e_b := by
  classical
  obtain ⟨w, hshort, _, hne, hfst⟩ := (isLeftBaseFault_iff_dec G F π' e_b e).mp h
  rcases hres : firstFaultWalk F w hne with
    ⟨e0, a, b, pref, hadj, suff, hab, he0F, havoid, heq⟩
  rw [hres] at hfst
  dsimp only at hfst
  subst hfst
  refine ⟨he0F, a, ?_, walkToDeleteEdges (F : Set (Sym2 V)) pref fun e' he' hmem ↦
    havoid e' he' hmem, ?_⟩
  · rw [← hab]
    exact Sym2.mem_mk_left a b
  · rw [length_walkToDeleteEdges]
    have hlen := congrArg Walk.length heq
    rw [Walk.length_append, Walk.length_cons] at hlen
    omega

/-- Every right base fault of any edge along a shortcut of `π'.reverse` yields a right FS-pair
for `π'`. -/
theorem isRightFSPair_of_isRightBaseFault {F : Finset (Sym2 V)} {u v : V} {π' : G.Walk u v}
    {e_b e : Sym2 V} (h : IsRightBaseFault G F π' e_b e) :
    IsRightFSPair G F π' e_b :=
  (isRightFSPair_iff_isLeftFSPair_reverse G F π' e_b).mpr
    (isLeftFSPair_of_isLeftBaseFault h)

end BaseFaultsAndFSPairs

section HallReductionAndMatching

lemma isReplacementPathFor_reverse {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)}
    {u v : V} (p : G.Walk u v) :
    IsReplacementPathFor G F p.reverse ↔ IsReplacementPathFor G F p := by
  rw [isReplacementPathFor_iff_forall_le, isReplacementPathFor_iff_forall_le]
  constructor
  · rintro ⟨havoid, hmin⟩
    refine ⟨fun e he ↦ havoid e (by simpa using he), fun r hr ↦ ?_⟩
    simpa using hmin r.reverse (fun e he ↦ hr e (by simpa using he))
  · rintro ⟨havoid, hmin⟩
    refine ⟨fun e he ↦ havoid e (by simpa using he), fun r hr ↦ ?_⟩
    simpa using hmin r.reverse (fun e he ↦ hr e (by simpa using he))

/-- **Hall Reduction Lemma (Left)**: If `F_i ⊆ F` is a valid fault set
for `π'` avoiding `F`, replacing `A` by any `B ⊆ F` containing all left base faults of elements
of `A` yields a valid fault set `(F_i \ A) ∪ B` for `π'`. -/
theorem hall_reduce_valid_left {V : Type*} (G : SimpleGraph V) [DecidableEq (Sym2 V)]
    (F F_i A B : Finset (Sym2 V)) (hFiF : F_i ⊆ F) (hBF : B ⊆ F)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsReplacementPathFor G (F_i : Set (Sym2 V)) π')
    (hN : ∀ e ∈ A, ∀ e_b ∈ F, IsLeftBaseFault G F π' e_b e → e_b ∈ B) :
    IsReplacementPathFor G (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V)) π' := by
  classical
  rw [isReplacementPathFor_iff_forall_le] at hrep ⊢
  refine ⟨fun e he hmem ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
      Finset.mem_coe] at hmem
    rcases hmem with ⟨h1, _⟩ | h2
    · exact hrep.1 e he h1
    · exact havoid e he (hBF h2)
  · by_contra hlt
    have hshort : w.length < π'.length := by omega
    have hnot_avoid : ¬ ∀ e ∈ w.edges, e ∉ (F_i : Set (Sym2 V)) := by
      intro hok
      have := hrep.2 w hok
      omega
    push Not at hnot_avoid
    obtain ⟨e, hew, heFi⟩ := hnot_avoid
    have heFi' : e ∈ F_i := heFi
    have heF : e ∈ F := hFiF heFi'
    have he_not_new : e ∉ ((F_i \ A) ∪ B : Finset (Sym2 V)) := by
      simpa using hw e hew
    have heA : e ∈ A := by
      by_contra hnotA
      exact he_not_new (Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨heFi', hnotA⟩))
    have hne : ∃ e' ∈ w.edges, e' ∈ F := ⟨e, hew, heF⟩
    let e_b := firstFaultEdge F w hne
    have hebF : e_b ∈ F := firstFaultEdge_mem F w hne
    have heb_w : e_b ∈ w.edges := firstFaultEdge_mem_edges F w hne
    have hbase : IsLeftBaseFault G F π' e_b e := by
      rw [isLeftBaseFault_iff_dec]
      exact ⟨w, hshort, hew, hne, rfl⟩
    have hebB : e_b ∈ B := hN e heA e_b hebF hbase
    have heb_new : e_b ∈ (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V)) :=
      Finset.mem_coe.mpr (Finset.mem_union_right _ hebB)
    exact hw e_b heb_w heb_new

/-- **Hall Reduction Lemma (Right)**: If `F_i ⊆ F` is a valid fault set
for `π'` avoiding `F`, replacing `A` by any `B ⊆ F` containing all right base faults of elements
of `A` yields a valid fault set `(F_i \ A) ∪ B` for `π'`. -/
theorem hall_reduce_valid_right {V : Type*} (G : SimpleGraph V) [DecidableEq (Sym2 V)]
    (F F_i A B : Finset (Sym2 V)) (hFiF : F_i ⊆ F) (hBF : B ⊆ F)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsReplacementPathFor G (F_i : Set (Sym2 V)) π')
    (hN : ∀ e ∈ A, ∀ e_b ∈ F, IsRightBaseFault G F π' e_b e → e_b ∈ B) :
    IsReplacementPathFor G (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V)) π' := by
  rw [← isReplacementPathFor_reverse] at hrep ⊢
  refine hall_reduce_valid_left G F F_i A B hFiF hBF π'.reverse ?_ hrep ?_
  · intro e he
    exact havoid e (by simpa using he)
  · intro e heA e_b hebF hbase
    exact hN e heA e_b hebF hbase

/-- **Hall Matching Lemma (Left)**: For any minimal valid fault set `F_i ⊆ F`
for `π'`, Hall's condition holds on the left base-fault bipartite graph, giving an injective map
`φ_L : F_i → F` assigning each `e ∈ F_i` a distinct left base fault `φ_L e ∈ F`. -/
theorem hall_matching_left {V : Type*} (G : SimpleGraph V)
    (F F_i : Finset (Sym2 V)) (hFiF : F_i ⊆ F)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsReplacementPathFor G (F_i : Set (Sym2 V)) π')
    (hmin : ∀ F' ⊆ F, IsReplacementPathFor G (F' : Set (Sym2 V)) π' → F_i.card ≤ F'.card) :
    ∃ φ_L : F_i → F, Function.Injective φ_L ∧
      ∀ e : F_i, IsLeftBaseFault G F π' (φ_L e).1 e.1 := by
  classical
  let t : F_i → Finset F := fun e ↦ F.attach.filter (fun e_b ↦ IsLeftBaseFault G F π' e_b.1 e.1)
  obtain ⟨φ_L, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp fun s ↦ by
      let A : Finset (Sym2 V) := s.image Subtype.val
      let B : Finset (Sym2 V) := (s.biUnion t).image Subtype.val
      have hAFi : A ⊆ F_i := by
        intro e he
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
        exact x.2
      have hBF : B ⊆ F := by
        intro e_b he_b
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he_b
        exact y.2
      have hrep' :
          IsReplacementPathFor G (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V)) π' := by
        refine hall_reduce_valid_left G F F_i A B hFiF hBF π' havoid hrep ?_
        intro e heA e_b hebF hbase
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp heA
        refine Finset.mem_image.mpr ⟨⟨e_b, hebF⟩, Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach F ⟨e_b, hebF⟩, hbase⟩
      have hF'F : (F_i \ A) ∪ B ⊆ F := Finset.union_subset (Finset.sdiff_subset.trans hFiF) hBF
      have hcard_min := hmin ((F_i \ A) ∪ B) hF'F hrep'
      have hcard_union : ((F_i \ A) ∪ B).card ≤ (F_i.card - A.card) + B.card := by
        have h1 := Finset.card_union_le (F_i \ A) B
        rw [Finset.card_sdiff_of_subset hAFi] at h1
        exact h1
      have hA_le_Fi : A.card ≤ F_i.card := Finset.card_le_card hAFi
      have hA_card : A.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
      have hB_card : B.card = (s.biUnion t).card :=
        Finset.card_image_of_injective (s.biUnion t) Subtype.coe_injective
      omega
  exact ⟨φ_L, hφ_inj, fun e ↦ (Finset.mem_filter.mp (hφ_mem e)).2⟩

/-- **Hall Matching Lemma (Right)**: For any minimal valid fault set `F_i ⊆ F`
for `π'`, Hall's condition holds on the right base-fault bipartite graph, giving an injective map
`φ_R : F_i → F` assigning each `e ∈ F_i` a distinct right base fault `φ_R e ∈ F`. -/
theorem hall_matching_right {V : Type*} (G : SimpleGraph V)
    (F F_i : Finset (Sym2 V)) (hFiF : F_i ⊆ F)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsReplacementPathFor G (F_i : Set (Sym2 V)) π')
    (hmin : ∀ F' ⊆ F, IsReplacementPathFor G (F' : Set (Sym2 V)) π' → F_i.card ≤ F'.card) :
    ∃ φ_R : F_i → F, Function.Injective φ_R ∧
      ∀ e : F_i, IsRightBaseFault G F π' (φ_R e).1 e.1 := by
  have hrep_rev : IsReplacementPathFor G (F_i : Set (Sym2 V)) π'.reverse :=
    (isReplacementPathFor_reverse π').mpr hrep
  have havoid_rev : ∀ e ∈ π'.reverse.edges, e ∉ F := fun e he ↦ havoid e (by simpa using he)
  have hmin_rev : ∀ F' ⊆ F, IsReplacementPathFor G (F' : Set (Sym2 V)) π'.reverse →
      F_i.card ≤ F'.card := fun F' hF'F h ↦
    hmin F' hF'F ((isReplacementPathFor_reverse π').mp h)
  exact hall_matching_left G F F_i hFiF π'.reverse havoid_rev hrep_rev hmin_rev

/-- For any walk `π'` that is a shortest walk in `G \ F`, there exists a minimum-cardinality
valid fault subset `F_i ⊆ F` together with saturating injective maps `φ_L, φ_R : F_i → F` into
left and right base faults of `π'`. -/
theorem exists_minimal_faultSet_and_injections {V : Type*} (G : SimpleGraph V)
    (F : Finset (Sym2 V)) {u v : V} (π' : G.Walk u v)
    (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π') :
    ∃ F_i : Finset (Sym2 V), F_i ⊆ F ∧
      IsReplacementPathFor G (F_i : Set (Sym2 V)) π' ∧
      (∀ F' ⊆ F, IsReplacementPathFor G (F' : Set (Sym2 V)) π' → F_i.card ≤ F'.card) ∧
      (∃ φ_L : F_i → F, Function.Injective φ_L ∧
        ∀ e : F_i, IsLeftBaseFault G F π' (φ_L e).1 e.1) ∧
      (∃ φ_R : F_i → F, Function.Injective φ_R ∧
        ∀ e : F_i, IsRightBaseFault G F π' (φ_R e).1 e.1) := by
  classical
  let S : Finset (Finset (Sym2 V)) :=
    F.powerset.filter (fun F' ↦ IsReplacementPathFor G (F' : Set (Sym2 V)) π')
  have hF_mem : F ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hrep⟩
  obtain ⟨F_i, hFi_mem, hFi_min⟩ := Finset.exists_min_image S Finset.card ⟨F, hF_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hFi_mem
  have hmin : ∀ F' ⊆ F, IsReplacementPathFor G (F' : Set (Sym2 V)) π' → F_i.card ≤ F'.card :=
    fun F' hF'F hF'rep ↦
      hFi_min F' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF'F, hF'rep⟩)
  have havoid : ∀ e ∈ π'.edges, e ∉ F := fun e he ↦ hrep.1 e he
  exact ⟨F_i, hFi_mem.1, hFi_mem.2, hmin,
    hall_matching_left G F F_i hFi_mem.1 π' havoid hFi_mem.2 hmin,
    hall_matching_right G F F_i hFi_mem.1 π' havoid hFi_mem.2 hmin⟩

end HallReductionAndMatching

end

end Papers.arxiv_2309_07964
