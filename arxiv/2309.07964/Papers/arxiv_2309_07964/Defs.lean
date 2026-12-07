module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v2),
   https://arxiv.org/abs/2309.07964v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card

/-!
# Shortest Walks and Fault-Replacement Path Predicates (`arXiv:2309.07964v2`, Section 1)

Core graph-theoretic predicates for shortest walks and `f`-fault replacement paths in simple
graphs, bridged to `SimpleGraph.Walk.IsGeodesic` and `SimpleGraph.deleteEdges`.

## Main declarations

- `Papers.arxiv_2309_07964.IsShortestWalk`: shortest-walk predicate in a simple graph, bridged
  to `SimpleGraph.Walk.IsGeodesic`.
- `Papers.arxiv_2309_07964.IsReplacementPathFor`: shortest walk avoiding a fixed edge set `F`.
- `Papers.arxiv_2309_07964.walkToDeleteEdges` and
  `Papers.arxiv_2309_07964.walkOfDeleteEdges`: walk lifting and projection between `G` and
  `G.deleteEdges F`.
- `Papers.arxiv_2309_07964.IsFaultReplacementPath` and
  `Papers.arxiv_2309_07964.IsIntFaultReplacementPath`: `f`-fault replacement path predicates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v2`, Section 1):
- Section 1 Definition (Replacement Paths): `IsFaultReplacementPath`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section ShortestAndReplacement

variable {V : Type*} (G : SimpleGraph V)

/-- A walk `p : G.Walk s t` is a shortest walk in `G` if its length equals `G.dist s t`. -/
def IsShortestWalk {s t : V} (p : G.Walk s t) : Prop := p.length = G.dist s t

lemma isShortestWalk_def {s t : V} (p : G.Walk s t) :
    IsShortestWalk G p = (p.length = G.dist s t) := rfl

@[grind =]
lemma isShortestWalk_iff {s t : V} (p : G.Walk s t) :
    IsShortestWalk G p ↔ p.length = G.dist s t := Iff.rfl

variable {G}

/-- Equivalence between `IsShortestWalk G p` and `SimpleGraph.Walk.IsGeodesic p`. -/
theorem isShortestWalk_iff_isGeodesic {s t : V} (p : G.Walk s t) :
    IsShortestWalk G p ↔ p.IsGeodesic :=
  Walk.isGeodesic_iff.symm

/-- Every trivial walk `Walk.nil` is a shortest walk. -/
@[simp]
theorem isShortestWalk_nil (s : V) : IsShortestWalk G (Walk.nil : G.Walk s s) := by
  simp [IsShortestWalk]

/-- Every single-edge walk is a shortest walk. -/
@[simp]
theorem isShortestWalk_cons_nil {s t : V} (hadj : G.Adj s t) :
    IsShortestWalk G (Walk.cons hadj Walk.nil) := by
  simp [IsShortestWalk, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]

/-- Any contiguous subwalk of a shortest walk is a shortest walk. -/
theorem IsShortestWalk.of_isSubwalk {s t u v : V} {p : G.Walk s t} {q : G.Walk u v}
    (hp : IsShortestWalk G p) (hq : q.IsSubwalk p) : IsShortestWalk G q :=
  ((isShortestWalk_iff_isGeodesic q).mpr
    (((isShortestWalk_iff_isGeodesic p).mp hp).subwalk hq))

/-- Every shortest walk is a simple path. -/
theorem IsShortestWalk.isPath {s t : V} {p : G.Walk s t} (hp : IsShortestWalk G p) :
    p.IsPath :=
  ((isShortestWalk_iff_isGeodesic p).mp hp).isPath

@[simp]
lemma isShortestWalk_copy {s t s' t' : V} (hs : s = s') (ht : t = t') (p : G.Walk s t) :
    IsShortestWalk G (p.copy hs ht) ↔ IsShortestWalk G p := by
  subst hs ht
  rfl

/-- A walk `p : G.Walk s t` in `G` is a replacement shortest path avoiding `F : Set (Sym2 V)`
if `p` uses no edge of `F` and its lifted walk in `G.deleteEdges F` is a shortest walk. -/
def IsReplacementPathFor (G : SimpleGraph V) (F : Set (Sym2 V)) {s t : V} (p : G.Walk s t) :
    Prop := (∀ e ∈ p.edges, e ∉ F) ∧
    ∃ q : (G.deleteEdges F).Walk s t, q.length = p.length ∧
      IsShortestWalk (G.deleteEdges F) q

lemma isReplacementPathFor_def (G : SimpleGraph V) (F : Set (Sym2 V)) {s t : V}
    (p : G.Walk s t) :
    IsReplacementPathFor G F p =
      ((∀ e ∈ p.edges, e ∉ F) ∧
        ∃ q : (G.deleteEdges F).Walk s t, q.length = p.length ∧
          IsShortestWalk (G.deleteEdges F) q) := rfl

@[grind =]
lemma isReplacementPathFor_iff (G : SimpleGraph V) (F : Set (Sym2 V)) {s t : V}
    (p : G.Walk s t) :
    IsReplacementPathFor G F p ↔
      (∀ e ∈ p.edges, e ∉ F) ∧
        ∃ q : (G.deleteEdges F).Walk s t, q.length = p.length ∧
          IsShortestWalk (G.deleteEdges F) q := Iff.rfl

/-- Lift a walk in `G` avoiding `F` to `G.deleteEdges F`. -/
def walkToDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (p : G.Walk s t) (hp : ∀ e ∈ p.edges, e ∉ F) : (G.deleteEdges F).Walk s t :=
  p.transfer (G.deleteEdges F) fun e he ↦
    (G.edgeSet_deleteEdges F).symm ▸ ⟨p.edges_subset_edgeSet he, hp e he⟩

@[simp]
lemma length_walkToDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (p : G.Walk s t) (hp : ∀ e ∈ p.edges, e ∉ F) :
    (walkToDeleteEdges F p hp).length = p.length := Walk.length_transfer _ _

@[simp]
lemma edges_walkToDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) :
    ∀ {s t : V} (p : G.Walk s t) (hp : ∀ e ∈ p.edges, e ∉ F),
      (walkToDeleteEdges F p hp).edges = p.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hp =>
    congrArg (List.cons _)
      (edges_walkToDeleteEdges F p' (fun e he ↦ hp e (List.mem_cons_of_mem _ he)))

@[simp]
lemma getVert_walkToDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) :
    ∀ {s t : V} (p : G.Walk s t) (hp : ∀ e ∈ p.edges, e ∉ F) (k : ℕ),
      (walkToDeleteEdges F p hp).getVert k = p.getVert k
  | _, _, .nil, _, _ => by simp [walkToDeleteEdges]
  | _, _, .cons _ _, _, 0 => rfl
  | _, _, .cons _ p', hp, k + 1 =>
    getVert_walkToDeleteEdges F p' (fun e he ↦ hp e (List.mem_cons_of_mem _ he)) k

/-- Project a walk in `G.deleteEdges F` back to `G`. -/
def walkOfDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (q : (G.deleteEdges F).Walk s t) : G.Walk s t := q.map (Hom.ofLE (G.deleteEdges_le F))

lemma walkOfDeleteEdges_def {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (q : (G.deleteEdges F).Walk s t) :
    walkOfDeleteEdges F q = q.map (Hom.ofLE (G.deleteEdges_le F)) := rfl

@[simp]
lemma length_walkOfDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (q : (G.deleteEdges F).Walk s t) :
    (walkOfDeleteEdges F q).length = q.length := Walk.length_map _ _

@[simp]
lemma edges_walkOfDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) :
    ∀ {s t : V} (q : (G.deleteEdges F).Walk s t),
      (walkOfDeleteEdges F q).edges = q.edges
  | _, _, .nil => rfl
  | _, _, .cons _ q' => congrArg (List.cons _) (edges_walkOfDeleteEdges F q')

@[simp]
lemma getVert_walkOfDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (q : (G.deleteEdges F).Walk s t) (k : ℕ) :
    (walkOfDeleteEdges F q).getVert k = q.getVert k :=
  Walk.getVert_map _ q k

lemma walkOfDeleteEdges_avoids {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (q : (G.deleteEdges F).Walk s t) :
    ∀ e ∈ (walkOfDeleteEdges F q).edges, e ∉ F := by
  intro e he
  rw [edges_walkOfDeleteEdges] at he
  have he' := q.edges_subset_edgeSet he
  rw [G.edgeSet_deleteEdges] at he'
  exact he'.2

lemma map_walkToDeleteEdges {G : SimpleGraph V} (F : Set (Sym2 V)) {s t : V}
    (p : G.Walk s t) (hp : ∀ e ∈ p.edges, e ∉ F) :
    walkOfDeleteEdges F (walkToDeleteEdges F p hp) = p := by
  induction p with
  | nil => rfl
  | cons hadj p' ih =>
    exact congrArg (Walk.cons hadj) (ih fun e he ↦ hp e (List.mem_cons_of_mem _ he))

/-- Equivalent characterization of `IsReplacementPathFor`: `p` avoids `F` and has length at
most every walk between its endpoints avoiding `F`. -/
theorem isReplacementPathFor_iff_forall_le {G : SimpleGraph V} {F : Set (Sym2 V)} {s t : V}
    (p : G.Walk s t) :
    IsReplacementPathFor G F p ↔
      (∀ e ∈ p.edges, e ∉ F) ∧
        ∀ r : G.Walk s t, (∀ e ∈ r.edges, e ∉ F) → p.length ≤ r.length := by
  constructor
  · rintro ⟨hp, q, hlen, hshort⟩
    refine ⟨hp, fun r hr ↦ ?_⟩
    have hle := SimpleGraph.dist_le (walkToDeleteEdges F r hr)
    rw [length_walkToDeleteEdges] at hle
    have hq : q.length = (G.deleteEdges F).dist s t := hshort
    omega
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, walkToDeleteEdges F p hp, length_walkToDeleteEdges F p hp, ?_⟩
    refine le_antisymm ?_ (SimpleGraph.dist_le _)
    obtain ⟨q, hq⟩ := (walkToDeleteEdges F p hp).reachable.exists_walk_length_eq_dist
    have hle := hmin (walkOfDeleteEdges F q) (walkOfDeleteEdges_avoids F q)
    rw [length_walkOfDeleteEdges, hq] at hle
    simpa [length_walkToDeleteEdges] using hle

/-- Enlarging the fault set preserves `IsReplacementPathFor` whenever `p` avoids the larger
fault set. -/
theorem IsReplacementPathFor.mono_subset {G : SimpleGraph V} {F₁ F₂ : Set (Sym2 V)}
    (hsub : F₁ ⊆ F₂) {s t : V} {p : G.Walk s t}
    (hp : IsReplacementPathFor G F₁ p) (havoid : ∀ e ∈ p.edges, e ∉ F₂) :
    IsReplacementPathFor G F₂ p := by
  rw [isReplacementPathFor_iff_forall_le] at hp ⊢
  exact ⟨havoid, fun r hr ↦ hp.2 r (fun e he he1 ↦ hr e he (hsub he1))⟩

/-- Every replacement path avoiding `F` is a simple path. -/
theorem IsReplacementPathFor.isPath {G : SimpleGraph V} {F : Set (Sym2 V)} {s t : V}
    {p : G.Walk s t} (hp : IsReplacementPathFor G F p) : p.IsPath := by
  obtain ⟨hp_avoid, q, hlen, hshort⟩ := hp
  have hshort' : IsShortestWalk (G.deleteEdges F) (walkToDeleteEdges F p hp_avoid) := by
    rw [isShortestWalk_iff, length_walkToDeleteEdges]
    exact hlen.symm.trans ((isShortestWalk_iff _ q).mp hshort)
  have hpath' : (walkToDeleteEdges F p hp_avoid).IsPath := hshort'.isPath
  rw [← map_walkToDeleteEdges F p hp_avoid, walkOfDeleteEdges_def]
  exact hpath'.map (fun _ _ h ↦ h)

/-- Every trivial walk `Walk.nil` is a replacement path avoiding any edge set `F`. -/
@[simp]
theorem isReplacementPathFor_nil (G : SimpleGraph V) (F : Set (Sym2 V)) (s : V) :
    IsReplacementPathFor G F (Walk.nil : G.Walk s s) :=
  (isReplacementPathFor_iff_forall_le _).mpr ⟨fun _ h ↦ by simp at h, fun _ _ ↦ Nat.zero_le _⟩

/-- Every single-edge walk avoiding `F` is a replacement path avoiding `F`. -/
theorem isReplacementPathFor_cons_nil {G : SimpleGraph V} {F : Set (Sym2 V)} {s t : V}
    (hadj : G.Adj s t) (hnot : s(s, t) ∉ F) :
    IsReplacementPathFor G F (Walk.cons hadj Walk.nil) := by
  rw [isReplacementPathFor_iff_forall_le]
  refine ⟨by simpa using hnot, fun r _ ↦ ?_⟩
  cases r with
  | nil => exact absurd rfl hadj.ne
  | cons _ _ => simp

/-- Any contiguous subwalk of a replacement path avoiding `F` also avoids `F` and is a
shortest walk in `G \ F`. -/
theorem IsReplacementPathFor.of_isSubwalk {G : SimpleGraph V} {F : Set (Sym2 V)}
    {s t u v : V} {p : G.Walk s t} {q : G.Walk u v}
    (hp : IsReplacementPathFor G F p) (hq : q.IsSubwalk p) :
    IsReplacementPathFor G F q := by
  rw [isReplacementPathFor_iff_forall_le] at hp ⊢
  refine ⟨fun e he ↦ hp.1 e (hq.edges_subset he), fun r hr ↦ ?_⟩
  obtain ⟨ru, rv, rfl⟩ := hq
  have havoid : ∀ e ∈ ((ru.append r).append rv).edges, e ∉ F := by
    intro e he
    simp only [Walk.edges_append, List.mem_append] at he
    rcases he with (he | he) | he
    · exact hp.1 e (by simp [he])
    · exact hr e he
    · exact hp.1 e (by simp [he])
  have hle := hp.2 ((ru.append r).append rv) havoid
  simp only [Walk.length_append] at hle
  omega

@[simp]
lemma isReplacementPathFor_copy {G : SimpleGraph V} (F : Set (Sym2 V)) {s t s' t' : V}
    (hs : s = s') (ht : t = t') (w : G.Walk s t) :
    IsReplacementPathFor G F (w.copy hs ht) ↔ IsReplacementPathFor G F w := by
  subst hs ht
  rfl

/-- A walk `p : G.Walk s t` is an `f`-fault replacement path in `G` if there exists an edge set
`F` of cardinality at most `f` in `G` such that `p` is a shortest walk in `G \ F`. -/
def IsFaultReplacementPath (G : SimpleGraph V) (f : ℕ) {s t : V} (p : G.Walk s t) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ f ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
    IsReplacementPathFor G (F : Set (Sym2 V)) p

lemma isFaultReplacementPath_def (G : SimpleGraph V) (f : ℕ) {s t : V} (p : G.Walk s t) :
    IsFaultReplacementPath G f p =
      (∃ F : Finset (Sym2 V), F.card ≤ f ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
        IsReplacementPathFor G (F : Set (Sym2 V)) p) := rfl

@[grind =]
lemma isFaultReplacementPath_iff (G : SimpleGraph V) (f : ℕ) {s t : V} (p : G.Walk s t) :
    IsFaultReplacementPath G f p ↔
      ∃ F : Finset (Sym2 V), F.card ≤ f ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
        IsReplacementPathFor G (F : Set (Sym2 V)) p := Iff.rfl

/-- Every `f`-fault replacement path is a simple path. -/
theorem IsFaultReplacementPath.isPath {G : SimpleGraph V} {f : ℕ} {s t : V} {p : G.Walk s t}
    (hp : IsFaultReplacementPath G f p) : p.IsPath :=
  let ⟨_, _, _, hrep⟩ := hp
  hrep.isPath

/-- Increasing the fault budget preserves the `f`-fault replacement path property. -/
theorem IsFaultReplacementPath.mono {G : SimpleGraph V} {f₁ f₂ : ℕ} (hf : f₁ ≤ f₂)
    {s t : V} {p : G.Walk s t} (hp : IsFaultReplacementPath G f₁ p) :
    IsFaultReplacementPath G f₂ p :=
  let ⟨F, hcard, hsub, hrep⟩ := hp
  ⟨F, hcard.trans hf, hsub, hrep⟩

/-- Every trivial walk `Walk.nil` is an `f`-fault replacement path for any `f : ℕ`. -/
@[simp]
theorem isFaultReplacementPath_nil (G : SimpleGraph V) (f : ℕ) (s : V) :
    IsFaultReplacementPath G f (Walk.nil : G.Walk s s) :=
  ⟨∅, Nat.zero_le f, fun _ h ↦ by simp at h, isReplacementPathFor_nil G _ s⟩

/-- Every single-edge walk is an `f`-fault replacement path for any `f : ℕ`. -/
@[simp]
theorem isFaultReplacementPath_cons_nil (G : SimpleGraph V) (f : ℕ) {s t : V}
    (hadj : G.Adj s t) :
    IsFaultReplacementPath G f (Walk.cons hadj Walk.nil) :=
  ⟨∅, Nat.zero_le f, fun _ h ↦ by simp at h,
    isReplacementPathFor_cons_nil hadj (fun h ↦ by simp at h)⟩

/-- Every `0`-fault replacement path is a shortest walk in `G`. -/
theorem isFaultReplacementPath_zero_iff {G : SimpleGraph V} {s t : V} (p : G.Walk s t) :
    IsFaultReplacementPath G 0 p ↔ IsShortestWalk G p := by
  constructor
  · rintro ⟨F, hcard, _, hrep⟩
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hF
    rw [isReplacementPathFor_iff_forall_le] at hrep
    exact le_antisymm (by
      obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
      simpa [hq] using hrep.2 q (fun _ _ ↦ by simp)) (SimpleGraph.dist_le p)
  · intro hshort
    refine ⟨∅, le_rfl, fun _ h ↦ by simp at h, ?_⟩
    rw [isReplacementPathFor_iff_forall_le, hshort]
    exact ⟨fun _ _ ↦ by simp, fun r _ ↦ SimpleGraph.dist_le r⟩

/-- Any contiguous subwalk of an `f`-fault replacement path is also an `f`-fault replacement
path. -/
theorem IsFaultReplacementPath.of_isSubwalk {G : SimpleGraph V} {f : ℕ}
    {s t u v : V} {p : G.Walk s t} {q : G.Walk u v}
    (hp : IsFaultReplacementPath G f p) (hq : q.IsSubwalk p) :
    IsFaultReplacementPath G f q :=
  let ⟨F, hcard, hsub, hrep⟩ := hp
  ⟨F, hcard, hsub, hrep.of_isSubwalk hq⟩

@[simp]
lemma isFaultReplacementPath_copy {G : SimpleGraph V} (f : ℕ) {s t s' t' : V}
    (hs : s = s') (ht : t = t') (w : G.Walk s t) :
    IsFaultReplacementPath G f (w.copy hs ht) ↔ IsFaultReplacementPath G f w := by
  subst hs ht
  rfl

/-- Signed integer-parameterized `r`-fault replacement path predicate: there exists an edge
subset `F` of `G` with `(F.card : ℤ) ≤ r` such that `p` is a shortest walk in `G \ F`. -/
def IsIntFaultReplacementPath (G : SimpleGraph V) (r : ℤ) {s t : V} (p : G.Walk s t) : Prop :=
  ∃ F : Finset (Sym2 V), (F.card : ℤ) ≤ r ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
    IsReplacementPathFor G (F : Set (Sym2 V)) p

lemma isIntFaultReplacementPath_def (G : SimpleGraph V) (r : ℤ) {s t : V} (p : G.Walk s t) :
    IsIntFaultReplacementPath G r p =
      (∃ F : Finset (Sym2 V), (F.card : ℤ) ≤ r ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
        IsReplacementPathFor G (F : Set (Sym2 V)) p) := rfl

@[grind =]
lemma isIntFaultReplacementPath_iff (G : SimpleGraph V) (r : ℤ) {s t : V} (p : G.Walk s t) :
    IsIntFaultReplacementPath G r p ↔
      ∃ F : Finset (Sym2 V), (F.card : ℤ) ≤ r ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
        IsReplacementPathFor G (F : Set (Sym2 V)) p := Iff.rfl

@[simp]
lemma isIntFaultReplacementPath_natCast (G : SimpleGraph V) (r : ℕ) {s t : V} (p : G.Walk s t) :
    IsIntFaultReplacementPath G (r : ℤ) p ↔ IsFaultReplacementPath G r p := by
  rw [isIntFaultReplacementPath_iff, isFaultReplacementPath_iff]
  simp

lemma IsIntFaultReplacementPath.nonneg {G : SimpleGraph V} {r : ℤ} {s t : V} {p : G.Walk s t}
    (hp : IsIntFaultReplacementPath G r p) : 0 ≤ r := by
  obtain ⟨F, hcard, _⟩ := hp
  exact le_trans (Int.natCast_nonneg F.card) hcard

theorem IsIntFaultReplacementPath.mono {G : SimpleGraph V} {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂)
    {s t : V} {p : G.Walk s t} (hp : IsIntFaultReplacementPath G r₁ p) :
    IsIntFaultReplacementPath G r₂ p :=
  let ⟨F, hcard, hsub, hrep⟩ := hp
  ⟨F, hcard.trans hr, hsub, hrep⟩

end ShortestAndReplacement

end

end Papers.arxiv_2309_07964
