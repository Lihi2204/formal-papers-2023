module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Papers.arxiv_2309_07964.WalkPartitions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic

/-!
# Weighted Replacement Walks & Interleaved Partitions (`arXiv:2309.07964v1`, Section 1.2 & 5)

Weighted shortest-walk and `f`-fault replacement-walk predicates on `SimpleGraph`, `Sym2 V` edge
weights, first-fault walk splitting (`weightedFirstFaultWalk`), alternating interleaved walk
partitions `InterleavedWalkPartition`, greedy chain decomposition `greedyChain_of_pred`, and
walk-weight / `ZMod 2` edge-parity lemmas for weighted restoration.

## Main declarations

- `Papers.arxiv_2309_07964.edgeWeight`: symmetric edge weight induced on `Sym2 V`.
- `Papers.arxiv_2309_07964.IsWeightedShortestWalk`,
  `Papers.arxiv_2309_07964.IsWeightedReplacementPathFor`, and
  `Papers.arxiv_2309_07964.IsWeightedFaultReplacementPath`: weighted shortest-walk and
  fault-replacement predicates.
- `Papers.arxiv_2309_07964.weightedFirstFaultWalk`: extraction of the first faulty edge in `F`
  along a walk and its fault-free prefix.
- `Papers.arxiv_2309_07964.InterleavedWalkPartition`: alternating partition into subwalks and
  single edges, with `ofChain` and `map`.
- `Papers.arxiv_2309_07964.greedyChain_of_pred`: greedy maximal slice chain decomposition.

## Source correspondence

Corresponds to definitions and splitting preliminaries for `main.tex`
(`arXiv:2309.07964v1`, Section 1.2 and Section 5).

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section EdgeWeightsAndShortestWalks

variable {V : Type*}

/-- Symmetric edge weight on unordered pairs `Sym2 V` induced by `w : V → V → ℝ`. -/
def edgeWeight (w : V → V → ℝ) (hw_symm : ∀ x y, w x y = w y x) : Sym2 V → ℝ :=
  Sym2.lift ⟨w, hw_symm⟩

@[simp, grind =] lemma edgeWeight_mk (w : V → V → ℝ) (hw_symm : ∀ x y, w x y = w y x)
    (x y : V) : edgeWeight w hw_symm s(x, y) = w x y := rfl

lemma edgeWeight_nonneg_of_edgeSet {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : 0 ≤ edgeWeight w hw_symm e := by
  induction e using Sym2.ind with | _ x y => exact hw_nonneg (G.mem_edgeSet.mp he)

variable (G : SimpleGraph V) (w : V → V → ℝ)

/-- `p : G.Walk s t` is a weighted shortest walk in `G` under `w` if `p.weight w ≤ q.weight w`
for every walk `q : G.Walk s t`. -/
def IsWeightedShortestWalk {s t : V} (p : G.Walk s t) : Prop :=
  ∀ q : G.Walk s t, p.weight w ≤ q.weight w

lemma isWeightedShortestWalk_def {s t : V} (p : G.Walk s t) :
    IsWeightedShortestWalk G w p = (∀ q : G.Walk s t, p.weight w ≤ q.weight w) := rfl

@[simp, grind =] lemma isWeightedShortestWalk_iff {s t : V} (p : G.Walk s t) :
    IsWeightedShortestWalk G w p ↔ ∀ q : G.Walk s t, p.weight w ≤ q.weight w := Iff.rfl

variable {G w}

theorem isWeightedShortestWalk_iff_weight_eq_weightedDist
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {s t : V} (p : G.Walk s t) :
    IsWeightedShortestWalk G w p ↔ p.weight w = G.weightedDist w s t :=
  ⟨fun hp ↦ le_antisymm (le_csInf ⟨p.weight w, p, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ hp q)
      (G.weightedDist_le_weight hw_nonneg p),
   fun heq q ↦ heq ▸ G.weightedDist_le_weight hw_nonneg q⟩

theorem isWeightedShortestWalk_nil (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (s : V) :
    IsWeightedShortestWalk G w (Walk.nil : G.Walk s s) := fun q ↦ by
  simpa using q.weight_nonneg hw_nonneg

theorem IsWeightedShortestWalk.of_isSubwalk
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {s t u v : V}
    {p : G.Walk s t} {q : G.Walk u v} (hp : IsWeightedShortestWalk G w p)
    (hq : q.IsSubwalk p) : IsWeightedShortestWalk G w q := by
  obtain ⟨ru, rv, rfl⟩ := hq
  intro r
  have hle := hp ((ru.append r).append rv)
  have hru := ru.weight_nonneg hw_nonneg; have hrv := rv.weight_nonneg hw_nonneg
  simp only [Walk.weight_append] at hle; linarith

theorem isWeightedShortestWalk_reverse (hw_symm : ∀ x y, w x y = w y x)
    {s t : V} (p : G.Walk s t) :
    IsWeightedShortestWalk G w p.reverse ↔ IsWeightedShortestWalk G w p :=
  ⟨fun hp q ↦ by simpa [Walk.weight_reverse hw_symm] using hp q.reverse,
   fun hp q ↦ by simpa [Walk.weight_reverse hw_symm] using hp q.reverse⟩

lemma isWeightedShortestWalk_copy {s t s' t' : V} (hs : s = s') (ht : t = t')
    (p : G.Walk s t) :
    IsWeightedShortestWalk G w (p.copy hs ht) ↔ IsWeightedShortestWalk G w p := by
  subst hs ht; rfl

@[simp] lemma weight_copy {s t s' t' : V} (hs : s = s') (ht : t = t') (p : G.Walk s t) :
    (p.copy hs ht).weight w = p.weight w := by subst hs ht; rfl

@[simp] lemma weight_walkToDeleteEdges (F : Set (Sym2 V)) :
    ∀ {s t : V} (p : G.Walk s t) (hp : ∀ e ∈ p.edges, e ∉ F),
      (walkToDeleteEdges F p hp).weight w = p.weight w
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hp =>
    congrArg (w _ _ + ·) (weight_walkToDeleteEdges F p' fun e he ↦ hp e (.tail _ he))

@[simp] lemma weight_walkOfDeleteEdges (F : Set (Sym2 V)) :
    ∀ {s t : V} (q : (G.deleteEdges F).Walk s t),
      (walkOfDeleteEdges F q).weight w = q.weight w
  | _, _, .nil => rfl
  | _, _, .cons _ q' => congrArg (w _ _ + ·) (weight_walkOfDeleteEdges F q')

lemma weight_walkMap_ofLE {H : SimpleGraph V} (h : G ≤ H) :
    ∀ {s t : V} (p : G.Walk s t), (p.map (Hom.ofLE h)).weight w = p.weight w
  | _, _, .nil => rfl
  | _, _, .cons _ q => congrArg (w _ _ + ·) (weight_walkMap_ofLE h q)

end EdgeWeightsAndShortestWalks

section WeightedReplacementPaths

variable {V : Type*}

/-- `p : G.Walk s t` is a weighted replacement shortest walk avoiding `F : Set (Sym2 V)` if `p`
avoids `F` and its lift in `G.deleteEdges F` is a weighted shortest walk. -/
def IsWeightedReplacementPathFor (G : SimpleGraph V) (w : V → V → ℝ) (F : Set (Sym2 V))
    {s t : V} (p : G.Walk s t) : Prop :=
  ∃ hp : (∀ e ∈ p.edges, e ∉ F),
    IsWeightedShortestWalk (G.deleteEdges F) w (walkToDeleteEdges F p hp)

lemma isWeightedReplacementPathFor_def (G : SimpleGraph V) (w : V → V → ℝ)
    (F : Set (Sym2 V)) {s t : V} (p : G.Walk s t) :
    IsWeightedReplacementPathFor G w F p =
      (∃ hp : (∀ e ∈ p.edges, e ∉ F),
        IsWeightedShortestWalk (G.deleteEdges F) w (walkToDeleteEdges F p hp)) := rfl

lemma isWeightedReplacementPathFor_iff (G : SimpleGraph V) (w : V → V → ℝ)
    (F : Set (Sym2 V)) {s t : V} (p : G.Walk s t) :
    IsWeightedReplacementPathFor G w F p ↔
      ∃ hp : (∀ e ∈ p.edges, e ∉ F),
        IsWeightedShortestWalk (G.deleteEdges F) w (walkToDeleteEdges F p hp) := Iff.rfl

theorem isWeightedReplacementPathFor_iff_forall_le {G : SimpleGraph V} {w : V → V → ℝ}
    {F : Set (Sym2 V)} {s t : V} (p : G.Walk s t) :
    IsWeightedReplacementPathFor G w F p ↔
      (∀ e ∈ p.edges, e ∉ F) ∧
        ∀ q : G.Walk s t, (∀ e ∈ q.edges, e ∉ F) → p.weight w ≤ q.weight w :=
  ⟨fun ⟨hp, hs⟩ ↦ ⟨hp, fun q hq ↦ by
      simpa [weight_walkToDeleteEdges] using hs (walkToDeleteEdges F q hq)⟩,
   fun ⟨hp, hm⟩ ↦ ⟨hp, fun q ↦ by
      simpa [weight_walkToDeleteEdges, weight_walkOfDeleteEdges] using
        hm (walkOfDeleteEdges F q) (walkOfDeleteEdges_avoids F q)⟩⟩

theorem IsWeightedReplacementPathFor.mono_subset {G : SimpleGraph V} {w : V → V → ℝ}
    {F₁ F₂ : Set (Sym2 V)} (hsub : F₁ ⊆ F₂) {s t : V} {p : G.Walk s t}
    (hp : IsWeightedReplacementPathFor G w F₁ p) (havoid : ∀ e ∈ p.edges, e ∉ F₂) :
    IsWeightedReplacementPathFor G w F₂ p := by
  rw [isWeightedReplacementPathFor_iff_forall_le] at hp ⊢
  exact ⟨havoid, fun q hq ↦ hp.2 q (fun e he he1 ↦ hq e he (hsub he1))⟩

theorem IsWeightedReplacementPathFor.of_isSubwalk {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {F : Set (Sym2 V)}
    {s t u v : V} {p : G.Walk s t} {q : G.Walk u v}
    (hp : IsWeightedReplacementPathFor G w F p) (hq : q.IsSubwalk p) :
    IsWeightedReplacementPathFor G w F q := by
  rw [isWeightedReplacementPathFor_iff_forall_le] at hp ⊢
  refine ⟨fun e he ↦ hp.1 e (hq.edges_subset he), fun r hr ↦ ?_⟩
  obtain ⟨ru, rv, rfl⟩ := hq
  have hle := hp.2 ((ru.append r).append rv) fun e he ↦ by
    simp only [Walk.edges_append, List.mem_append] at he
    rcases he with (he | he) | he <;>
      [exact hp.1 e (by simp [he]); exact hr e he; exact hp.1 e (by simp [he])]
  have hru := ru.weight_nonneg hw_nonneg; have hrv := rv.weight_nonneg hw_nonneg
  simp only [Walk.weight_append] at hle; linarith

@[simp] lemma isWeightedReplacementPathFor_copy {G : SimpleGraph V} {w : V → V → ℝ}
    (F : Set (Sym2 V)) {s t s' t' : V} (hs : s = s') (ht : t = t') (p : G.Walk s t) :
    IsWeightedReplacementPathFor G w F (p.copy hs ht) ↔
      IsWeightedReplacementPathFor G w F p := by subst hs ht; rfl

@[simp] theorem isWeightedReplacementPathFor_nil (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (F : Set (Sym2 V)) (s : V) :
    IsWeightedReplacementPathFor G w F (Walk.nil : G.Walk s s) :=
  (isWeightedReplacementPathFor_iff_forall_le _).mpr
    ⟨fun _ h ↦ by simp at h, fun q _ ↦ by simpa using q.weight_nonneg hw_nonneg⟩

theorem isWeightedReplacementPathFor_reverse {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {F : Set (Sym2 V)} {s t : V} (p : G.Walk s t) :
    IsWeightedReplacementPathFor G w F p.reverse ↔ IsWeightedReplacementPathFor G w F p := by
  rw [isWeightedReplacementPathFor_iff_forall_le, isWeightedReplacementPathFor_iff_forall_le]
  exact ⟨fun ⟨hp, hm⟩ ↦ ⟨fun e he ↦ hp e (by simpa using he), fun q hq ↦ by
      simpa [Walk.weight_reverse hw_symm] using hm q.reverse fun e he ↦ hq e (by simpa using he)⟩,
    fun ⟨hp, hm⟩ ↦ ⟨fun e he ↦ hp e (by simpa using he), fun q hq ↦ by
      simpa [Walk.weight_reverse hw_symm] using hm q.reverse fun e he ↦ hq e (by simpa using he)⟩⟩

/-- `p : G.Walk s t` is an `f`-fault weighted replacement walk in `G` if there exists `F` with
`F.card ≤ f` such that `p` is a weighted shortest walk in `G \ F`. -/
def IsWeightedFaultReplacementPath (G : SimpleGraph V) (w : V → V → ℝ) (f : ℕ)
    {s t : V} (p : G.Walk s t) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ f ∧ IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) p

lemma isWeightedFaultReplacementPath_def (G : SimpleGraph V) (w : V → V → ℝ) (f : ℕ)
    {s t : V} (p : G.Walk s t) :
    IsWeightedFaultReplacementPath G w f p =
      (∃ F : Finset (Sym2 V), F.card ≤ f ∧
        IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) p) := rfl

@[grind =] lemma isWeightedFaultReplacementPath_iff (G : SimpleGraph V) (w : V → V → ℝ) (f : ℕ)
    {s t : V} (p : G.Walk s t) :
    IsWeightedFaultReplacementPath G w f p ↔
      ∃ F : Finset (Sym2 V), F.card ≤ f ∧
        IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) p := Iff.rfl

theorem isWeightedFaultReplacementPath_iff_subset_edgeSet {G : SimpleGraph V} {w : V → V → ℝ}
    {f : ℕ} {s t : V} (p : G.Walk s t) :
    IsWeightedFaultReplacementPath G w f p ↔
      ∃ F : Finset (Sym2 V), F.card ≤ f ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
        IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) p := by
  classical
  refine ⟨fun ⟨F, hc, hr⟩ ↦ ?_, fun ⟨F, hc, _, hr⟩ ↦ ⟨F, hc, hr⟩⟩
  refine ⟨F.filter (· ∈ G.edgeSet), (Finset.card_filter_le F _).trans hc,
    fun e he ↦ (Finset.mem_filter.mp he).2, ?_⟩
  rw [isWeightedReplacementPathFor_iff_forall_le] at hr ⊢
  exact ⟨fun e he hm ↦ hr.1 e he (Finset.mem_filter.mp hm).1, fun q hq ↦
    hr.2 q fun e he heF ↦ hq e he (Finset.mem_filter.mpr ⟨heF, q.edges_subset_edgeSet he⟩)⟩

theorem IsWeightedFaultReplacementPath.mono {G : SimpleGraph V} {w : V → V → ℝ}
    {f₁ f₂ : ℕ} (hf : f₁ ≤ f₂) {s t : V} {p : G.Walk s t}
    (hp : IsWeightedFaultReplacementPath G w f₁ p) : IsWeightedFaultReplacementPath G w f₂ p :=
  let ⟨F, hc, hr⟩ := hp; ⟨F, hc.trans hf, hr⟩

theorem IsWeightedFaultReplacementPath.of_isSubwalk {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {f : ℕ} {s t u v : V}
    {p : G.Walk s t} {q : G.Walk u v}
    (hp : IsWeightedFaultReplacementPath G w f p) (hq : q.IsSubwalk p) :
    IsWeightedFaultReplacementPath G w f q :=
  let ⟨F, hc, hr⟩ := hp; ⟨F, hc, hr.of_isSubwalk hw_nonneg hq⟩

@[simp] lemma isWeightedFaultReplacementPath_copy {G : SimpleGraph V} {w : V → V → ℝ} (f : ℕ)
    {s t s' t' : V} (hs : s = s') (ht : t = t') (p : G.Walk s t) :
    IsWeightedFaultReplacementPath G w f (p.copy hs ht) ↔
      IsWeightedFaultReplacementPath G w f p := by subst hs ht; rfl

@[simp] theorem isWeightedFaultReplacementPath_nil (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (f : ℕ) (s : V) :
    IsWeightedFaultReplacementPath G w f (Walk.nil : G.Walk s s) :=
  ⟨∅, Nat.zero_le f, isWeightedReplacementPathFor_nil G hw_nonneg _ s⟩

theorem isWeightedFaultReplacementPath_zero_iff {G : SimpleGraph V} {w : V → V → ℝ}
    {s t : V} (p : G.Walk s t) :
    IsWeightedFaultReplacementPath G w 0 p ↔ IsWeightedShortestWalk G w p := by
  refine ⟨fun ⟨F, hc, hr⟩ ↦ ?_, fun hs ↦ ⟨∅, le_rfl,
    (isWeightedReplacementPathFor_iff_forall_le _).mpr ⟨fun _ _ ↦ by simp, fun q _ ↦ hs q⟩⟩⟩
  have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  subst hF; rw [isWeightedReplacementPathFor_iff_forall_le] at hr
  exact fun q ↦ hr.2 q (fun _ _ ↦ by simp)

end WeightedReplacementPaths

section WeightedFirstFaultWalk

variable {V : Type*} {G : SimpleGraph V}

/-- Computable decomposition of a walk `w : G.Walk u v` containing at least one faulty edge in
`F` at its first faulty edge `e_b = s(a, b) ∈ F`. -/
def weightedFirstFaultWalk (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] :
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
        obtain ⟨e, he, heF⟩ := hne; rw [Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun heq ↦ absurd (heq ▸ heF) hmem) (fun he' ↦ ⟨e, he', heF⟩)
      let res := weightedFirstFaultWalk F w' hne'
      ⟨res.1, res.2.1, res.2.2.1, .cons hadj res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
        res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.1,
        fun e' he' ↦ by
          rw [Walk.edges_cons, List.mem_cons] at he'
          exact he'.elim (fun heq ↦ heq ▸ hmem) (res.2.2.2.2.2.2.2.2.1 e'),
        by rw [Walk.cons_append]; exact congrArg (Walk.cons hadj) res.2.2.2.2.2.2.2.2.2⟩

lemma weightedFirstFaultWalk_fst_irrel (F : Finset (Sym2 V)) (d₁ d₂ : DecidablePred (· ∈ F)) :
    ∀ {u v : V} (w : G.Walk u v) (h₁ h₂ : ∃ e ∈ w.edges, e ∈ F),
      (@weightedFirstFaultWalk V G F d₁ u v w h₁).1 =
        (@weightedFirstFaultWalk V G F d₂ u v w h₂).1
  | _, _, .nil, h₁, _ => False.elim (by obtain ⟨_, h, _⟩ := h₁; simp at h)
  | u, _, .cons (v := z) _ w', h₁, h₂ => by
    dsimp only [weightedFirstFaultWalk]
    by_cases hmem : s(u, z) ∈ F
    · simp [hmem]
    · simp only [hmem, ↓reduceDIte]; exact weightedFirstFaultWalk_fst_irrel F d₁ d₂ w' _ _

lemma weightedFirstFaultWalk_weight_le {wt : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ wt x y) (hw_symm : ∀ x y, wt x y = wt y x)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {u v : V} (w : G.Walk u v)
    (hne : ∃ e ∈ w.edges, e ∈ F) :
    let res := weightedFirstFaultWalk F w hne
    res.2.2.2.1.weight wt + edgeWeight wt hw_symm res.1 ≤ w.weight wt := by
  dsimp only
  rcases weightedFirstFaultWalk F w hne with ⟨_, _, _, pref, _, suff, hmk, _, _, heq⟩
  dsimp only
  have hwt := congrArg (Walk.weight wt) heq
  have hsuff : 0 ≤ suff.weight wt := suff.weight_nonneg hw_nonneg
  rw [Walk.weight_append, Walk.weight_cons] at hwt; rw [← hmk, edgeWeight_mk]; linarith

end WeightedFirstFaultWalk

section InterleavedWalkPartitions

variable {V : Type*} {G : SimpleGraph V}

lemma walk_copy_heq {s t s' t' : V} (hs : s = s') (ht : t = t') (w : G.Walk s t) :
    w.copy hs ht ≍ w := by subst hs ht; rfl

lemma walkSlice_congr_left_heq {s t : V} (p : G.Walk s t) {a₁ a₂ b : ℕ}
    (ha : a₁ = a₂) : walkSlice p a₁ b ≍ walkSlice p a₂ b := by subst ha; rfl

lemma isSubwalk_copy_iff {s t u v u' v' : V} (hu : u = u') (hv : v = v')
    {p : G.Walk s t} {q : G.Walk u v} : (q.copy hu hv).IsSubwalk p ↔ q.IsSubwalk p := by
  subst hu hv; rfl

theorem walkEdgeAt : ∀ {s t : V} (p : G.Walk s t) (k : ℕ), k < p.length →
    G.Adj (p.getVert k) (p.getVert (k + 1))
  | _, _, .nil, k, hk => absurd hk (Nat.not_lt_zero k)
  | _, _, .cons hadj p', 0, _ => (Walk.getVert_zero p').symm ▸ hadj
  | _, _, .cons _ p', k + 1, hk => walkEdgeAt p' k (Nat.succ_lt_succ_iff.mp (by simpa using hk))

private lemma walkTakePrefix_dropPrefix_one_heq :
    ∀ {s t : V} (p : G.Walk s t) (k : ℕ) (hk : k < p.length),
      walkTakePrefix (walkDropPrefix p k) 1 ≍ Walk.cons (walkEdgeAt p k hk) Walk.nil
  | _, _, .nil, k, hk => absurd hk (Nat.not_lt_zero k)
  | _, _, .cons _ p', 0, _ => by cases p' <;> rfl
  | _, _, .cons _ p', k + 1, hk =>
    walkTakePrefix_dropPrefix_one_heq p' k (Nat.succ_lt_succ_iff.mp (by simpa using hk))

lemma walkSlice_succ_eq {s t : V} (p : G.Walk s t) (k : ℕ) (hk : k < p.length) :
    walkSlice p k (k + 1) = (Walk.cons (walkEdgeAt p k hk) Walk.nil).copy rfl
      (congrArg p.getVert (by omega : k + 1 = k + (k + 1 - k))) := by
  refine eq_of_heq ?_; rw [walkSlice_def]
  refine (walk_copy_heq _ _ _).trans ?_
  have h1 : walkTakePrefix (walkDropPrefix p k) (k + 1 - k) ≍
      walkTakePrefix (walkDropPrefix p k) 1 := by rw [show k + 1 - k = 1 by omega]
  exact h1.trans ((walkTakePrefix_dropPrefix_one_heq p k hk).trans (walk_copy_heq _ _ _).symm)

lemma weight_walkSlice_add {s t : V} (p : G.Walk s t) (w : V → V → ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (walkSlice p a c).weight w = (walkSlice p a b).weight w + (walkSlice p b c).weight w := by
  rw [← walkSlice_append_walkSlice p hab hbc, Walk.weight_append, weight_copy]

lemma weight_walkSlice_le_of_le {s t : V} (p : G.Walk s t) {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {a' a b b' : ℕ}
    (haa : a' ≤ a) (hab : a ≤ b) (hbb : b ≤ b') :
    (walkSlice p a b).weight w ≤ (walkSlice p a' b').weight w := by
  rw [weight_walkSlice_add p w haa (hab.trans hbb), weight_walkSlice_add p w hab hbb]
  have h1 := (walkSlice p a' a).weight_nonneg hw_nonneg
  have h2 := (walkSlice p b b').weight_nonneg hw_nonneg; linarith

/-- An alternating interleaved partition `π = π₀ ∘ e₀ ∘ π₁ ∘ ... ∘ e_{m-1} ∘ π_m`. -/
inductive InterleavedWalkPartition {V : Type*} (G : SimpleGraph V) :
    ∀ {s t : V}, G.Walk s t → Type _
  | single {s t : V} (sub : G.Walk s t) : InterleavedWalkPartition G sub
  | step {s m m' t : V} (sub : G.Walk s m) (hadj : G.Adj m m') (rest : G.Walk m' t)
      (tail : InterleavedWalkPartition G rest) :
      InterleavedWalkPartition G (sub.append (Walk.cons hadj rest))

namespace InterleavedWalkPartition

/-- Transport an `InterleavedWalkPartition` along a propositional equality of walks. -/
def cast {s t : V} {p q : G.Walk s t} (h : p = q) (ipart : InterleavedWalkPartition G p) :
    InterleavedWalkPartition G q := h ▸ ipart

/-- Transport an `InterleavedWalkPartition` along endpoint equalities via `Walk.copy`. -/
def copy {s t s' t' : V} (hs : s = s') (ht : t = t') {p : G.Walk s t}
    (ipart : InterleavedWalkPartition G p) : InterleavedWalkPartition G (p.copy hs ht) := by
  subst hs ht; exact ipart

/-- Number of subpaths in an interleaved walk partition. -/
def numSubpaths : ∀ {s t : V} {p : G.Walk s t}, InterleavedWalkPartition G p → ℕ
  | _, _, _, .single _ => 1
  | _, _, _, .step _ _ _ tail => tail.numSubpaths + 1

/-- Number of separator single edges in an interleaved walk partition. -/
def numSingleEdges : ∀ {s t : V} {p : G.Walk s t}, InterleavedWalkPartition G p → ℕ
  | _, _, _, .single _ => 0
  | _, _, _, .step _ _ _ tail => tail.numSingleEdges + 1

lemma numSingleEdges_add_one : ∀ {s t : V} {p : G.Walk s t} (ipart : InterleavedWalkPartition G p),
    ipart.numSingleEdges + 1 = ipart.numSubpaths
  | _, _, _, .single _ => rfl
  | _, _, _, .step _ _ _ tail => congrArg (· + 1) (numSingleEdges_add_one tail)

@[simp] lemma numSubpaths_cast {s t : V} {p q : G.Walk s t} (h : p = q)
    (ipart : InterleavedWalkPartition G p) :
    (ipart.cast h).numSubpaths = ipart.numSubpaths := by subst h; rfl

@[simp] lemma numSubpaths_copy {s t s' t' : V} (hs : s = s') (ht : t = t') {p : G.Walk s t}
    (ipart : InterleavedWalkPartition G p) :
    (ipart.copy hs ht).numSubpaths = ipart.numSubpaths := by subst hs ht; rfl

@[simp] lemma numSingleEdges_cast {s t : V} {p q : G.Walk s t} (h : p = q)
    (ipart : InterleavedWalkPartition G p) :
    (ipart.cast h).numSingleEdges = ipart.numSingleEdges := by subst h; rfl

@[simp] lemma numSingleEdges_copy {s t s' t' : V} (hs : s = s') (ht : t = t') {p : G.Walk s t}
    (ipart : InterleavedWalkPartition G p) :
    (ipart.copy hs ht).numSingleEdges = ipart.numSingleEdges := by subst hs ht; rfl

/-- Predicate asserting that every subpath piece in `ipart` satisfies `P`. -/
def AllSubpaths (P : ∀ {a b : V}, G.Walk a b → Prop) :
    ∀ {s t : V} {p : G.Walk s t}, InterleavedWalkPartition G p → Prop
  | _, _, _, .single sub => P sub
  | _, _, _, .step sub _ _ tail => P sub ∧ tail.AllSubpaths P

@[simp] lemma allSubpaths_single (P : ∀ {a b : V}, G.Walk a b → Prop) {s t : V}
    (sub : G.Walk s t) : (single sub).AllSubpaths P ↔ P sub := Iff.rfl

@[simp] lemma allSubpaths_step (P : ∀ {a b : V}, G.Walk a b → Prop) {s m m' t : V}
    (sub : G.Walk s m) (hadj : G.Adj m m') (rest : G.Walk m' t)
    (tail : InterleavedWalkPartition G rest) :
    (step sub hadj rest tail).AllSubpaths P ↔ P sub ∧ tail.AllSubpaths P := Iff.rfl

@[simp] lemma allSubpaths_cast (P : ∀ {a b : V}, G.Walk a b → Prop) {s t : V} {p q : G.Walk s t}
    (h : p = q) (ipart : InterleavedWalkPartition G p) :
    (ipart.cast h).AllSubpaths P ↔ ipart.AllSubpaths P := by subst h; rfl

@[simp] lemma allSubpaths_copy (P : ∀ {a b : V}, G.Walk a b → Prop) {s t s' t' : V}
    (hs : s = s') (ht : t = t') {p : G.Walk s t} (ipart : InterleavedWalkPartition G p) :
    (ipart.copy hs ht).AllSubpaths P ↔ ipart.AllSubpaths P := by subst hs ht; rfl

theorem AllSubpaths.mono {P Q : ∀ {a b : V}, G.Walk a b → Prop}
    (hPQ : ∀ {a b : V} (w : G.Walk a b), P w → Q w) :
    ∀ {s t : V} {p : G.Walk s t} {ipart : InterleavedWalkPartition G p},
      ipart.AllSubpaths P → ipart.AllSubpaths Q
  | _, _, _, .single sub, h => hPQ sub h
  | _, _, _, .step sub _ _ _, h => ⟨hPQ sub h.1, AllSubpaths.mono hPQ h.2⟩

/-- Push forward an `InterleavedWalkPartition` along a graph homomorphism `f : G →g H`. -/
def map {W : Type*} {H : SimpleGraph W} (f : G →g H) :
    ∀ {s t : V} {p : G.Walk s t}, InterleavedWalkPartition G p →
      InterleavedWalkPartition H (p.map f)
  | _, _, _, .single sub => InterleavedWalkPartition.single (sub.map f)
  | _, _, _, .step sub hadj rest tail =>
    (InterleavedWalkPartition.step (sub.map f) (f.map_rel hadj) (rest.map f)
      (tail.map f)).cast (by simp)

@[simp] lemma numSubpaths_map {W : Type*} {H : SimpleGraph W} (f : G →g H) :
    ∀ {s t : V} {p : G.Walk s t} (ipart : InterleavedWalkPartition G p),
      (ipart.map f).numSubpaths = ipart.numSubpaths
  | _, _, _, .single _ => rfl
  | _, _, _, .step _ _ _ tail => by
    rw [map, numSubpaths_cast]; exact congrArg (· + 1) (numSubpaths_map f tail)

@[simp] lemma numSingleEdges_map {W : Type*} {H : SimpleGraph W} (f : G →g H) :
    ∀ {s t : V} {p : G.Walk s t} (ipart : InterleavedWalkPartition G p),
      (ipart.map f).numSingleEdges = ipart.numSingleEdges
  | _, _, _, .single _ => rfl
  | _, _, _, .step _ _ _ tail => by
    rw [map, numSingleEdges_cast]; exact congrArg (· + 1) (numSingleEdges_map f tail)

theorem AllSubpaths.map {W : Type*} {H : SimpleGraph W} (f : G →g H)
    {P : ∀ {a b : V}, G.Walk a b → Prop} {Q : ∀ {a b : W}, H.Walk a b → Prop}
    (hPQ : ∀ {a b : V} (w : G.Walk a b), P w → Q (w.map f)) :
    ∀ {s t : V} {p : G.Walk s t} {ipart : InterleavedWalkPartition G p},
      ipart.AllSubpaths P → (ipart.map f).AllSubpaths Q
  | _, _, _, .single sub, h => hPQ sub h
  | _, _, _, .step sub _ _ _, h => by
    rw [InterleavedWalkPartition.map, allSubpaths_cast, allSubpaths_step]
    exact ⟨hPQ sub h.1, AllSubpaths.map f hPQ h.2⟩

private lemma walk_append_heq_aux {s m₁ t₁ m₂ t₂ : V}
    {u₁ : G.Walk s m₁} {v₁ : G.Walk m₁ t₁} {u₂ : G.Walk s m₂} {v₂ : G.Walk m₂ t₂}
    (hm : m₁ = m₂) (ht : t₁ = t₂) (hu : u₁ ≍ u₂) (hv : v₁ ≍ v₂) :
    u₁.append v₁ ≍ u₂.append v₂ := by subst hm ht; cases eq_of_heq hu; cases eq_of_heq hv; rfl

private lemma walk_cons_nil_heq {a₁ a₂ b : V} (ha : a₁ = a₂)
    (h₁ : G.Adj a₁ b) (h₂ : G.Adj a₂ b) :
    Walk.cons h₁ Walk.nil ≍ Walk.cons h₂ Walk.nil := by subst ha; rfl

lemma walkSlice_step_split {s t : V} (p : G.Walk s t) {a k b : ℕ}
    (hak : a ≤ k) (hkb : k < b) (hb : b ≤ p.length) :
    (walkSlice p a k).append
      (Walk.cons ((Nat.add_sub_cancel' hak).symm ▸ walkEdgeAt p k (lt_of_lt_of_le hkb hb))
        ((walkSlice p (k + 1) b).copy rfl
          (congrArg p.getVert (by omega : k + 1 + (b - (k + 1)) = a + (b - a))))) =
      walkSlice p a b := by
  have hk_lt : k < p.length := lt_of_lt_of_le hkb hb
  have hak' : a + (k - a) = k := Nat.add_sub_cancel' hak
  let hadj : G.Adj (p.getVert (a + (k - a))) (p.getVert (k + 1)) :=
    hak'.symm ▸ walkEdgeAt p k hk_lt
  have h1 := walkSlice_append_walkSlice p hak (Nat.le_succ k)
  have h2 := walkSlice_append_walkSlice p (Nat.le_trans hak (Nat.le_succ k)) hkb
  have h_assoc : (walkSlice p a k).append
      (((walkSlice p k (k + 1)).copy (congrArg p.getVert hak'.symm)
        (congrArg p.getVert (by omega : k + (k + 1 - k) = a + (k + 1 - a)))).append
        ((walkSlice p (k + 1) b).copy
          (congrArg p.getVert (by omega : k + 1 = a + (k + 1 - a)))
          (congrArg p.getVert (by omega : k + 1 + (b - (k + 1)) = a + (b - a))))) =
      walkSlice p a b := by
    rw [Walk.append_assoc]
    change ((walkSlice p a k).append ((walkSlice p k k.succ).copy _ _)).append
      ((walkSlice p k.succ b).copy _ _) = walkSlice p a b
    rw [h1, h2]
  refine eq_of_heq ?_
  have hcopy : (walkSlice p k (k + 1)).copy (congrArg p.getVert hak'.symm)
      (congrArg p.getVert (by omega : k + (k + 1 - k) = a + (k + 1 - a))) ≍
      Walk.cons hadj (Walk.nil : G.Walk (p.getVert (k + 1)) (p.getVert (k + 1))) := by
    rw [walkSlice_succ_eq p k hk_lt]
    exact (walk_copy_heq _ _ _).trans
      ((walk_copy_heq _ _ _).trans (walk_cons_nil_heq (congrArg p.getVert hak'.symm) _ _))
  have hrest : (walkSlice p (k + 1) b).copy
      (congrArg p.getVert (by omega : k + 1 = a + (k + 1 - a)))
      (congrArg p.getVert (by omega : k + 1 + (b - (k + 1)) = a + (b - a))) ≍
      (walkSlice p (k + 1) b).copy rfl
        (congrArg p.getVert (by omega : k + 1 + (b - (k + 1)) = a + (b - a))) :=
    (walk_copy_heq _ _ _).trans (walk_copy_heq _ _ _).symm
  have h_mid : ((walkSlice p k (k + 1)).copy (congrArg p.getVert hak'.symm)
      (congrArg p.getVert (by omega : k + (k + 1 - k) = a + (k + 1 - a)))).append
      ((walkSlice p (k + 1) b).copy
        (congrArg p.getVert (by omega : k + 1 = a + (k + 1 - a)))
        (congrArg p.getVert (by omega : k + 1 + (b - (k + 1)) = a + (b - a)))) ≍
      Walk.cons hadj ((walkSlice p (k + 1) b).copy rfl
        (congrArg p.getVert (by omega : k + 1 + (b - (k + 1)) = a + (b - a)))) :=
    walk_append_heq_aux (congrArg p.getVert (by omega)) rfl hcopy hrest
  exact (walk_append_heq_aux (congrArg p.getVert (by omega)) rfl HEq.rfl h_mid).symm.trans
    (heq_of_eq h_assoc)

/-- Inductive helper building an `InterleavedWalkPartition` from a strictly increasing
index chain. -/
def ofChainAux :
    ∀ (m : ℕ) {s t : V} (p : G.Walk s t) (c : ℕ → ℕ),
      c m ≤ p.length → (∀ i < m, c i < c (i + 1)) →
      Σ' (ipart : InterleavedWalkPartition G (walkSlice p (c 0) p.length)),
        ipart.numSubpaths = m + 1 ∧ ipart.numSingleEdges = m ∧
        ∀ P : (∀ {a b : V}, G.Walk a b → Prop),
          (∀ {a b a' b' : V} (ha : a = a') (hb : b = b') (w : G.Walk a b),
            P (w.copy ha hb) ↔ P w) →
          (∀ i < m, P (walkSlice p (c i) (c (i + 1) - 1))) →
          P (walkSlice p (c m) p.length) → ipart.AllSubpaths P
  | 0, _, _, p, c, _, _ =>
    ⟨.single (walkSlice p (c 0) p.length), rfl, rfl, fun _ _ _ hlast ↦ hlast⟩
  | m + 1, _, _, p, c, hcm, hstrict =>
    let h01 : c 0 < c 1 := hstrict 0 (Nat.zero_lt_succ m)
    let h1m : c 1 ≤ c (m + 1) :=
      WalkPartition.chain_mono_le c (fun j hj ↦ (hstrict j hj).le) (by omega) le_rfl
    let h1_le : c 1 ≤ p.length := h1m.trans hcm
    let k := c 1 - 1
    let hk0 : c 0 ≤ k := by omega
    let hk1 : k + 1 = c 1 := by omega
    let ⟨tail, hsub, hedge, hall⟩ :=
      ofChainAux m p (fun i ↦ c (i + 1)) hcm (fun i hi ↦ hstrict (i + 1) (by omega))
    let hu : p.getVert (c 1) = p.getVert (k + 1) := congrArg p.getVert hk1.symm
    let hv : p.getVert (c 1 + (p.length - c 1)) = p.getVert (c 0 + (p.length - c 0)) :=
      congrArg p.getVert (by omega)
    let stepRest := (walkSlice p (k + 1) p.length).copy rfl
      (congrArg p.getVert (by omega : k + 1 + (p.length - (k + 1)) = c 0 + (p.length - c 0)))
    let heqRest : ((walkSlice p (c 1) p.length).copy hu hv) = stepRest :=
      eq_of_heq ((walk_copy_heq _ _ _).trans
        ((walkSlice_congr_left_heq p hk1.symm).trans (walk_copy_heq _ _ _).symm))
    let tail' := (tail.copy hu hv).cast heqRest
    let hadj := (Nat.add_sub_cancel' hk0).symm ▸ walkEdgeAt p k (by omega)
    ⟨(InterleavedWalkPartition.step (walkSlice p (c 0) k) hadj stepRest tail').cast
        (walkSlice_step_split p hk0 (by omega : k < p.length) le_rfl),
      by rw [numSubpaths_cast, numSubpaths, numSubpaths_cast, numSubpaths_copy, hsub],
      by rw [numSingleEdges_cast, numSingleEdges, numSingleEdges_cast, numSingleEdges_copy, hedge],
      fun P hP_copy hP_mid hP_last ↦ by
        rw [allSubpaths_cast, allSubpaths_step, allSubpaths_cast, allSubpaths_copy]
        exact ⟨hP_mid 0 (Nat.zero_lt_succ m),
          hall P hP_copy (fun i hi ↦ hP_mid (i + 1) (by omega)) hP_last⟩⟩

/-- Construct an `InterleavedWalkPartition G p` from `0 = c 0 < c 1 < ... < c m ≤ p.length`. -/
def ofChain {s t : V} (p : G.Walk s t) (m : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcm : c m ≤ p.length) (hstrict : ∀ i < m, c i < c (i + 1)) :
    InterleavedWalkPartition G p :=
  let ⟨ipart, _⟩ := ofChainAux m p c hcm hstrict
  have hs : p.getVert (c 0) = s := by rw [hc0, Walk.getVert_zero]
  have ht : p.getVert (c 0 + (p.length - c 0)) = t := by
    rw [hc0, Nat.sub_zero, Nat.zero_add, Walk.getVert_length]
  (ipart.copy hs ht).cast (WalkPartition.walkSlice_full p (c 0) p.length hc0 rfl hs ht)

@[simp] lemma numSubpaths_ofChain {s t : V} (p : G.Walk s t) (m : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcm : c m ≤ p.length) (hstrict : ∀ i < m, c i < c (i + 1)) :
    (ofChain p m c hc0 hcm hstrict).numSubpaths = m + 1 := by
  simp [ofChain, (ofChainAux m p c hcm hstrict).2.1]

@[simp] lemma numSingleEdges_ofChain {s t : V} (p : G.Walk s t) (m : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcm : c m ≤ p.length) (hstrict : ∀ i < m, c i < c (i + 1)) :
    (ofChain p m c hc0 hcm hstrict).numSingleEdges = m := by
  simp [ofChain, (ofChainAux m p c hcm hstrict).2.2.1]

theorem allSubpaths_ofChain {s t : V} (p : G.Walk s t) (m : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcm : c m ≤ p.length) (hstrict : ∀ i < m, c i < c (i + 1))
    (P : ∀ {a b : V}, G.Walk a b → Prop)
    (hP_copy : ∀ {a b a' b' : V} (ha : a = a') (hb : b = b') (w : G.Walk a b),
      P (w.copy ha hb) ↔ P w)
    (hP_mid : ∀ i < m, P (walkSlice p (c i) (c (i + 1) - 1)))
    (hP_last : P (walkSlice p (c m) p.length)) :
    (ofChain p m c hc0 hcm hstrict).AllSubpaths P := by
  simp [ofChain, (ofChainAux m p c hcm hstrict).2.2.2 P hP_copy hP_mid hP_last]

end InterleavedWalkPartition

end InterleavedWalkPartitions

section GreedyChainAndParityHelpers

variable {V : Type*}

/-- Greedy maximal slice decomposition of `p : G.Walk s t` relative to any predicate `P` holding
on trivial walks and invariant under `Walk.copy`. -/
theorem greedyChain_of_pred {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (P : ∀ {a b : V}, G.Walk a b → Prop) (hP_nil : ∀ a : V, P (Walk.nil : G.Walk a a))
    (hP_copy : ∀ {a b a' b' : V} (ha : a = a') (hb : b = b') (w : G.Walk a b),
      P (w.copy ha hb) ↔ P w) :
    ∃ (m : ℕ) (c : ℕ → ℕ),
      c 0 = 0 ∧ c m ≤ p.length ∧ (∀ i < m, c i < c (i + 1)) ∧
      (∀ i < m, P (walkSlice p (c i) (c (i + 1) - 1))) ∧
      (∀ i < m, ¬ P (walkSlice p (c i) (c (i + 1)))) ∧ P (walkSlice p (c m) p.length) := by
  classical
  have hnext : ∀ i, i ≤ p.length → ∃ j, i ≤ j ∧ j ≤ p.length ∧ P (walkSlice p i j) ∧
      ∀ j', j < j' → j' ≤ p.length → ¬ P (walkSlice p i j') := fun i hi ↦ by
    let S := (Finset.Icc i p.length).filter (fun j ↦ P (walkSlice p i j))
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hi⟩, by
      rw [← WalkPartition.walkSlice_self p i, hP_copy]; exact hP_nil _⟩
    let j := S.max' ⟨i, hiS⟩
    have hj := Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)
    have hjb := Finset.mem_Icc.mp hj.1
    refine ⟨j, hjb.1, hjb.2, hj.2, fun j' h1 h2 hP' ↦ ?_⟩
    have hle := S.le_max' j'
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hP'⟩)
    omega
  have hgo : ∀ fuel i, i ≤ p.length → p.length - i ≤ fuel →
      ∃ (m : ℕ) (c : ℕ → ℕ),
        c 0 = i ∧ c m ≤ p.length ∧ (∀ r < m, c r < c (r + 1)) ∧
        (∀ r < m, P (walkSlice p (c r) (c (r + 1) - 1))) ∧
        (∀ r < m, ¬ P (walkSlice p (c r) (c (r + 1)))) ∧ P (walkSlice p (c m) p.length) := by
    intro fuel; induction fuel with
    | zero =>
      intro i hi hfuel; have hieq : i = p.length := by omega
      refine ⟨0, fun _ ↦ i, rfl, hi, fun _ h ↦ by omega, fun _ h ↦ by omega,
        fun _ h ↦ by omega, ?_⟩
      dsimp only; rw [hieq, ← WalkPartition.walkSlice_self p p.length, hP_copy]; exact hP_nil _
    | succ fuel ih =>
      intro i hi hfuel; obtain ⟨j, hij, hj_len, hPj, hmax⟩ := hnext i hi
      by_cases hj_end : j = p.length
      · exact ⟨0, fun _ ↦ i, rfl, hi, fun _ h ↦ by omega, fun _ h ↦ by omega,
          fun _ h ↦ by omega, hj_end ▸ hPj⟩
      · obtain ⟨m', c', hc'0, hc'm, hstrict', hmid', hnot', hlast'⟩ :=
          ih (j + 1) (by omega) (by omega)
        let c : ℕ → ℕ := fun r ↦ match r with | 0 => i | r + 1 => c' r
        refine ⟨m' + 1, c, rfl, hc'm, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, hlast'⟩
        · cases r with
          | zero => dsimp only [c]; rw [hc'0]; omega
          | succ r => exact hstrict' r (by omega)
        · cases r with
          | zero => dsimp only [c]; rw [hc'0, Nat.add_sub_cancel]; exact hPj
          | succ r => exact hmid' r (by omega)
        · cases r with
          | zero =>
            dsimp only [c]; rw [hc'0]; exact hmax (j + 1) (Nat.lt_succ_self j) (by omega)
          | succ r => exact hnot' r (by omega)
  exact hgo p.length 0 (Nat.zero_le _) le_rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

lemma walk_weight_eq_edges_sum {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) :
    ∀ {u v : V} (p : G.Walk u v), p.weight w = (p.edges.map (edgeWeight w hw_symm)).sum
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    rw [Walk.weight_cons, Walk.edges_cons, List.map_cons, List.sum_cons,
      edgeWeight_mk, walk_weight_eq_edges_sum hw_symm q]

lemma mem_support_of_mem_edges {G : SimpleGraph V} :
    ∀ {u v : V} {p : G.Walk u v} {x y : V}, s(x, y) ∈ p.edges → x ∈ p.support ∧ y ∈ p.support
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons _ q, x, y, h => by
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by simp [Walk.start_mem_support], by simp [Walk.start_mem_support]⟩
    · have ih := mem_support_of_mem_edges h
      exact ⟨Walk.support_subset_support_cons _ _ ih.1, Walk.support_subset_support_cons _ _ ih.2⟩

lemma walk_edges_zmod2_parity [DecidableEq V] {G : SimpleGraph V} (z : V) :
    ∀ {u v : V} (p : G.Walk u v),
      (p.edges.map (fun e ↦ if z ∈ e then (1 : ZMod 2) else 0)).sum =
        (if z = u then 1 else 0) + (if z = v then 1 else 0)
  | u, _, .nil => by simp [zmod2_add_self]
  | u, _, .cons (v := b) hadj q => by
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, walk_edges_zmod2_parity z q]
    have hstep : (if z ∈ s(u, b) then (1 : ZMod 2) else 0) =
        (if z = u then 1 else 0) + (if z = b then 1 else 0) := by
      by_cases hzu : z = u <;> by_cases hzb : z = b <;>
        simp [hzu, hzb, hadj.ne, hadj.ne.symm]
    rw [hstep, add_assoc, ← add_assoc (if z = b then (1 : ZMod 2) else 0),
      zmod2_add_self, zero_add]

lemma list_map_zmod2_eq_zero {α : Type*} [DecidableEq α] (g : α → ZMod 2) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → (∀ e, Even (l.count e) ∨ g e = 0) →
      (l.map g).sum = 0
  | _, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, x :: l', hlen, hall => by
    rw [List.map_cons, List.sum_cons]
    by_cases hgx : g x = 0
    · have hall' : ∀ e, Even (l'.count e) ∨ g e = 0 := fun e ↦ by
        by_cases hex : e = x
        · exact Or.inr (hex ▸ hgx)
        · simpa [List.count_cons_of_ne (Ne.symm hex)] using hall e
      rw [hgx, zero_add, list_map_zmod2_eq_zero g n l' (by simp at hlen; omega) hall']
    · have hevx : Even ((x :: l').count x) := (hall x).resolve_right hgx
      have hpos : 0 < l'.count x := by
        rw [List.count_cons_self] at hevx; by_contra h0
        have h0' : l'.count x = 0 := by omega
        rw [h0', zero_add] at hevx; exact absurd hevx (by decide)
      have hperm : l'.Perm (x :: l'.erase x) := List.perm_cons_erase (List.count_pos_iff.mp hpos)
      have hsum_eq : (l'.map g).sum = g x + ((l'.erase x).map g).sum := by
        simpa using (hperm.map g).sum_eq
      have hlen'' : (l'.erase x).length ≤ n := by
        have := hperm.length_eq; simp only [List.length_cons] at hlen this; omega
      have hall'' : ∀ e, Even ((l'.erase x).count e) ∨ g e = 0 := fun e ↦ by
        by_cases hex : e = x
        · subst hex; have hcnt := hperm.count_eq e; rw [List.count_cons_self] at hcnt
          rw [List.count_cons_self] at hevx; obtain ⟨k, hk⟩ := hevx
          exact Or.inl ⟨k - 1, by omega⟩
        · have hcnt := hperm.count_eq e; rw [List.count_cons_of_ne (Ne.symm hex)] at hcnt
          simpa [List.count_cons_of_ne (Ne.symm hex), hcnt] using hall e
      rw [hsum_eq, list_map_zmod2_eq_zero g n (l'.erase x) hlen'' hall'', add_zero, zmod2_add_self]

lemma list_map_sum_le_of_nodup {α : Type*} (f : α → ℝ) :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ e ∈ l₁, e ∈ l₂) → (∀ e ∈ l₂, 0 ≤ f e) →
      (l₁.map f).sum ≤ (l₂.map f).sum
  | [], l₂, _, _, hf => List.sum_nonneg fun r hr ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr; exact hf e he
  | x :: l₁', l₂, hnodup, hsub, hf => by
    classical
    rw [List.nodup_cons] at hnodup
    have hperm : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase (hsub x (.head _))
    have hsum2 : (l₂.map f).sum = f x + ((l₂.erase x).map f).sum := by
      simpa using (hperm.map f).sum_eq
    have hsub' : ∀ e ∈ l₁', e ∈ l₂.erase x := fun e he ↦ by
      have hne : e ≠ x := fun hex ↦ hnodup.1 (hex ▸ he)
      exact (List.mem_erase_of_ne hne).mpr (hsub e (.tail _ he))
    have hf' : ∀ e ∈ l₂.erase x, 0 ≤ f e := fun e he ↦ hf e (List.mem_of_mem_erase he)
    rw [List.map_cons, List.sum_cons, hsum2]
    linarith [list_map_sum_le_of_nodup f l₁' (l₂.erase x) hnodup.2 hsub' hf']

lemma sum_list_map_finset {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (l : List (Sym2 V)) (g : α → Sym2 V → M) :
    ∑ z ∈ s, (l.map (g z)).sum = (l.map (fun e ↦ ∑ z ∈ s, g z e)).sum := by
  induction l with | nil => simp | cons e l ih => simp [ih, Finset.sum_add_distrib]

end GreedyChainAndParityHelpers

end

end Papers.arxiv_2309_07964
