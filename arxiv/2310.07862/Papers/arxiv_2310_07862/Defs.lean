module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "An
   $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal",
   arXiv:2310.07862, https://arxiv.org/abs/2310.07862. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Data.EReal.Basic
public import PaperLib.Combinatorics.GraphMinor.Contraction

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries for the Steiner Point Removal Lower Bound (`arXiv:2310.07862`)

This module formalizes the foundational definitions and Section 2 results of Yu Chen and Zihan Tan,
*"An $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal"*
(`arXiv:2310.07862`, `main.tex`):

- Extended-real shortest-path distance `weightedEDist` and weighted girth `weightedGirth` on
  `SimpleGraph`, built over `SimpleGraph.walkLength` and `SimpleGraph.vertexDist` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`.
- The Steiner point removal (SPR) solution predicate `IsSPRSolution` over `SimpleGraph.IsMinor`
  from `PaperLib.Combinatorics.GraphMinor.Contraction` (equivalent to stepwise contractions and
  deletions via `SimpleGraph.isMinor_iff_isStepMinor`).
- Image walks `imageWalk` mapping walks in a terminal graph `H` on `T` into walks in `G`.
- **Observation 1**: `obs_girth_of_isPath`, `obs_girth`.
- **Observation 2**: `obs_minor`, `obs_stepMinor`.
- **Observation 3**: `obs_length`.
- **Corollary 4**: `cor_minor_dist`, `cor_minor_dist_of_spr`.
- Non-vacuity witnesses (`isSPRSolution_path4_witness`, `obs_girth_cycle4_witness`).
-/

public section

namespace Papers.arxiv_2310_07862

open SimpleGraph

section WeightedMetrics

variable {V : Type*}

/-- Extended-real shortest-path distance between `u` and `v` in `(G, w)` (`⊤` if unreachable). -/
noncomputable def weightedEDist (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) : EReal :=
  ⨅ p : G.Walk u v, (SimpleGraph.walkLength w p : EReal)

/-- Weighted girth of `(G, w)`: the infimum of edge-weight sums of all simple cycles (`⊤` when
`G` is acyclic). -/
noncomputable def weightedGirth (G : SimpleGraph V) (w : Sym2 V → ℝ) : EReal :=
  ⨅ (u : V) (c : G.Walk u u) (_ : c.IsCycle), (SimpleGraph.walkLength w c : EReal)

/-- Every walk `p : G.Walk u v` upper-bounds `weightedEDist G w u v`. -/
theorem weightedEDist_le (G : SimpleGraph V) (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    weightedEDist G w u v ≤ (SimpleGraph.walkLength w p : EReal) :=
  iInf_le (fun q : G.Walk u v ↦ (SimpleGraph.walkLength w q : EReal)) p

/-- When `u` and `v` are unreachable in `G`, `weightedEDist G w u v = ⊤`. -/
theorem weightedEDist_of_not_reachable {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (h : ¬ G.Reachable u v) : weightedEDist G w u v = ⊤ := by
  have : IsEmpty (G.Walk u v) := ⟨fun p ↦ h ⟨p⟩⟩
  simp [weightedEDist]

/-- When `V` is finite, `u` and `v` are reachable in `G`, and `w` is nonnegative on edges of `G`,
`weightedEDist G w u v` equals `(SimpleGraph.vertexDist G w u v : EReal)`. -/
theorem weightedEDist_eq_coe_vertexDist [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (hr : G.Reachable u v) :
    weightedEDist G w u v = (SimpleGraph.vertexDist G w u v : EReal) := by
  apply le_antisymm
  · obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
    rw [← hp]
    exact weightedEDist_le G w p
  · refine le_iInf fun p ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (SimpleGraph.vertexDist_le hw p)

/-- Lower bound characterization of `weightedEDist`: `r ≤ weightedEDist G w u v` iff every walk
from `u` to `v` has length at least `r`. -/
theorem le_weightedEDist_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {u v : V} {r : EReal} :
    r ≤ weightedEDist G w u v ↔
      ∀ p : G.Walk u v, r ≤ (SimpleGraph.walkLength w p : EReal) :=
  le_iInf_iff

/-- Every simple cycle `c` in `G` upper-bounds `weightedGirth G w`. -/
theorem weightedGirth_le_of_isCycle {G : SimpleGraph V} (w : Sym2 V → ℝ) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    weightedGirth G w ≤ (SimpleGraph.walkLength w c : EReal) :=
  iInf_le_of_le u (iInf_le_of_le c (iInf_le _ hc))

/-- Lower bound characterization of `weightedGirth`: `r ≤ weightedGirth G w` iff every simple
cycle has edge-weight sum at least `r`. -/
theorem le_weightedGirth_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {r : EReal} :
    r ≤ weightedGirth G w ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → r ≤ (SimpleGraph.walkLength w c : EReal) := by
  simp [weightedGirth]

/-- Under unit weights, `walkLength` equals the combinatorial walk length. -/
theorem walkLength_const_one {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength (fun _ : Sym2 V ↦ (1 : ℝ)) p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ q ih =>
    rw [SimpleGraph.walkLength_cons, Walk.length_cons, ih]
    push_cast
    ring

/-- Monotonicity of `walkLength` along subwalks under nonnegative edge weights. -/
theorem walkLength_le_of_isSubwalk {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v u' v' : V}
    {p₁ : G.Walk u v} {p₂ : G.Walk u' v'} (hsub : p₁.IsSubwalk p₂) :
    SimpleGraph.walkLength w p₁ ≤ SimpleGraph.walkLength w p₂ := by
  unfold SimpleGraph.walkLength
  refine List.Sublist.sum_le_sum (hsub.edges_isInfix.sublist.map w) fun x hx ↦ ?_
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  induction e using Sym2.ind with
  | _ a b => exact hw (p₂.edges_subset_edgeSet he)

/-- **Observation 1 (`\label{obs: girth}`, general simple-path form)**: if `P` is a simple `u`-`v`
path and `Q` is any (possibly non-simple) `u`-`v` walk in an edge-weighted graph `(G, w)` with
nonnegative edge weights, then either every edge of `P` belongs to `Q`, or
`weightedGirth G w ≤ |P| + |Q|`. -/
theorem obs_girth_of_isPath {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V}
    (P Q : G.Walk u v) (hP : P.IsPath) :
    (∀ e ∈ P.edges, e ∈ Q.edges) ∨
      weightedGirth G w ≤ (SimpleGraph.walkLength w P + SimpleGraph.walkLength w Q : EReal) := by
  classical
  by_cases heq : P = Q.bypass
  · left
    intro e he
    rw [heq] at he
    exact Q.edges_bypass_sublist_edges.subset he
  · right
    obtain ⟨u', v', p', q', hp'sub, hq'sub, hcyc⟩ :=
      SimpleGraph.Walk.IsPath.exists_isCycle_of_ne hP Q.bypass_isPath heq
    have h1 : SimpleGraph.walkLength w p' ≤ SimpleGraph.walkLength w P :=
      walkLength_le_of_isSubwalk hw hp'sub
    have h2 : SimpleGraph.walkLength w q' ≤ SimpleGraph.walkLength w Q :=
      (walkLength_le_of_isSubwalk hw hq'sub).trans (SimpleGraph.walkLength_bypass_le w hw Q)
    have hcycLen :
        SimpleGraph.walkLength w (p'.append q'.reverse) ≤
          SimpleGraph.walkLength w P + SimpleGraph.walkLength w Q := by
      rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_reverse]
      linarith
    exact (weightedGirth_le_of_isCycle w hcyc).trans (EReal.coe_le_coe_iff.mpr hcycLen)

private lemma bypass_eq_self_of_isPath [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.bypass = p := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.bypass.eq_def]
    dsimp only
    have hq : q.IsPath := hp.of_cons
    have hnot := ((Walk.cons_isPath_iff hadj q).mp hp).2
    simp only [ih hq, hnot, ↓reduceDIte]

/-- For strictly positive edge weights, bypassing a non-simple walk strictly decreases its
weighted length. -/
theorem walkLength_bypass_lt_of_not_isPath [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {u v : V}
    (P : G.Walk u v) (hP : ¬ P.IsPath) :
    SimpleGraph.walkLength w P.bypass < SimpleGraph.walkLength w P := by
  have hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ (hw h).le
  induction P with
  | nil => exact absurd Walk.IsPath.nil hP
  | cons hadj q ih =>
    rename_i a b c
    rw [SimpleGraph.Walk.bypass.eq_def]
    dsimp only
    split_ifs with hmem
    · have hsplit : (q.bypass.takeUntil a hmem).append (q.bypass.dropUntil a hmem) = q.bypass :=
        Walk.take_spec q.bypass hmem
      have h1 : SimpleGraph.walkLength w (q.bypass.dropUntil a hmem) ≤
          SimpleGraph.walkLength w q.bypass := by
        have hlen := congrArg (SimpleGraph.walkLength w) hsplit
        rw [SimpleGraph.walkLength_append] at hlen
        have hnn := SimpleGraph.walkLength_nonneg w hw_nn (q.bypass.takeUntil a hmem)
        linarith
      have h2 : SimpleGraph.walkLength w q.bypass ≤ SimpleGraph.walkLength w q :=
        SimpleGraph.walkLength_bypass_le w hw_nn q
      rw [SimpleGraph.walkLength_cons]
      have hpos : 0 < w s(a, b) := hw hadj
      linarith
    · have hq : ¬ q.IsPath := by
        intro hqp
        rw [bypass_eq_self_of_isPath hqp] at hmem
        exact hP (Walk.IsPath.cons hqp hmem)
      rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]
      linarith [ih hq]

/-- For strictly positive edge weights, any walk achieving `SimpleGraph.vertexDist` is simple. -/
theorem isPath_of_walkLength_eq_vertexDist {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {u v : V}
    {P : G.Walk u v} (hshort : SimpleGraph.walkLength w P = SimpleGraph.vertexDist G w u v) :
    P.IsPath := by
  classical
  by_contra hP
  have hlt := walkLength_bypass_lt_of_not_isPath hw P hP
  have hle : SimpleGraph.vertexDist G w u v ≤ SimpleGraph.walkLength w P.bypass :=
    SimpleGraph.vertexDist_le (fun _ _ h ↦ (hw h).le) P.bypass
  linarith

/-- **Observation 1 (`\label{obs: girth}`, shortest-path statement from `main.tex:185-188`)**:
for a positively weighted graph `(G, w)`, if `P` is a shortest `u`-`v` walk in `G` and `Q` is any
other (possibly non-simple) `u`-`v` walk in `G`, then either `P ⊆ Q` (edge-wise) or
`|P| + |Q| ≥ girth(G, w)`. -/
theorem obs_girth {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {u v : V}
    (P Q : G.Walk u v)
    (hshort : SimpleGraph.walkLength w P = SimpleGraph.vertexDist G w u v) :
    (∀ e ∈ P.edges, e ∈ Q.edges) ∨
      weightedGirth G w ≤ (SimpleGraph.walkLength w P + SimpleGraph.walkLength w Q : EReal) :=
  obs_girth_of_isPath (fun _ _ h ↦ (hw h).le) P Q
    (isPath_of_walkLength_eq_vertexDist hw hshort)

end WeightedMetrics

section MinorsAndSPR

variable {V W : Type*}

/-- **Observation 2 (`\label{obs: minor}`, `main.tex:203-206`)**: if `H` is a minor of `G` on finite
vertex types, then `|E(H)| ≤ |E(G)|`. Direct recall of `SimpleGraph.IsMinor.ncard_edgeSet_le` from
`PaperLib.Combinatorics.GraphMinor.Contraction`. -/
theorem obs_minor [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : SimpleGraph.IsMinor H G) : H.edgeSet.ncard ≤ G.edgeSet.ncard :=
  h.ncard_edgeSet_le

/-- **Observation 2 (stepwise edge-deletion / vertex-deletion / edge-contraction minor form)**:
if `H` is obtained from `G` by deletions and edge contractions (`SimpleGraph.IsStepMinor`), then
`|E(H)| ≤ |E(G)|`. -/
theorem obs_stepMinor.{u} {W' V' : Type u} [Finite W'] [Finite V']
    {H : SimpleGraph W'} {G : SimpleGraph V'} (h : SimpleGraph.IsStepMinor H G) :
    H.edgeSet.ncard ≤ G.edgeSet.ncard :=
  h.isMinor.ncard_edgeSet_le

/-- A Steiner Point Removal (SPR) solution `(H, wH)` of an edge-weighted graph `(G, wG)` with
respect to a terminal subset `T ⊆ V` with multiplicative stretch `α ≥ 1`:
1. `H` is a minor of `G` with vertex set `T` (`SimpleGraph.IsMinor H G`);
2. `wH` assigns nonnegative real lengths to edges of `H`;
3. `1 ≤ α`; and
4. for every pair of terminals `t, t' ∈ T` reachable in `G`, they are reachable in `H` and
   `dist_G(t, t') ≤ dist_H(t, t') ≤ α * dist_G(t, t')`. -/
structure IsSPRSolution (G : SimpleGraph V) (wG : Sym2 V → ℝ) (T : Set V)
    (H : SimpleGraph T) (wH : Sym2 T → ℝ) (α : ℝ) : Prop where
  /-- `H` is a graph minor of `G`. -/
  isMinor : SimpleGraph.IsMinor H G
  /-- Edge weights of `H` are nonnegative. -/
  weight_nonneg : ∀ ⦃a b : T⦄, H.Adj a b → 0 ≤ wH s(a, b)
  /-- Stretch factor satisfies `α ≥ 1`. -/
  one_le_stretch : 1 ≤ α
  /-- Pairwise terminal reachability is preserved in `H`. -/
  reachable : ∀ t t' : T, G.Reachable t.val t'.val → H.Reachable t t'
  /-- Terminal distances in `H` dominate distances in `G`. -/
  dist_ge : ∀ t t' : T, G.Reachable t.val t'.val →
    SimpleGraph.vertexDist G wG t.val t'.val ≤ SimpleGraph.vertexDist H wH t t'
  /-- Terminal distances in `H` are stretched by at most `α`. -/
  dist_le : ∀ t t' : T, G.Reachable t.val t'.val →
    SimpleGraph.vertexDist H wH t t' ≤ α * SimpleGraph.vertexDist G wG t.val t'.val

/-- **Observation 3 (`\label{obs: length}`, `main.tex:224-230`)**: in any SPR solution `(H, wH)` of
`(G, wG)` on terminal set `T`, every edge `(t, t')` of `H` between `G`-reachable terminals has
length at least `dist_G(t, t')`. -/
theorem obs_length {G : SimpleGraph V} {wG : Sym2 V → ℝ} {T : Set V}
    {H : SimpleGraph T} {wH : Sym2 T → ℝ} {α : ℝ}
    (hspr : IsSPRSolution G wG T H wH α) {t t' : T}
    (hreach : G.Reachable t.val t'.val) (hadj : H.Adj t t') :
    SimpleGraph.vertexDist G wG t.val t'.val ≤ wH s(t, t') :=
  (hspr.dist_ge t t' hreach).trans (SimpleGraph.vertexDist_adj_le hspr.weight_nonneg hadj)

/-- The *image walk* in `G` of a walk `p` in a graph `H` on terminal set `T`, obtained by
sequentially concatenating chosen `G`-walks `geo a b` for each consecutive pair `(a, b)` along
`p`. -/
def imageWalk {G : SimpleGraph V} {T : Set V} {H : SimpleGraph T}
    (geo : ∀ a b : T, G.Walk a.val b.val) :
    ∀ {t₀ tᵣ : T}, H.Walk t₀ tᵣ → G.Walk t₀.val tᵣ.val
  | _, _, .nil => .nil
  | _, _, .cons _ q => (geo _ _).append (imageWalk geo q)

/-- `walkLength` of `imageWalk` on `Walk.nil` is `0`. -/
@[simp]
theorem walkLength_imageWalk_nil {G : SimpleGraph V} (wG : Sym2 V → ℝ) {T : Set V}
    {H : SimpleGraph T} (geo : ∀ a b : T, G.Walk a.val b.val) (t : T) :
    SimpleGraph.walkLength wG (imageWalk (H := H) geo (Walk.nil : H.Walk t t)) = 0 := by
  rfl

/-- `walkLength` of `imageWalk` on `Walk.cons`. -/
@[simp]
theorem walkLength_imageWalk_cons {G : SimpleGraph V} (wG : Sym2 V → ℝ) {T : Set V}
    {H : SimpleGraph T} (geo : ∀ a b : T, G.Walk a.val b.val) {t₀ t₁ tᵣ : T}
    (h : H.Adj t₀ t₁) (q : H.Walk t₁ tᵣ) :
    SimpleGraph.walkLength wG (imageWalk geo (Walk.cons h q)) =
      SimpleGraph.walkLength wG (geo t₀ t₁) + SimpleGraph.walkLength wG (imageWalk geo q) := by
  exact SimpleGraph.walkLength_append wG (geo t₀ t₁) (imageWalk geo q)

/-- An edge `e` belongs to `imageWalk geo p` iff it belongs to `geo d.fst d.snd` for some dart `d`
of `p`. -/
theorem mem_edges_imageWalk_iff {G : SimpleGraph V} {T : Set V} {H : SimpleGraph T}
    (geo : ∀ a b : T, G.Walk a.val b.val) {t₀ tᵣ : T} (p : H.Walk t₀ tᵣ) (e : Sym2 V) :
    e ∈ (imageWalk geo p).edges ↔ ∃ d ∈ p.darts, e ∈ (geo d.fst d.snd).edges := by
  induction p with
  | nil => simp [imageWalk]
  | cons hadj q ih =>
    simp only [imageWalk, Walk.edges_append, List.mem_append, Walk.darts_cons, List.mem_cons,
      exists_eq_or_imp, ih]

/-- Upper bound on the length of an image walk in terms of the length of the `H`-walk when each
edge weight `wH(a, b)` dominates the length of `geo a b`. -/
theorem walkLength_imageWalk_le {G : SimpleGraph V} {wG : Sym2 V → ℝ} {T : Set V}
    {H : SimpleGraph T} {wH : Sym2 T → ℝ} (geo : ∀ a b : T, G.Walk a.val b.val)
    (hgeo : ∀ ⦃a b : T⦄, H.Adj a b → SimpleGraph.walkLength wG (geo a b) ≤ wH s(a, b))
    {t₀ tᵣ : T} (p : H.Walk t₀ tᵣ) :
    SimpleGraph.walkLength wG (imageWalk geo p) ≤ SimpleGraph.walkLength wH p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [walkLength_imageWalk_cons, SimpleGraph.walkLength_cons]
    linarith [hgeo hadj]

/-- **Corollary 4 (`\label{obs: minor dist}`, `main.tex:232-240`)**: if every edge `(a, b)` of `H`
has length at least `dist_G(a, b)`, `geo a b` is a shortest `a`-`b` path in `G`, and `P` is a
shortest `t₀`-`tᵣ` path in `H`, then the image walk `R = imageWalk geo P` satisfies
`dist_G(t₀, tᵣ) ≤ |R| ≤ dist_H(t₀, tᵣ)`. -/
theorem cor_minor_dist {G : SimpleGraph V} {wG : Sym2 V → ℝ}
    (hwG : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ wG s(x, y)) {T : Set V}
    {H : SimpleGraph T} {wH : Sym2 T → ℝ}
    (hEdge : ∀ ⦃a b : T⦄, H.Adj a b →
      SimpleGraph.vertexDist G wG a.val b.val ≤ wH s(a, b))
    (geo : ∀ a b : T, G.Walk a.val b.val)
    (hgeo : ∀ a b : T, SimpleGraph.walkLength wG (geo a b) =
      SimpleGraph.vertexDist G wG a.val b.val)
    {t₀ tᵣ : T} (P : H.Walk t₀ tᵣ)
    (hP : SimpleGraph.walkLength wH P = SimpleGraph.vertexDist H wH t₀ tᵣ) :
    SimpleGraph.vertexDist G wG t₀.val tᵣ.val ≤
        SimpleGraph.walkLength wG (imageWalk geo P) ∧
      SimpleGraph.walkLength wG (imageWalk geo P) ≤ SimpleGraph.vertexDist H wH t₀ tᵣ := by
  refine ⟨SimpleGraph.vertexDist_le hwG (imageWalk geo P), ?_⟩
  rw [← hP]
  refine walkLength_imageWalk_le geo (fun a b hab ↦ ?_) P
  rw [hgeo a b]
  exact hEdge hab

/-- **Corollary 4 specialized to an SPR solution**: for any SPR solution `(H, wH)` of a connected
weighted graph `(G, wG)`, shortest `t₀`-`tᵣ` path `P` in `H`, and image walk
`R = imageWalk geo P`, `dist_G(t₀, tᵣ) ≤ |R| ≤ dist_H(t₀, tᵣ)`. -/
theorem cor_minor_dist_of_spr {G : SimpleGraph V} {wG : Sym2 V → ℝ}
    (hG : G.Connected) (hwG : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ wG s(x, y)) {T : Set V}
    {H : SimpleGraph T} {wH : Sym2 T → ℝ} {α : ℝ}
    (hspr : IsSPRSolution G wG T H wH α)
    (geo : ∀ a b : T, G.Walk a.val b.val)
    (hgeo : ∀ a b : T, SimpleGraph.walkLength wG (geo a b) =
      SimpleGraph.vertexDist G wG a.val b.val)
    {t₀ tᵣ : T} (P : H.Walk t₀ tᵣ)
    (hP : SimpleGraph.walkLength wH P = SimpleGraph.vertexDist H wH t₀ tᵣ) :
    SimpleGraph.vertexDist G wG t₀.val tᵣ.val ≤
        SimpleGraph.walkLength wG (imageWalk geo P) ∧
      SimpleGraph.walkLength wG (imageWalk geo P) ≤ SimpleGraph.vertexDist H wH t₀ tᵣ :=
  cor_minor_dist hwG (fun _ _ hab ↦ obs_length hspr (hG _ _) hab) geo hgeo P hP

end MinorsAndSPR

section Witnesses

/-- Non-vacuity witness for `IsSPRSolution`: on the 4-vertex path graph `pathGraph 4` with unit
edge weights and terminal subset `{0, 3}`, the 1-edge complete graph `⊤ : SimpleGraph T` with edge
weight `3` is an exact `1`-stretch SPR solution (contracting `{0, 1}` and `{2, 3}`), proving that
`IsSPRSolution` is inhabited on a genuine nontrivial weighted graph with Steiner vertices. -/
theorem isSPRSolution_path4_witness :
    ∃ (T : Set (Fin 4)) (H : SimpleGraph T) (wH : Sym2 T → ℝ),
      T = ({0, 3} : Set (Fin 4)) ∧
      IsSPRSolution (pathGraph 4) (fun _ ↦ 1) T H wH 1 := by
  let T : Set (Fin 4) := {0, 3}
  let H : SimpleGraph T := ⊤
  let wH : Sym2 T → ℝ := fun _ ↦ 3
  refine ⟨T, H, wH, rfl, ?_⟩
  have hminor : SimpleGraph.IsMinor H (pathGraph 4) := by
    rw [SimpleGraph.isMinor_iff]
    let B : T → Set (Fin 4) := fun t ↦ if t.val = 0 then {0, 1} else {2, 3}
    refine ⟨B, (SimpleGraph.isMinorModel_iff H (pathGraph 4) B).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro t
      by_cases h0 : t.val = 0
      · exact ⟨0, by simp [B, h0]⟩
      · exact ⟨2, by simp [B, h0]⟩
    · intro t
      by_cases h0 : t.val = 0
      · have hB : B t = {0, 1} := by simp [B, h0]
        rw [hB]
        refine ⟨fun a b ↦ ?_⟩
        rcases a with ⟨a, ha⟩
        rcases b with ⟨b, hb⟩
        have hadj01 : ((pathGraph 4).induce ({0, 1} : Set (Fin 4))).Adj
            ⟨0, by simp⟩ ⟨1, by simp⟩ := by simp [pathGraph_adj]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Reachable.refl _
        · exact hadj01.reachable
        · exact hadj01.symm.reachable
        · exact Reachable.refl _
      · have hB : B t = {2, 3} := by simp [B, h0]
        rw [hB]
        refine ⟨fun a b ↦ ?_⟩
        rcases a with ⟨a, ha⟩
        rcases b with ⟨b, hb⟩
        have hadj23 : ((pathGraph 4).induce ({2, 3} : Set (Fin 4))).Adj
            ⟨2, by simp⟩ ⟨3, by simp⟩ := by simp [pathGraph_adj]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Reachable.refl _
        · exact hadj23.reachable
        · exact hadj23.symm.reachable
        · exact Reachable.refl _
    · intro t₁ t₂ hne
      rcases t₁ with ⟨x, hx⟩
      rcases t₂ with ⟨y, hy⟩
      have hxy : x ≠ y := fun h ↦ hne (Subtype.ext h)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · simp [B]
      · simp [B]
      · exact absurd rfl hxy
    · intro t₁ t₂ hadj
      rcases t₁ with ⟨x, hx⟩
      rcases t₂ with ⟨y, hy⟩
      have hxy : x ≠ y := fun h ↦ hadj (Subtype.ext h)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨1, by simp [B], 2, by simp [B], by simp [pathGraph_adj]⟩
      · exact ⟨2, by simp [B], 1, by simp [B], by simp [pathGraph_adj]⟩
      · exact absurd rfl hxy
  have hdist03 : SimpleGraph.vertexDist (pathGraph 4) (fun _ ↦ 1) 0 3 = 3 := by
    let p03 : (pathGraph 4).Walk 0 3 :=
      Walk.cons (v := (1 : Fin 4)) (by simp [pathGraph_adj])
        (Walk.cons (v := (2 : Fin 4)) (by simp [pathGraph_adj])
          (Walk.cons (v := (3 : Fin 4)) (by simp [pathGraph_adj]) Walk.nil))
    have hle : SimpleGraph.vertexDist (pathGraph 4) (fun _ ↦ 1) 0 3 ≤ 3 := by
      have hlen : SimpleGraph.walkLength (fun _ : Sym2 (Fin 4) ↦ (1 : ℝ)) p03 = 3 := by
        simp [p03, SimpleGraph.walkLength]
        norm_num
      exact (SimpleGraph.vertexDist_le (fun _ _ _ ↦ by norm_num) p03).trans_eq hlen
    have hge : 3 ≤ SimpleGraph.vertexDist (pathGraph 4) (fun _ ↦ 1) 0 3 := by
      have hr03 : (pathGraph 4).Reachable 0 3 := ⟨p03⟩
      obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
        (w := fun _ : Sym2 (Fin 4) ↦ (1 : ℝ)) (fun _ _ _ ↦ by norm_num) hr03
      rw [← hp, walkLength_const_one]
      have hstep : ∀ {a b : Fin 4} (q : (pathGraph 4).Walk a b),
          (b.val : ℤ) - (a.val : ℤ) ≤ (q.length : ℤ) := by
        intro a b q
        induction q with
        | nil => simp
        | cons hadj r ih =>
          rw [Walk.length_cons]
          have hdiff := pathGraph_adj.mp hadj
          omega
      have h3 : (3 : ℤ) ≤ (p.length : ℤ) := by simpa using hstep p
      exact_mod_cast h3
    exact le_antisymm hle hge
  have hHdist : ∀ t t' : T, t ≠ t' → SimpleGraph.vertexDist H wH t t' = 3 := by
    intro t t' hne
    have hle : SimpleGraph.vertexDist H wH t t' ≤ 3 :=
      SimpleGraph.vertexDist_adj_le (fun _ _ _ ↦ by norm_num) hne
    have hge : 3 ≤ SimpleGraph.vertexDist H wH t t' := by
      have hr : H.Reachable t t' := (show H.Adj t t' from hne).reachable
      obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
        (w := wH) (fun _ _ _ ↦ by norm_num) hr
      rw [← hp]
      cases p with
      | nil => exact absurd rfl hne
      | cons hadj q =>
        rw [SimpleGraph.walkLength_cons]
        have hq := SimpleGraph.walkLength_nonneg wH (fun _ _ _ ↦ by norm_num) q
        simp only [wH]
        linarith
    exact le_antisymm hle hge
  refine ⟨hminor, fun _ _ _ ↦ by norm_num, le_rfl, ?_, ?_, ?_⟩
  · intro t t' _
    by_cases h : t = t'
    · subst h; exact Reachable.refl _
    · exact (show H.Adj t t' from h).reachable
  · intro t t' _
    by_cases h : t = t'
    · subst h
      rw [SimpleGraph.vertexDist_self (fun _ _ _ ↦ by norm_num),
        SimpleGraph.vertexDist_self (fun _ _ _ ↦ by norm_num)]
    · rw [hHdist t t' h]
      rcases t with ⟨x, hx⟩
      rcases t' with ⟨y, hy⟩
      have hxy : x ≠ y := fun he ↦ h (Subtype.ext he)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rw [hdist03]
      · rw [SimpleGraph.vertexDist_comm, hdist03]
      · exact absurd rfl hxy
  · intro t t' _
    rw [one_mul]
    by_cases h : t = t'
    · subst h
      rw [SimpleGraph.vertexDist_self (fun _ _ _ ↦ by norm_num),
        SimpleGraph.vertexDist_self (fun _ _ _ ↦ by norm_num)]
    · rw [hHdist t t' h]
      rcases t with ⟨x, hx⟩
      rcases t' with ⟨y, hy⟩
      have hxy : x ≠ y := fun he ↦ h (Subtype.ext he)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rw [hdist03]
      · rw [SimpleGraph.vertexDist_comm, hdist03]
      · exact absurd rfl hxy

end Witnesses

end Papers.arxiv_2310_07862
