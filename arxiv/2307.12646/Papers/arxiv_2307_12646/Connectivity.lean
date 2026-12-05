module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.Defs
public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# $k = 2$ Menger characterizations on multigraphs

Self-contained $k = 2$ Menger characterizations on Mathlib multigraphs (`Graph α β`) and
TauCeti walks (`Graph.Walk`), supporting Sections 1 and 3 of `arXiv:2307.12646`.

## Main results

* `hasTwoInternallyDisjointPaths_of_path_ge_two`: $k = 2$ vertex-Menger along a simple path of
  length `≥ 2`.
* `hasTwoEdgeDisjointPaths_iff_no_bridge`: $k = 2$ edge-Menger for `s ≠ t`.
* `support_takeUntil_eq_take`, `support_dropUntil_eq_drop`, `edges_dropUntil_eq_drop`: exact
  prefix/suffix support and edge formulas for `Graph.Walk.takeUntil` and `dropUntil`.
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk

variable {α β : Type*}

/-! ### Basic walk indexing and subpath utilities -/

/-- A walk between distinct vertices has length at least `1`. -/
theorem walk_length_pos_of_ne {G : Graph α β} {x y : α} (p : G.Walk x y) (hne : x ≠ y) :
    1 ≤ p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ _ => simp

/-- Length of `p.support` is `p.length + 1`. -/
theorem length_support_eq {G : Graph α β} {x y : α} (p : G.Walk x y) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

/-- Start of `p` is index `0` of `p.support`. -/
theorem getElem_support_zero {G : Graph α β} {x y : α} (p : G.Walk x y) :
    p.support[0]'(by rw [length_support_eq]; omega) = x := by
  cases p <;> simp

/-- Endpoint of `p` is index `p.length` of `p.support`. -/
theorem getElem_support_length {G : Graph α β} {x y : α} (p : G.Walk x y) :
    p.support[p.length]'(by rw [length_support_eq]; omega) = y := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simpa using ih

/-- Consecutive vertices in `p.support` are linked by the corresponding edge in `p.edges`. -/
theorem isLink_getElem_edges {G : Graph α β} {x y : α} (p : G.Walk x y) {k : ℕ}
    (hk : k < p.length) :
    G.IsLink (p.edges[k]'(by simp [hk]))
      (p.support[k]'(by rw [length_support_eq]; omega))
      (p.support[k + 1]'(by rw [length_support_eq]; omega)) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons e he p ih =>
    cases k with
    | zero => simpa [getElem_support_zero] using he
    | succ k' =>
      simpa only [edges_cons, support_cons, List.getElem_cons_succ] using ih (by simpa using hk)

/-- A simple path's start vertex does not lie in the tail of its support. -/
theorem start_not_mem_tail_support {G : Graph α β} {x y : α} {p : G.Walk x y} (hp : p.IsPath) :
    x ∉ p.support.tail := by
  have hnod := hp.support_nodup
  cases h : p.support with
  | nil => exact absurd h (Walk.support_ne_nil p)
  | cons hd tl =>
    have hhd : hd = x := by
      have := p.head_support
      simp only [h, List.head_cons] at this
      exact this
    rw [h, hhd, List.nodup_cons] at hnod
    simpa [List.tail_cons] using hnod.1

/-- Dual of `IsPath.exists_initialSegment_to_set`: a path starting in `S` has a final segment
starting at a vertex `w ∈ S` whose internal vertices lie outside `S`. -/
theorem exists_finalSegment_from_set {G : Graph α β} {x y : α} {p : G.Walk x y}
    (hp : p.IsPath) {S : Set α} (hx : x ∈ S) :
    ∃ (w : α) (r : G.Walk w y), r.IsPath ∧ w ∈ S ∧
      (∀ z ∈ r.support, z ≠ w → z ≠ y → z ∉ S) ∧
      r.support ⊆ p.support ∧ r.edges ⊆ p.edges := by
  have hrev : p.reverse.IsPath := (isPath_reverse p).2 hp
  obtain ⟨w, q, hq, hwS, hinter, hsup, hedg⟩ := hrev.exists_initialSegment_to_set (S := S) hx
  refine ⟨w, q.reverse, (isPath_reverse q).2 hq, hwS, ?_, ?_, ?_⟩
  · intro z hz hzw hzy
    rw [support_reverse, List.mem_reverse] at hz
    exact hinter z hz hzy hzw
  · intro z hz
    rw [support_reverse, List.mem_reverse] at hz
    have := hsup hz
    rwa [support_reverse, List.mem_reverse] at this
  · intro e he
    rw [edges_reverse, List.mem_reverse] at he
    have := hedg he
    rwa [edges_reverse, List.mem_reverse] at this

/-- Two simple `st`-paths that are internally vertex-disjoint are automatically edge-disjoint
whenever at least one of them has length `≥ 2`. -/
theorem edges_disjoint_of_internallyDisjoint_of_length_ge_two {G : Graph α β} {s t : α}
    {p q : G.Walk s t} (hp : p.IsPath) (hq : q.IsPath) (hid : p.InternallyDisjoint q)
    (hlen : 2 ≤ p.length ∨ 2 ≤ q.length) : p.edges.Disjoint q.edges := by
  intro e hep heq
  obtain ⟨u, v, huv, -, -, -⟩ := mem_edges_iff_exists_append.1 hep
  have hu_p : u ∈ p.support := p.mem_support_of_isLink_of_mem_edges huv hep
  have hv_p : v ∈ p.support := p.mem_support_of_isLink_of_mem_edges huv.symm hep
  have hu_q : u ∈ q.support := q.mem_support_of_isLink_of_mem_edges huv heq
  have hv_q : v ∈ q.support := q.mem_support_of_isLink_of_mem_edges huv.symm heq
  have huv_ne : u ≠ v := by
    rintro rfl
    exact hp.not_isLoopAt_of_mem_edges hep u huv
  rw [internallyDisjoint_def] at hid
  have hst : G.IsLink e s t := by
    rcases hid u hu_p hu_q with rfl | rfl <;> rcases hid v hv_p hv_q with rfl | rfl
    · exact (huv_ne rfl).elim
    · exact huv
    · exact huv.symm
    · exact (huv_ne rfl).elim
  rcases hlen with hp2 | hq2
  · have := hp.eq_toWalk_of_isLink_mem_edges hst hep
    rw [this] at hp2
    simp at hp2
  · have := hq.eq_toWalk_of_isLink_mem_edges hst heq
    rw [this] at hq2
    simp at hq2

/-- In a simple path `p`, the prefix `p.takeUntil a` and suffix `p.dropUntil a` meet only at `a`. -/
theorem support_takeUntil_dropUntil_disjoint {G : Graph α β} [DecidableEq α]
    {x y a : α} {p : G.Walk x y} (hp : p.IsPath) (ha : a ∈ p.support) :
    ∀ z ∈ (p.takeUntil a ha).support, z ∈ (p.dropUntil a ha).support → z = a := by
  intro z h1 h2
  have hsup := congrArg Walk.support (p.takeUntil_append_dropUntil ha)
  rw [support_append] at hsup
  have hnodup : ((p.takeUntil a ha).support ++ (p.dropUntil a ha).support.tail).Nodup := by
    rw [hsup]
    exact hp.support_nodup
  rw [List.nodup_append] at hnodup
  cases hq : (p.dropUntil a ha).support with
  | nil => exact absurd hq (Walk.support_ne_nil _)
  | cons hd tl =>
    have hhd : hd = a := by
      have := (p.dropUntil a ha).head_support
      simp only [hq, List.head_cons] at this
      exact this
    rw [hq, hhd] at h2
    rcases List.mem_cons.1 h2 with rfl | hmem
    · rfl
    · exfalso
      have htail : z ∈ (p.dropUntil a ha).support.tail := by simpa [hq] using hmem
      exact hnodup.2.2 z h1 z htail rfl

/-- Helper unpacking a `succ` vertex index in a `Walk.cons` path. -/
private theorem walk_cons_getElem_succ_aux {G : Graph α β}
    {x z y u : α} {e : β} {he : G.IsLink e x z} {p : G.Walk z y}
    (hp : p.IsPath ∧ x ∉ p.support) {k' : ℕ}
    (hk : k' + 1 < (Walk.cons e he p).support.length)
    (hu : (Walk.cons e he p).support[k' + 1]'hk = u) :
    ∃ (hk' : k' < p.support.length),
      p.support[k']'hk' = u ∧ u ∈ p.support ∧ x ≠ u := by
  have hk' : k' < p.support.length := by simpa [support_cons] using hk
  have hu' : p.support[k']'hk' = u := by
    simpa only [support_cons, List.getElem_cons_succ] using hu
  have hmem' : u ∈ p.support := hu' ▸ List.getElem_mem hk'
  have hne : x ≠ u := fun heq => hp.2 (heq ▸ hmem')
  exact ⟨hk', hu', hmem', hne⟩

/-- In a simple path `p`, if `u = p.support[i]` then `(p.takeUntil u _).support =
p.support.take (i + 1)`. -/
theorem support_takeUntil_of_getElem {G : Graph α β} [DecidableEq α]
    {x y u : α} {p : G.Walk x y} (hp : p.IsPath) {k : ℕ} (hk : k < p.support.length)
    (hu : p.support[k]'hk = u) (hmem : u ∈ p.support) :
    (p.takeUntil u hmem).support = p.support.take (k + 1) := by
  induction p generalizing k with
  | @nil x' =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hux : x' = u := by simpa only [support_nil, List.getElem_cons_zero] using hu
    subst hux
    simp only [takeUntil_first, support_nil, List.take_succ_cons, List.take_nil]
  | @cons x z y e he p ih =>
    rw [isPath_cons] at hp
    cases k with
    | zero =>
      have hux : x = u := by simpa only [support_cons, List.getElem_cons_zero] using hu
      subst hux
      simp only [takeUntil_first, support_nil, support_cons, List.take_succ_cons, List.take_zero]
    | succ k' =>
      obtain ⟨hk', hu', hmem', hne⟩ := walk_cons_getElem_succ_aux hp hk hu
      rw [takeUntil_cons_of_ne e he p hne hmem, support_cons, ih hp.1 hk' hu' hmem', support_cons,
        List.take_succ_cons]

/-- `takeUntil` at vertex index `k` of a simple path has support `p.support.take (k + 1)`. -/
theorem support_takeUntil_eq_take {G : Graph α β} [DecidableEq α]
    {x y : α} {p : G.Walk x y} (hp : p.IsPath) {k : ℕ} (hk : k < p.support.length) :
    (p.takeUntil (p.support[k]'hk) (List.getElem_mem hk)).support = p.support.take (k + 1) :=
  support_takeUntil_of_getElem hp hk rfl (List.getElem_mem hk)

/-- In a simple path `p`, if `u = p.support[k]` then `(p.dropUntil u _).support =
p.support.drop k`. -/
theorem support_dropUntil_of_getElem {G : Graph α β} [DecidableEq α]
    {x y u : α} {p : G.Walk x y} (hp : p.IsPath) {k : ℕ} (hk : k < p.support.length)
    (hu : p.support[k]'hk = u) (hmem : u ∈ p.support) :
    (p.dropUntil u hmem).support = p.support.drop k := by
  induction p generalizing k with
  | @nil x' =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hux : x' = u := by simpa only [support_nil, List.getElem_cons_zero] using hu
    subst hux
    simp only [dropUntil_first, support_nil, List.drop_zero]
  | @cons x z y e he p ih =>
    rw [isPath_cons] at hp
    cases k with
    | zero =>
      have hux : x = u := by simpa only [support_cons, List.getElem_cons_zero] using hu
      subst hux
      simp only [dropUntil_first, List.drop_zero]
    | succ k' =>
      obtain ⟨hk', hu', hmem', hne⟩ := walk_cons_getElem_succ_aux hp hk hu
      rw [dropUntil_cons_of_ne e he p hne hmem, ih hp.1 hk' hu' hmem', support_cons,
        List.drop_succ_cons]

/-- `dropUntil` at vertex index `k` of a simple path has support `p.support.drop k`. -/
theorem support_dropUntil_eq_drop {G : Graph α β} [DecidableEq α]
    {x y : α} {p : G.Walk x y} (hp : p.IsPath) {k : ℕ} (hk : k < p.support.length) :
    (p.dropUntil (p.support[k]'hk) (List.getElem_mem hk)).support = p.support.drop k :=
  support_dropUntil_of_getElem hp hk rfl (List.getElem_mem hk)

/-- In a simple path `p`, if `u = p.support[k]` then `(p.dropUntil u _).edges =
p.edges.drop k`. -/
theorem edges_dropUntil_of_getElem {G : Graph α β} [DecidableEq α]
    {x y u : α} {p : G.Walk x y} (hp : p.IsPath) {k : ℕ} (hk : k < p.support.length)
    (hu : p.support[k]'hk = u) (hmem : u ∈ p.support) :
    (p.dropUntil u hmem).edges = p.edges.drop k := by
  induction p generalizing k with
  | @nil x' =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hux : x' = u := by simpa only [support_nil, List.getElem_cons_zero] using hu
    subst hux
    simp only [dropUntil_first, edges_nil, List.drop_zero]
  | @cons x z y e he p ih =>
    rw [isPath_cons] at hp
    cases k with
    | zero =>
      have hux : x = u := by simpa only [support_cons, List.getElem_cons_zero] using hu
      subst hux
      simp only [dropUntil_first, List.drop_zero]
    | succ k' =>
      obtain ⟨hk', hu', hmem', hne⟩ := walk_cons_getElem_succ_aux hp hk hu
      rw [dropUntil_cons_of_ne e he p hne hmem, ih hp.1 hk' hu' hmem', edges_cons,
        List.drop_succ_cons]

/-- `dropUntil` at vertex index `k` of a simple path has edges `p.edges.drop k`. -/
theorem edges_dropUntil_eq_drop {G : Graph α β} [DecidableEq α]
    {x y : α} {p : G.Walk x y} (hp : p.IsPath) {k : ℕ} (hk : k < p.support.length) :
    (p.dropUntil (p.support[k]'hk) (List.getElem_mem hk)).edges = p.edges.drop k :=
  edges_dropUntil_of_getElem hp hk rfl (List.getElem_mem hk)

/-- Transport a walk's right endpoint along a propositional equality. -/
private def walkCastEnd {G : Graph α β} {x y y' : α} (h : y = y') (p : G.Walk x y) : G.Walk x y' :=
  h ▸ p

private theorem walkCastEnd_support {G : Graph α β} {x y y' : α} (h : y = y') (p : G.Walk x y) :
    (walkCastEnd h p).support = p.support := by
  subst h; rfl

private theorem walkCastEnd_edges {G : Graph α β} {x y y' : α} (h : y = y') (p : G.Walk x y) :
    (walkCastEnd h p).edges = p.edges := by
  subst h; rfl

private theorem walkCastEnd_isPath {G : Graph α β} {x y y' : α} (h : y = y') {p : G.Walk x y}
    (hp : p.IsPath) : (walkCastEnd h p).IsPath := by
  subst h; exact hp

/-! ### Subpath `pathSegment` of a simple path -/

/-- Subpath of a simple path `P` from index `a` to index `b` (`a ≤ b ≤ P.length`). -/
private def pathSegment {G : Graph α β} [DecidableEq α] {s t : α}
    (P : G.Walk s t) (hP : P.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) :
    G.Walk (P.support[a]'(by rw [length_support_eq]; omega))
      (P.support[b]'(by rw [length_support_eq]; omega)) :=
  have ha : a < P.support.length := by rw [length_support_eq]; omega
  have hb_lt : b < P.support.length := by rw [length_support_eq]; omega
  have hmem : P.support[b]'hb_lt ∈
      (P.dropUntil (P.support[a]'ha) (List.getElem_mem ha)).support := by
    rw [support_dropUntil_eq_drop hP ha]
    have hidx : b - a < (P.support.drop a).length := by rw [List.length_drop]; omega
    have heq : (P.support.drop a)[b - a]'hidx = P.support[b]'hb_lt := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← heq]
    exact List.getElem_mem hidx
  (P.dropUntil (P.support[a]'ha) (List.getElem_mem ha)).takeUntil (P.support[b]'hb_lt) hmem

private theorem pathSegment_isPath {G : Graph α β} [DecidableEq α] {s t : α}
    (P : G.Walk s t) (hP : P.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) :
    (pathSegment P hP hab hb).IsPath :=
  (hP.dropUntil _).takeUntil _

private theorem support_pathSegment_eq {G : Graph α β} [DecidableEq α] {s t : α}
    (P : G.Walk s t) (hP : P.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) :
    (pathSegment P hP hab hb).support = (P.support.drop a).take (b - a + 1) := by
  have ha : a < P.support.length := by rw [length_support_eq]; omega
  have hb_lt : b < P.support.length := by rw [length_support_eq]; omega
  have hdrop := support_dropUntil_eq_drop hP ha
  have hidx : b - a < (P.dropUntil (P.support[a]'ha) (List.getElem_mem ha)).support.length := by
    rw [hdrop, List.length_drop]; omega
  have hget : (P.dropUntil (P.support[a]'ha) (List.getElem_mem ha)).support[b - a]'hidx =
      P.support[b]'hb_lt := by
    have hidx' : b - a < (P.support.drop a).length := by rw [List.length_drop]; omega
    have h1 : (P.dropUntil (P.support[a]'ha) (List.getElem_mem ha)).support[b - a]'hidx =
        (P.support.drop a)[b - a]'hidx' := by
      simp only [hdrop]
    rw [h1, List.getElem_drop]
    congr 1; omega
  unfold pathSegment
  rw [support_takeUntil_of_getElem (hP.dropUntil _) hidx hget, hdrop]

private theorem support_pathSegment {G : Graph α β} [DecidableEq α] {s t : α}
    (P : G.Walk s t) (hP : P.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) :
    ∀ z ∈ (pathSegment P hP hab hb).support,
      ∃ i, a ≤ i ∧ i ≤ b ∧ ∃ hi : i < P.support.length, P.support[i]'hi = z := by
  intro z hz
  rw [support_pathSegment_eq P hP hab hb] at hz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  rw [List.length_take, List.length_drop] at hj
  have hja : a + j < P.support.length := by omega
  refine ⟨a + j, by omega, by omega, hja, ?_⟩
  simp [List.getElem_take, List.getElem_drop]

private theorem length_pathSegment {G : Graph α β} [DecidableEq α] {s t : α}
    (P : G.Walk s t) (hP : P.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) :
    (pathSegment P hP hab hb).length = b - a := by
  have h1 := length_support_eq (pathSegment P hP hab hb)
  rw [support_pathSegment_eq P hP hab hb, List.length_take, List.length_drop] at h1
  have hP_len := length_support_eq P
  omega

private theorem edges_pathSegment_subset {G : Graph α β} [DecidableEq α] {s t : α}
    (P : G.Walk s t) (hP : P.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) :
    (pathSegment P hP hab hb).edges ⊆ P.edges.drop a := by
  have ha : a < P.support.length := by rw [length_support_eq]; omega
  intro e he
  have h1 := Walk.edges_takeUntil_subset_edges _ _ he
  rwa [edges_dropUntil_eq_drop hP ha] at h1

/-! ### $k = 2$ Vertex-Menger along a path of length `≥ 2` -/

/-- Forward direction of $k = 2$ vertex-Menger: if `G` contains two internally disjoint
`st`-paths and `s ∈ V(G)`, then deleting any vertex `z ∉ {s, t}` leaves `s` and `t` reachable. -/
theorem HasTwoInternallyDisjointPaths.reachable_deleteVerts {G : Graph α β} {s t : α}
    (hs : s ∈ G.vertexSet) (h : HasTwoInternallyDisjointPaths G s t) {z : α}
    (hzs : z ≠ s) (hzt : z ≠ t) : (G.deleteVerts {z}).Reachable s t := by
  obtain ⟨p, q, -, -, -, hid⟩ := hasTwoInternallyDisjointPaths_iff.1 h
  rw [reachable_deleteVerts_iff_exists_walk]
  by_cases hzp : z ∈ p.support
  · refine ⟨q, hs, fun w hw hmem => ?_⟩
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem] at hw
    rw [internallyDisjoint_def] at hid
    rcases hid z hzp hw with rfl | rfl
    · exact hzs rfl
    · exact hzt rfl
  · refine ⟨p, hs, fun w hw hmem => ?_⟩
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem] at hw
    exact hzp hw

/-- Reverse direction of $k = 2$ vertex-Menger: if `G` has a simple `st`-path `P` of length `≥ 2`
and deleting any internal vertex of `P` leaves `s` and `t` reachable, then `G` contains two
internally disjoint (and edge-disjoint) `st`-paths. -/
theorem hasTwoInternallyDisjointPaths_of_path_ge_two {G : Graph α β} {s t : α}
    (P : G.Walk s t) (hP : P.IsPath) (hlen : 2 ≤ P.length)
    (hcut : ∀ z ∈ P.support, z ≠ s → z ≠ t → (G.deleteVerts {z}).Reachable s t) :
    HasTwoInternallyDisjointPaths G s t := by
  classical
  let n := P.length
  let v : (k : ℕ) → k ≤ n → α := fun k hk => P.support[k]'(by rw [length_support_eq]; omega)
  have hv0 : v 0 (Nat.zero_le n) = s := getElem_support_zero P
  have hvn : v n le_rfl = t := getElem_support_length P
  have hv_inj : ∀ {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n), v i hi = v j hj → i = j := by
    intro i j hi hj heq
    have hi' : i < P.support.length := by rw [length_support_eq]; omega
    have hj' : j < P.support.length := by rw [length_support_eq]; omega
    exact congrArg Fin.val
      ((List.nodup_iff_injective_getElem.1 hP.support_nodup) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq)
  let J : (b : ℕ) → 1 ≤ b → b < n → Prop := fun b hb1 hbn =>
    ∃ (A : G.Walk s (v b hbn.le)) (B : G.Walk s (v (b - 1) (by omega))),
      A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ B.support → z = s) ∧
      (∀ k (hk : k ≤ n), b < k → v k hk ∉ A.support ∧ v k hk ∉ B.support)
  have hstep : ∀ (b : ℕ) (hb1 : 1 ≤ b) (hbn : b < n), J b hb1 hbn →
      HasTwoInternallyDisjointPaths G s t ∨
        ∃ (b' : ℕ) (hb' : b < b') (hb'n : b' < n), J b' (by omega) hb'n := by
    intro b hb1 hbn ⟨A, B, hA, hB, hAB, havoid⟩
    have hvb_ne_s : v b hbn.le ≠ s := fun h => by
      have := hv_inj hbn.le (Nat.zero_le n) (h.trans hv0.symm); omega
    have hvb_ne_t : v b hbn.le ≠ t := fun h => by
      have := hv_inj hbn.le le_rfl (h.trans hvn.symm); omega
    have hreach := hcut (v b hbn.le) (List.getElem_mem _) hvb_ne_s hvb_ne_t
    rw [reachable_deleteVerts_iff_exists_walk] at hreach
    obtain ⟨Q0, -, hQ0_avoid⟩ := hreach
    let Q := Q0.bypass
    have hQ : Q.IsPath := Q0.bypass_isPath
    have hQ_avoid : v b hbn.le ∉ Q.support := fun hmem =>
      hQ0_avoid (v b hbn.le) (Q0.support_bypass_subset_support hmem) rfl
    let Sright : Set α := {z | ∃ (k : ℕ) (hk : k ≤ n), b < k ∧ v k hk = z}
    let Sleft : Set α := {z | z ∈ A.support ∨ z ∈ B.support}
    have ht_right : t ∈ Sright := ⟨n, le_rfl, hbn, hvn⟩
    obtain ⟨u, Q1, hQ1, hu_right, hQ1_inter, hQ1_sup, -⟩ :=
      hQ.exists_initialSegment_to_set (S := Sright) ht_right
    obtain ⟨b', hb'n_le, hbb', rfl⟩ := hu_right
    have hs_left : s ∈ Sleft := Or.inl A.start_mem_support
    obtain ⟨w, R, hR, hw_left, hR_inter, hR_sup, -⟩ :=
      exists_finalSegment_from_set hQ1 (S := Sleft) hs_left
    have hvb'_not_left : v b' hb'n_le ∉ Sleft := by
      rintro (hmem | hmem)
      · exact (havoid b' hb'n_le hbb').1 hmem
      · exact (havoid b' hb'n_le hbb').2 hmem
    have hR_avoid_vb : v b hbn.le ∉ R.support := fun hmem =>
      hQ_avoid (hQ1_sup (hR_sup hmem))
    have hw_ne_vb : w ≠ v b hbn.le := fun heq => hR_avoid_vb (heq ▸ R.start_mem_support)
    have hR_not_left : ∀ z ∈ R.support, z ≠ w → z ∉ Sleft := by
      intro z hz hzw
      by_cases hzu : z = v b' hb'n_le
      · exact hzu ▸ hvb'_not_left
      · exact hR_inter z hz hzw hzu
    have hR_not_right : ∀ z ∈ R.support, z ≠ v b' hb'n_le → z ∉ Sright := by
      intro z hz hzu
      by_cases hzs : z = s
      · rintro ⟨k, hk, hbk, hvk⟩
        have := hv_inj hk (Nat.zero_le n) (hvk.trans (hzs.trans hv0.symm)); omega
      · exact hQ1_inter z (hR_sup hz) hzs hzu
    have hseg_tail : ∀ (a c : ℕ) (hac : a ≤ c) (hc : c ≤ n), b ≤ a → c < b' →
        ∀ z ∈ (pathSegment P hP hac hc).support, z ∉ R.support := by
      intro a c hac hc hba hcb' z hz hzr
      obtain ⟨i, hai, hic, hi_lt, rfl⟩ := support_pathSegment P hP hac hc z hz
      have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
      by_cases hib : i = b
      · exact hR_avoid_vb (by simpa [v, hib] using hzr)
      · have hne : v i hi_le ≠ v b' hb'n_le := fun h => by
          have := hv_inj hi_le hb'n_le h; omega
        exact hR_not_right (v i hi_le) hzr hne ⟨i, hi_le, by omega, rfl⟩
    have hseg_A : ∀ (a c : ℕ) (hac : a ≤ c) (hc : c ≤ n), b ≤ a →
        ∀ z ∈ (pathSegment P hP hac hc).support, z ∈ A.support → z = v b hbn.le := by
      intro a c hac hc hba z hz hzA
      obtain ⟨i, hai, hic, hi_lt, rfl⟩ := support_pathSegment P hP hac hc z hz
      have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
      by_cases hib : i = b
      · simp [v, hib]
      · exact ((havoid i hi_le (by omega)).1 hzA).elim
    have hseg_B : ∀ (a c : ℕ) (hac : a ≤ c) (hc : c ≤ n), b ≤ a →
        ∀ z ∈ (pathSegment P hP hac hc).support, z ∉ B.support := by
      intro a c hac hc hba z hz hzB
      obtain ⟨i, hai, hic, hi_lt, rfl⟩ := support_pathSegment P hP hac hc z hz
      have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
      by_cases hib : i = b
      · have hzB' : v b hbn.le ∈ B.support := by simpa [v, hib] using hzB
        exact hvb_ne_s (hAB (v b hbn.le) A.end_mem_support hzB')
      · exact (havoid i hi_le (by omega)).2 hzB
    by_cases hwB : w ∈ B.support
    · let A' : G.Walk s (v b' hb'n_le) := (B.takeUntil w hwB).append R
      have hA' : A'.IsPath := by
        rw [isPath_append]
        refine ⟨hB.takeUntil hwB, hR, fun z hz1 hz2 => ?_⟩
        have hzR : z ∈ R.support := List.mem_of_mem_tail hz2
        have hzw : z ≠ w := fun h => start_not_mem_tail_support hR (h ▸ hz2)
        exact hR_not_left z hzR hzw (Or.inr (B.support_takeUntil_subset_support hwB hz1))
      have hA'_sub : ∀ z ∈ A'.support, z ∈ B.support ∨ z ∈ R.support := by
        intro z hz
        rw [support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · exact Or.inl (B.support_takeUntil_subset_support hwB h1)
        · exact Or.inr (List.mem_of_mem_tail h2)
      by_cases hb'eq : b' = n
      · left
        let seg : G.Walk (v b hbn.le) (v b' hb'n_le) := pathSegment P hP hbb'.le hb'n_le
        let B' : G.Walk s (v b' hb'n_le) := A.append seg
        have hB' : B'.IsPath := by
          rw [isPath_append]
          refine ⟨hA, pathSegment_isPath P hP hbb'.le hb'n_le, fun z hzA hzseg => ?_⟩
          have hz_vb := hseg_A b b' hbb'.le hb'n_le le_rfl z (List.mem_of_mem_tail hzseg) hzA
          rw [hz_vb] at hzseg
          exact start_not_mem_tail_support (pathSegment_isPath P hP hbb'.le hb'n_le) hzseg
        have hB'_len : 2 ≤ B'.length := by
          rw [length_append, length_pathSegment P hP hbb'.le hb'n_le]
          have hA_pos := walk_length_pos_of_ne A hvb_ne_s.symm
          omega
        have hid : A'.InternallyDisjoint B' := by
          rw [internallyDisjoint_def]
          intro z hzA' hzB'
          rw [support_append, List.mem_append] at hzB'
          rcases hA'_sub z hzA' with hzB | hzR
          · rcases hzB' with hzA | hzseg
            · exact Or.inl (hAB z hzA hzB)
            · exact (hseg_B b b' hbb'.le hb'n_le le_rfl z
                (List.mem_of_mem_tail hzseg) hzB).elim
          · rcases hzB' with hzA | hzseg
            · by_cases hzw : z = w
              · exact Or.inl (hAB z hzA (hzw ▸ hwB))
              · exact (hR_not_left z hzR hzw (Or.inl hzA)).elim
            · by_cases hzu : z = v b' hb'n_le
              · exact Or.inr hzu
              · obtain ⟨i, hbi, hib', hi_lt, rfl⟩ :=
                  support_pathSegment P hP hbb'.le hb'n_le z (List.mem_of_mem_tail hzseg)
                have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
                by_cases hib : i = b
                · exact (hR_avoid_vb (by simpa [v, hib] using hzR)).elim
                · exact (hR_not_right (v i hi_le) hzR hzu ⟨i, hi_le, by omega, rfl⟩).elim
        have hed := edges_disjoint_of_internallyDisjoint_of_length_ge_two hA' hB' hid
          (Or.inr hB'_len)
        have hvt : v b' hb'n_le = t := by simp only [v, hb'eq]; exact hvn
        exact hvt ▸ hasTwoInternallyDisjointPaths_iff.2 ⟨A', B', hA', hB', hed, hid⟩
      · right
        have hb'n : b' < n := by omega
        refine ⟨b', hbb', hb'n, ?_⟩
        let seg : G.Walk (v b hbn.le) (v (b' - 1) (by omega)) :=
          pathSegment P hP (by omega) (by omega)
        let B' : G.Walk s (v (b' - 1) (by omega)) := A.append seg
        have hB' : B'.IsPath := by
          rw [isPath_append]
          refine ⟨hA, pathSegment_isPath P hP (by omega) (by omega), fun z hzA hzseg => ?_⟩
          have hz_vb := hseg_A b (b' - 1) (by omega) (by omega) le_rfl z
            (List.mem_of_mem_tail hzseg) hzA
          rw [hz_vb] at hzseg
          exact start_not_mem_tail_support
            (pathSegment_isPath P hP (by omega) (by omega)) hzseg
        refine ⟨A', B', hA', hB', ?_, ?_⟩
        · intro z hzA' hzB'
          rw [support_append, List.mem_append] at hzB'
          rcases hA'_sub z hzA' with hzB | hzR
          · rcases hzB' with hzA | hzseg
            · exact hAB z hzA hzB
            · exact (hseg_B b (b' - 1) (by omega) (by omega) le_rfl z
                (List.mem_of_mem_tail hzseg) hzB).elim
          · rcases hzB' with hzA | hzseg
            · by_cases hzw : z = w
              · exact hAB z hzA (hzw ▸ hwB)
              · exact (hR_not_left z hzR hzw (Or.inl hzA)).elim
            · exact (hseg_tail b (b' - 1) (by omega) (by omega) le_rfl (by omega) z
                (List.mem_of_mem_tail hzseg) hzR).elim
        · intro k hk hkb'
          constructor
          · intro hmem
            rcases hA'_sub (v k hk) hmem with hzB | hzR
            · exact (havoid k hk (by omega)).2 hzB
            · have hne : v k hk ≠ v b' hb'n_le := fun h => by
                have := hv_inj hk hb'n_le h; omega
              exact hR_not_right (v k hk) hzR hne ⟨k, hk, by omega, rfl⟩
          · intro hmem
            rw [support_append, List.mem_append] at hmem
            rcases hmem with hzA | hzseg
            · exact (havoid k hk (by omega)).1 hzA
            · obtain ⟨i, -, hib', hi_lt, heq⟩ :=
                support_pathSegment P hP (by omega) (by omega) (v k hk)
                  (List.mem_of_mem_tail hzseg)
              have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
              have := hv_inj hi_le hk heq
              omega
    · have hwA : w ∈ A.support := hw_left.resolve_right hwB
      let A' : G.Walk s (v b' hb'n_le) := (A.takeUntil w hwA).append R
      have hA' : A'.IsPath := by
        rw [isPath_append]
        refine ⟨hA.takeUntil hwA, hR, fun z hz1 hz2 => ?_⟩
        have hzR : z ∈ R.support := List.mem_of_mem_tail hz2
        have hzw : z ≠ w := fun h => start_not_mem_tail_support hR (h ▸ hz2)
        exact hR_not_left z hzR hzw (Or.inl (A.support_takeUntil_subset_support hwA hz1))
      have hvb_not_Atake : v b hbn.le ∉ (A.takeUntil w hwA).support := fun hmem =>
        hw_ne_vb (support_takeUntil_dropUntil_disjoint hA hwA (v b hbn.le) hmem
          (A.dropUntil w hwA).end_mem_support).symm
      have hA'_sub : ∀ z ∈ A'.support, z ∈ (A.takeUntil w hwA).support ∨ z ∈ R.support := by
        intro z hz
        rw [support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_of_mem_tail h2)
      have hseg_tail_B : ∀ (c : ℕ) (hbc : b ≤ c) (hc : c ≤ n),
          (B.append (pathSegment P hP (a := b - 1) (b := c) (by omega) hc)).IsPath := by
        intro c hbc hc
        rw [isPath_append]
        refine ⟨hB, pathSegment_isPath P hP (by omega) hc, fun z hzB hzseg => ?_⟩
        obtain ⟨i, hbi, hic, hi_lt, rfl⟩ :=
          support_pathSegment P hP (by omega) hc z (List.mem_of_mem_tail hzseg)
        have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
        by_cases hi1 : i = b - 1
        · have hmem' : P.support[b - 1]'(by rw [length_support_eq]; omega) ∈
              (pathSegment P hP (a := b - 1) (b := c) (by omega) hc).support.tail := by
            simpa only [hi1] using hzseg
          exact start_not_mem_tail_support (pathSegment_isPath P hP (by omega) hc) hmem'
        · by_cases hib : i = b
          · exact hvb_ne_s (hAB (v b hbn.le) A.end_mem_support (by simpa [v, hib] using hzB))
          · exact (havoid i hi_le (by omega)).2 hzB
      have hvbm1_not_R : v (b - 1) (by omega) ∉ R.support := fun hmem =>
        hR_not_left _ hmem (fun h => hwB (h ▸ B.end_mem_support)) (Or.inr B.end_mem_support)
      by_cases hb'eq : b' = n
      · left
        let seg := pathSegment P hP (a := b - 1) (b := b') (by omega) hb'n_le
        let B' : G.Walk s (v b' hb'n_le) := B.append seg
        have hB' : B'.IsPath := hseg_tail_B b' hbb'.le hb'n_le
        have hB'_len : 2 ≤ B'.length := by
          rw [length_append, length_pathSegment P hP (by omega) hb'n_le]
          omega
        have hid : A'.InternallyDisjoint B' := by
          rw [internallyDisjoint_def]
          intro z hzA' hzB'
          rw [support_append, List.mem_append] at hzB'
          rcases hA'_sub z hzA' with hzAtake | hzR
          · have hzA : z ∈ A.support := A.support_takeUntil_subset_support hwA hzAtake
            rcases hzB' with hzB | hzseg
            · exact Or.inl (hAB z hzA hzB)
            · obtain ⟨i, hbi, hib', hi_lt, rfl⟩ :=
                support_pathSegment P hP (by omega) hb'n_le z (List.mem_of_mem_tail hzseg)
              have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
              by_cases hi1 : i = b - 1
              · have hBmem : P.support[i]'hi_lt ∈ B.support := by
                  have h := B.end_mem_support
                  simpa only [v, hi1] using h
                exact Or.inl (hAB _ hzA hBmem)
              · by_cases hib : i = b
                · exact (hvb_not_Atake (by simpa [v, hib] using hzAtake)).elim
                · exact ((havoid i hi_le (by omega)).1 hzA).elim
          · rcases hzB' with hzB | hzseg
            · exact (hR_not_left z hzR (fun h => hwB (h ▸ hzB)) (Or.inr hzB)).elim
            · by_cases hzu : z = v b' hb'n_le
              · exact Or.inr hzu
              · obtain ⟨i, hbi, hib', hi_lt, rfl⟩ :=
                  support_pathSegment P hP (by omega) hb'n_le z (List.mem_of_mem_tail hzseg)
                have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
                by_cases hi1 : i = b - 1
                · exact (hvbm1_not_R (by simpa [v, hi1] using hzR)).elim
                · by_cases hib : i = b
                  · exact (hR_avoid_vb (by simpa [v, hib] using hzR)).elim
                  · exact (hR_not_right (v i hi_le) hzR hzu ⟨i, hi_le, by omega, rfl⟩).elim
        have hed := edges_disjoint_of_internallyDisjoint_of_length_ge_two hA' hB' hid
          (Or.inr hB'_len)
        have hvt : v b' hb'n_le = t := by simp only [v, hb'eq]; exact hvn
        exact hvt ▸ hasTwoInternallyDisjointPaths_iff.2 ⟨A', B', hA', hB', hed, hid⟩
      · right
        have hb'n : b' < n := by omega
        refine ⟨b', hbb', hb'n, ?_⟩
        let seg := pathSegment P hP (a := b - 1) (b := b' - 1) (by omega) (by omega)
        let B' : G.Walk s (v (b' - 1) (by omega)) := B.append seg
        have hB' : B'.IsPath := hseg_tail_B (b' - 1) (by omega) (by omega)
        refine ⟨A', B', hA', hB', ?_, ?_⟩
        · intro z hzA' hzB'
          rw [support_append, List.mem_append] at hzB'
          rcases hA'_sub z hzA' with hzAtake | hzR
          · have hzA : z ∈ A.support := A.support_takeUntil_subset_support hwA hzAtake
            rcases hzB' with hzB | hzseg
            · exact hAB z hzA hzB
            · obtain ⟨i, hbi, hib', hi_lt, rfl⟩ :=
                support_pathSegment P hP (by omega) (by omega) z (List.mem_of_mem_tail hzseg)
              have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
              by_cases hi1 : i = b - 1
              · have hBmem : P.support[i]'hi_lt ∈ B.support := by
                  have h := B.end_mem_support
                  simpa only [v, hi1] using h
                exact hAB _ hzA hBmem
              · by_cases hib : i = b
                · exact (hvb_not_Atake (by simpa [v, hib] using hzAtake)).elim
                · exact ((havoid i hi_le (by omega)).1 hzA).elim
          · rcases hzB' with hzB | hzseg
            · exact (hR_not_left z hzR (fun h => hwB (h ▸ hzB)) (Or.inr hzB)).elim
            · obtain ⟨i, hbi, hib', hi_lt, rfl⟩ :=
                support_pathSegment P hP (by omega) (by omega) z (List.mem_of_mem_tail hzseg)
              have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
              by_cases hi1 : i = b - 1
              · exact (hvbm1_not_R (by simpa [v, hi1] using hzR)).elim
              · by_cases hib : i = b
                · exact (hR_avoid_vb (by simpa [v, hib] using hzR)).elim
                · have hne : v i hi_le ≠ v b' hb'n_le := fun h => by
                    have := hv_inj hi_le hb'n_le h; omega
                  exact (hR_not_right (v i hi_le) hzR hne ⟨i, hi_le, by omega, rfl⟩).elim
        · intro k hk hkb'
          constructor
          · intro hmem
            rcases hA'_sub (v k hk) hmem with hzAtake | hzR
            · exact (havoid k hk (by omega)).1 (A.support_takeUntil_subset_support hwA hzAtake)
            · have hne : v k hk ≠ v b' hb'n_le := fun h => by
                have := hv_inj hk hb'n_le h; omega
              exact hR_not_right (v k hk) hzR hne ⟨k, hk, by omega, rfl⟩
          · intro hmem
            rw [support_append, List.mem_append] at hmem
            rcases hmem with hzB | hzseg
            · exact (havoid k hk (by omega)).2 hzB
            · obtain ⟨i, -, hib', hi_lt, heq⟩ :=
                support_pathSegment P hP (by omega) (by omega) (v k hk)
                  (List.mem_of_mem_tail hzseg)
              have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
              have := hv_inj hi_le hk heq
              omega
  have hloop : ∀ d (b : ℕ) (hb1 : 1 ≤ b) (hbn : b < n), n - b ≤ d →
      J b hb1 hbn → HasTwoInternallyDisjointPaths G s t := by
    intro d
    induction d with
    | zero => intro b _ hbn hle _; omega
    | succ d ih =>
      intro b hb1 hbn hle hJb
      rcases hstep b hb1 hbn hJb with hdone | ⟨b', hbb', hb'n, hJb'⟩
      · exact hdone
      · exact ih b' (by omega) hb'n (by omega) hJb'
  have hJ1 : J 1 le_rfl (by omega) := by
    have hlink : G.IsLink (P.edges[0]'(by simp; omega)) s (v 1 (by omega)) := by
      simpa [v, hv0] using isLink_getElem_edges P (k := 0) (by omega)
    let B0 : G.Walk s (v 0 (Nat.zero_le n)) := walkCastEnd hv0.symm .nil
    refine ⟨Walk.cons (P.edges[0]'(by simp; omega)) hlink .nil, B0, ?_, ?_, ?_, ?_⟩
    · rw [isPath_cons]
      refine ⟨by simp, ?_⟩
      simp only [support_nil, List.mem_singleton]
      intro h
      have := hv_inj (Nat.zero_le n) (by omega) (hv0.trans h)
      omega
    · exact walkCastEnd_isPath hv0.symm (by simp)
    · intro z _ hzB
      rw [walkCastEnd_support] at hzB
      simpa using hzB
    · intro k hk hk1
      constructor
      · intro hmem
        simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with heq | heq
        · have := hv_inj hk (Nat.zero_le n) (heq.trans hv0.symm); omega
        · have := hv_inj hk (by omega) heq; omega
      · intro hmem
        rw [walkCastEnd_support] at hmem
        simp only [support_nil, List.mem_singleton] at hmem
        have := hv_inj hk (Nat.zero_le n) (hmem.trans hv0.symm); omega
  exact hloop n 1 le_rfl (by omega) (by omega) hJ1

/-! ### $k = 2$ Edge-Menger on multigraphs -/

/-- Forward direction of $k = 2$ edge-Menger: if `G` has two edge-disjoint `st`-paths and
`s ∈ V(G)`, then deleting any single edge `e` leaves `s` and `t` reachable. -/
theorem HasTwoEdgeDisjointPaths.reachable_deleteEdges {G : Graph α β} {s t : α}
    (hs : s ∈ G.vertexSet) (h : HasTwoEdgeDisjointPaths G s t) (e : β) :
    (G.deleteEdges {e}).Reachable s t := by
  obtain ⟨p, q, -, -, hed⟩ := hasTwoEdgeDisjointPaths_iff.1 h
  rw [reachable_deleteEdges_iff_exists_walk]
  by_cases hep : e ∈ p.edges
  · refine ⟨hs, q, fun f hf hmem => ?_⟩
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    exact hed hep hf
  · refine ⟨hs, p, fun f hf hmem => ?_⟩
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    exact hep hf

/-- Characterization of two edge-disjoint `st`-paths ($k = 2$ edge-Menger) in any multigraph
`G`: for `s ≠ t`, `G` contains two edge-disjoint `st`-paths iff `s` reaches `t` after deleting
any single edge. -/
theorem hasTwoEdgeDisjointPaths_iff_no_bridge {G : Graph α β} {s t : α} (hst : s ≠ t) :
    HasTwoEdgeDisjointPaths G s t ↔
      G.Reachable s t ∧ ∀ e : β, (G.deleteEdges {e}).Reachable s t := by
  classical
  constructor
  · intro h
    obtain ⟨p, -, -, -, -⟩ := hasTwoEdgeDisjointPaths_iff.1 h
    have hs : s ∈ G.vertexSet := by
      cases p with
      | nil => exact (hst rfl).elim
      | cons _ he _ => exact he.left_mem
    exact ⟨p.reachable hs, fun e => h.reachable_deleteEdges hs e⟩
  · rintro ⟨hreach, hnobridge⟩
    obtain ⟨P, hP⟩ := hreach.exists_isPath
    let n := P.length
    have hn_pos : 1 ≤ n := walk_length_pos_of_ne P hst
    let v : (k : ℕ) → k ≤ n → α := fun k hk => P.support[k]'(by rw [length_support_eq]; omega)
    have hv0 : v 0 (Nat.zero_le n) = s := getElem_support_zero P
    have hvn : v n le_rfl = t := getElem_support_length P
    have hv_inj : ∀ {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n), v i hi = v j hj → i = j := by
      intro i j hi hj heq
      have hi' : i < P.support.length := by rw [length_support_eq]; omega
      have hj' : j < P.support.length := by rw [length_support_eq]; omega
      exact congrArg Fin.val
        ((List.nodup_iff_injective_getElem.1 hP.support_nodup) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩)
          heq)
    let JE : (b : ℕ) → b ≤ n → Prop := fun b hbn =>
      ∃ (A B : G.Walk s (v b hbn)),
        A.edges.Disjoint B.edges ∧
        (∀ k (hk : k ≤ n), b < k → v k hk ∉ A.support ∧ v k hk ∉ B.support) ∧
        (∀ e ∈ P.edges.drop b, e ∉ A.edges ∧ e ∉ B.edges)
    have hstep : ∀ (b : ℕ) (hbn : b < n), JE b hbn.le →
        ∃ (b' : ℕ) (hbb' : b < b') (hb'n : b' ≤ n), JE b' hb'n := by
      intro b hbn ⟨A, B, hAB_ed, havoid_v, havoid_e⟩
      let eb : β := P.edges[b]'(by simp [n, hbn])
      have hreach_b := hnobridge eb
      rw [reachable_deleteEdges_iff_exists_walk] at hreach_b
      obtain ⟨-, Q0, hQ0_avoid⟩ := hreach_b
      let Q := Q0.bypass
      have hQ : Q.IsPath := Q0.bypass_isPath
      have hQ_avoid_eb : eb ∉ Q.edges := fun hmem =>
        hQ0_avoid eb (Q0.edges_bypass_subset_edges hmem) rfl
      let Sright : Set α := {z | ∃ (k : ℕ) (hk : k ≤ n), b < k ∧ v k hk = z}
      let Sleft : Set α := {z | z ∈ A.support ∨ z ∈ B.support}
      have ht_right : t ∈ Sright := ⟨n, le_rfl, hbn, hvn⟩
      obtain ⟨u, Q1, hQ1, hu_right, hQ1_inter, hQ1_sup, hQ1_edg⟩ :=
        hQ.exists_initialSegment_to_set (S := Sright) ht_right
      obtain ⟨b', hb'n, hbb', rfl⟩ := hu_right
      have hs_left : s ∈ Sleft := Or.inl A.start_mem_support
      obtain ⟨w, R, hR, hw_left, hR_inter, hR_sup, hR_edg⟩ :=
        exists_finalSegment_from_set hQ1 (S := Sleft) hs_left
      have hvb'_not_left : v b' hb'n ∉ Sleft := by
        rintro (hmem | hmem)
        · exact (havoid_v b' hb'n hbb').1 hmem
        · exact (havoid_v b' hb'n hbb').2 hmem
      have hR_not_left : ∀ z ∈ R.support, z ≠ w → z ∉ Sleft := by
        intro z hz hzw
        by_cases hzu : z = v b' hb'n
        · exact hzu ▸ hvb'_not_left
        · exact hR_inter z hz hzw hzu
      have hR_not_right : ∀ z ∈ R.support, z ≠ v b' hb'n → z ∉ Sright := by
        intro z hz hzu
        by_cases hzs : z = s
        · rintro ⟨k, hk, hbk, hvk⟩
          have := hv_inj hk (Nat.zero_le n) (hvk.trans (hzs.trans hv0.symm)); omega
        · exact hQ1_inter z (hR_sup hz) hzs hzu
      have hR_disj_AB : R.edges.Disjoint A.edges ∧ R.edges.Disjoint B.edges := by
        have haux : ∀ e ∈ R.edges, e ∉ A.edges ∧ e ∉ B.edges := by
          intro e heR
          obtain ⟨x1, x2, hlink, r1, r2, hReq⟩ := mem_edges_iff_exists_append.1 heR
          have hx2_mem : x2 ∈ R.support := by
            rw [hReq, support_append, support_cons, List.tail_cons]
            exact List.mem_append_right _ r2.start_mem_support
          have hx2_ne_w : x2 ≠ w := by
            intro h
            subst h
            have hnod := hR.support_nodup
            rw [hReq, support_append, support_cons, List.tail_cons, List.nodup_append] at hnod
            exact hnod.2.2 x2 r1.start_mem_support x2 r2.start_mem_support rfl
          have hx2_not_left := hR_not_left x2 hx2_mem hx2_ne_w
          exact ⟨fun heA => hx2_not_left
              (Or.inl (A.mem_support_of_isLink_of_mem_edges hlink.symm heA)),
            fun heB => hx2_not_left
              (Or.inr (B.mem_support_of_isLink_of_mem_edges hlink.symm heB))⟩
        exact ⟨fun e heR heA => (haux e heR).1 heA, fun e heR heB => (haux e heR).2 heB⟩
      have hR_disj_Pdrop : ∀ e ∈ P.edges.drop b, e ∉ R.edges := by
        intro e heP heR
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heP
        rw [List.length_drop, length_edges] at hj
        have hjb : b + j < n := by omega
        have hlink : G.IsLink (P.edges[b + j]'(by simp [n, hjb]))
            (v (b + j) hjb.le) (v (b + j + 1) (by omega)) := isLink_getElem_edges P hjb
        rw [List.getElem_drop] at heR
        cases j with
        | zero => exact hQ_avoid_eb (hQ1_edg (hR_edg heR))
        | succ j' =>
          have hv1_mem : v (b + (j' + 1)) hjb.le ∈ R.support :=
            R.mem_support_of_isLink_of_mem_edges hlink heR
          have hv2_mem : v (b + (j' + 1) + 1) (by omega) ∈ R.support :=
            R.mem_support_of_isLink_of_mem_edges hlink.symm heR
          by_cases h1 : b + (j' + 1) = b'
          · have h2ne : v (b + (j' + 1) + 1) (by omega) ≠ v b' hb'n := fun h => by
              have := hv_inj (by omega) hb'n h; omega
            exact hR_not_right _ hv2_mem h2ne ⟨b + (j' + 1) + 1, by omega, by omega, rfl⟩
          · have h1ne : v (b + (j' + 1)) hjb.le ≠ v b' hb'n := fun h => by
              have := hv_inj hjb.le hb'n h; omega
            exact hR_not_right _ hv1_mem h1ne ⟨b + (j' + 1), hjb.le, by omega, rfl⟩
      let seg := pathSegment P hP hbb'.le hb'n
      have hseg_ed_sub : seg.edges ⊆ P.edges.drop b := edges_pathSegment_subset P hP hbb'.le hb'n
      have hseg_disj_drop : ∀ e ∈ P.edges.drop b', e ∉ seg.edges := by
        intro e heP heseg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heP
        rw [List.length_drop, length_edges] at hj
        have hjb' : b' + j < n := by omega
        have hlink : G.IsLink (P.edges[b' + j]'(by simp [n, hjb']))
            (v (b' + j) hjb'.le) (v (b' + j + 1) (by omega)) := isLink_getElem_edges P hjb'
        rw [List.getElem_drop] at heseg
        have hv2_mem : v (b' + j + 1) (by omega) ∈ seg.support :=
          seg.mem_support_of_isLink_of_mem_edges hlink.symm heseg
        obtain ⟨i, -, hib', hi_lt, heq⟩ := support_pathSegment P hP hbb'.le hb'n _ hv2_mem
        have hi_le : i ≤ n := by rw [length_support_eq] at hi_lt; omega
        have := hv_inj hi_le (by omega) heq
        omega
      have hdrop_sub : ∀ e ∈ P.edges.drop b', e ∈ P.edges.drop b := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        rw [List.length_drop] at hj
        rw [List.getElem_drop]
        have hidx : (b' - b) + j < (P.edges.drop b).length := by rw [List.length_drop]; omega
        have heq : (P.edges.drop b)[(b' - b) + j]'hidx = P.edges[b' + j]'(by omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← heq]
        exact List.getElem_mem hidx
      refine ⟨b', hbb', hb'n, ?_⟩
      rcases hw_left with hwA | hwB
      · refine ⟨(A.takeUntil w hwA).append R, B.append seg, ?_, ?_, ?_⟩
        · intro e h1 h2
          rw [edges_append, List.mem_append] at h1 h2
          rcases h1 with heA | heR
          · have heA' := A.edges_takeUntil_subset_edges hwA heA
            rcases h2 with heB | heseg
            · exact hAB_ed heA' heB
            · exact (havoid_e e (hseg_ed_sub heseg)).1 heA'
          · rcases h2 with heB | heseg
            · exact hR_disj_AB.2 heR heB
            · exact hR_disj_Pdrop e (hseg_ed_sub heseg) heR
        · intro k hk hkb'
          constructor
          · intro hmem
            rw [support_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_v k hk (by omega)).1 (A.support_takeUntil_subset_support hwA h1)
            · have hne : v k hk ≠ v b' hb'n := fun h => by have := hv_inj hk hb'n h; omega
              exact hR_not_right (v k hk) (List.mem_of_mem_tail h2) hne ⟨k, hk, by omega, rfl⟩
          · intro hmem
            rw [support_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_v k hk (by omega)).2 h1
            · obtain ⟨i, -, hib', hi_lt, heq⟩ :=
                support_pathSegment P hP hbb'.le hb'n _ (List.mem_of_mem_tail h2)
              have := hv_inj (by rw [length_support_eq] at hi_lt; omega) hk heq
              omega
        · intro e he
          have he_b := hdrop_sub e he
          constructor
          · intro hmem
            rw [edges_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_e e he_b).1 (A.edges_takeUntil_subset_edges hwA h1)
            · exact hR_disj_Pdrop e he_b h2
          · intro hmem
            rw [edges_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_e e he_b).2 h1
            · exact hseg_disj_drop e he h2
      · refine ⟨(B.takeUntil w hwB).append R, A.append seg, ?_, ?_, ?_⟩
        · intro e h1 h2
          rw [edges_append, List.mem_append] at h1 h2
          rcases h1 with heB | heR
          · have heB' := B.edges_takeUntil_subset_edges hwB heB
            rcases h2 with heA | heseg
            · exact hAB_ed heA heB'
            · exact (havoid_e e (hseg_ed_sub heseg)).2 heB'
          · rcases h2 with heA | heseg
            · exact hR_disj_AB.1 heR heA
            · exact hR_disj_Pdrop e (hseg_ed_sub heseg) heR
        · intro k hk hkb'
          constructor
          · intro hmem
            rw [support_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_v k hk (by omega)).2 (B.support_takeUntil_subset_support hwB h1)
            · have hne : v k hk ≠ v b' hb'n := fun h => by have := hv_inj hk hb'n h; omega
              exact hR_not_right (v k hk) (List.mem_of_mem_tail h2) hne ⟨k, hk, by omega, rfl⟩
          · intro hmem
            rw [support_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_v k hk (by omega)).1 h1
            · obtain ⟨i, -, hib', hi_lt, heq⟩ :=
                support_pathSegment P hP hbb'.le hb'n _ (List.mem_of_mem_tail h2)
              have := hv_inj (by rw [length_support_eq] at hi_lt; omega) hk heq
              omega
        · intro e he
          have he_b := hdrop_sub e he
          constructor
          · intro hmem
            rw [edges_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_e e he_b).2 (B.edges_takeUntil_subset_edges hwB h1)
            · exact hR_disj_Pdrop e he_b h2
          · intro hmem
            rw [edges_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact (havoid_e e he_b).1 h1
            · exact hseg_disj_drop e he h2
    have hloop : ∀ d (b : ℕ) (hbn : b ≤ n), n - b ≤ d → JE b hbn → JE n le_rfl := by
      intro d
      induction d with
      | zero =>
        intro b hbn hle hJb
        have hbeq : b = n := by omega
        subst hbeq; exact hJb
      | succ d ih =>
        intro b hbn hle hJb
        by_cases hbeq : b = n
        · subst hbeq; exact hJb
        · obtain ⟨b', hbb', hb'n, hJb'⟩ := hstep b (by omega) hJb
          exact ih b' hb'n (by omega) hJb'
    have hJ0 : JE 0 (Nat.zero_le n) := by
      let W0 : G.Walk s (v 0 (Nat.zero_le n)) := walkCastEnd hv0.symm .nil
      refine ⟨W0, W0, ?_, ?_, ?_⟩
      · simp [W0, walkCastEnd_edges]
      · intro k hk hk0
        have hne : v k hk ≠ s := fun h => by
          have := hv_inj hk (Nat.zero_le n) (h.trans hv0.symm); omega
        exact ⟨by simpa [W0, walkCastEnd_support] using hne,
          by simpa [W0, walkCastEnd_support] using hne⟩
      · intro e _
        exact ⟨by simp [W0, walkCastEnd_edges], by simp [W0, walkCastEnd_edges]⟩
    obtain ⟨A, B, hAB, -, -⟩ := hloop n 0 (Nat.zero_le n) (by omega) hJ0
    have hed : A.bypass.edges.Disjoint B.bypass.edges := fun e h1 h2 =>
      hAB (A.edges_bypass_subset_edges h1) (B.edges_bypass_subset_edges h2)
    exact hvn ▸ hasTwoEdgeDisjointPaths_iff.2 ⟨A.bypass, B.bypass, A.bypass_isPath,
      B.bypass_isPath, hed⟩

end Papers.arxiv_2307_12646
