module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.ExtractionB
public import Papers.arxiv_2307_07054.HamiltonTutte

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Path-Ordering Reuse, Class Invariance, Small $k$-Opt Search, and Order-Specific Tutte Moves

This module establishes the structural theorems for nowhere $k$-optimality, path-ordering class
invariance, compressed-tour $k$-opt reuse and worklist pruning, brute-force small $k$-opt search,
and order-specific Tutte moves from Cook, Helsgaun, Hougardy, and Schroeder (`arXiv:2307.07054v1`):

1. **Nowhere $k$-optimality and Section 1.2 class invariance**: `IsNowhereKOptimal`,
   `IsNowhereKOptimalByOrdering`, `IsUniformlyNowhereKOptimal`, endpoint localization
   (`KOptMove.added_endpoints_subset_vertexSet`), extraction of an inside path cover from any
   tour move deleting only edges of `P` (`KOptMove.extractInsidePathCover_of_tour`), and invariance
   of such moves across `P.orderingClass ord` (`KOptMove.applyToSameOrdering`,
   `isUniformlyNowhereKOptimal_of_exists_in_class`).
2. **Section 2.1.1 compressed-tour $k$-opt reuse and worklist pruning**:
   `extractInsidePathCover_of_compressedMove`, `KOptMove.reuseOnCompressedTour`,
   `InsidePathCover.reuseOnTopTour`, `InsidePathCover.reuseOnGraphTour`,
   `isIncompatible_of_compressedTours_covered`, and `isIncompatible_of_insideMatchingCoverList`.
3. **Section 2.1.3 brute-force small $k$-opt search (`k ∈ {3, 4, 5}` deleting `e`)**:
   `HasLocalKOptMoveDeleting`, `bruteForceSmallKOptCovered`, and
   `isIncompatible_of_bruteForceSmallKOpt`.
4. **Section 5.1.2 order-specific Tutte moves and $2m$ ordering extensions**:
   `PathSystem.extendPath`, `PathSystem.pathOrdering_restrict_eq`, and
   `isIncompatible_of_orderSpecificTutteMoves`.
5. **Hamilton-Tutte winning trees with nowhere $k$-optimal leaves**:
   `isEliminatedEdge_of_winning_htGameTrees_nowhereKOpt`.

All results in this module are proved under standard Lean axioms.

## Source correspondence

* Section 1.2 (`\label{section_nowhere}`, lines 206–221): class invariance of $k$-opt moves across
  ${\cal C}(\sigma, \mathbf{b})$, endpoint localization in $V_F$, and nowhere $k$-optimality.
* Section 1.3 (`\label{section_ht}`, lines 248–267): winning Hamilton-Tutte trees whose leaves are
  nowhere $k$-optimal and within complexity thresholds.
* Section 2.1.1 (lines 382–411): extracting inside path covers from compressed-tour $k$-opt moves,
  reusing moves across compatible outside matchings, and pruning the $2^{m-1}(m-1)!$ worklist.
* Section 2.1.3 (lines 452–459): brute-force small $k$-opt search ($k \in \{3, 4, 5\}$) deleting
  the target edge $ab$.
* Section 5.1.2 (lines 998–1006): order-specific Tutte moves for individual failed path orderings
  and the $2m$ extension bound.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Part 1: Nowhere $k$-optimality and Section 1.2 class invariance -/

section NowhereKOptimalAndInvariance

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- An edge set `F` is *nowhere $k$-optimal* in `(G, d)` if every tour `T : Tour G` containing `F`
admits a $k$-opt move whose deleted edges all belong to `F` (Section 1.2, line 219). -/
def IsNowhereKOptimal (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) (F : Finset (Sym2 V)) : Prop :=
  ∀ T : Tour G, F ⊆ T.edgeSet → ∃ mov : KOptMove G d k T, mov.deleted ⊆ F

lemma isNowhereKOptimal_def (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) (F : Finset (Sym2 V)) :
    IsNowhereKOptimal G d k F ↔
      ∀ T : Tour G, F ⊆ T.edgeSet → ∃ mov : KOptMove G d k T, mov.deleted ⊆ F := Iff.rfl

@[simp, grind =]
lemma isNowhereKOptimal_iff {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)} :
    IsNowhereKOptimal G d k F ↔
      ∀ T : Tour G, F ⊆ T.edgeSet → ∃ mov : KOptMove G d k T, mov.deleted ⊆ F := Iff.rfl

/-- Path-ordering partition form of nowhere $k$-optimality: every tour in every class
`P.orderingClass ord` admits a $k$-opt move deleting only edges in `P.edgeSet`. -/
def IsNowhereKOptimalByOrdering (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) {m : ℕ}
    (P : PathSystem G m) : Prop :=
  ∀ ord : PathOrdering m, ∀ T ∈ P.orderingClass ord,
    ∃ mov : KOptMove G d k T, mov.deleted ⊆ P.edgeSet

lemma isNowhereKOptimalByOrdering_def (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) {m : ℕ}
    (P : PathSystem G m) :
    IsNowhereKOptimalByOrdering G d k P ↔
      ∀ ord : PathOrdering m, ∀ T ∈ P.orderingClass ord,
        ∃ mov : KOptMove G d k T, mov.deleted ⊆ P.edgeSet := Iff.rfl

/-- Nowhere $k$-optimality of `P.edgeSet` is equivalent to nowhere $k$-optimality on every
path-ordering class `P.orderingClass ord`. -/
theorem isNowhereKOptimalByOrdering_iff_isNowhereKOptimal {d : Sym2 V → ℝ} {k m : ℕ}
    {P : PathSystem G m} :
    IsNowhereKOptimalByOrdering G d k P ↔ IsNowhereKOptimal G d k P.edgeSet :=
  ⟨fun h T hP ↦ h (T.pathOrdering P) T (P.mem_orderingClass_self hP),
    fun h _ T hT ↦ h T (PathSystem.mem_orderingClass_iff.mp hT).1⟩

/-- Uniform nowhere $k$-optimality on path-ordering classes: every nonempty class
`P.orderingClass ord` admits a *single* local $k$-opt exchange specification
`loc : LocalKOptMove d k P.edgeSet` valid simultaneously for every tour `T ∈ P.orderingClass ord`
(Section 1.2, lines 208–219). -/
def IsUniformlyNowhereKOptimal (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) {m : ℕ}
    (P : PathSystem G m) : Prop :=
  ∀ ord : PathOrdering m, (P.orderingClass ord).Nonempty →
    ∃ loc : LocalKOptMove d k P.edgeSet,
      ∀ T ∈ P.orderingClass ord, ∃ T' : Tour G,
        T'.edgeSet = (T.edgeSet \ loc.deleted) ∪ loc.added

lemma IsUniformlyNowhereKOptimal.isNowhereKOptimalByOrdering {d : Sym2 V → ℝ} {k m : ℕ}
    {P : PathSystem G m} (h : IsUniformlyNowhereKOptimal G d k P) :
    IsNowhereKOptimalByOrdering G d k P := by
  intro ord T hT
  obtain ⟨loc, hloc⟩ := h ord ⟨T, hT⟩
  obtain ⟨T', hT'⟩ := hloc T hT
  exact ⟨loc.toKOptMove (PathSystem.mem_orderingClass_iff.mp hT).1 T' hT',
    loc.toKOptMove_deleted_subset _ _ _⟩

lemma IsUniformlyNowhereKOptimal.isNowhereKOptimal {d : Sym2 V → ℝ} {k m : ℕ}
    {P : PathSystem G m} (h : IsUniformlyNowhereKOptimal G d k P) :
    IsNowhereKOptimal G d k P.edgeSet :=
  isNowhereKOptimalByOrdering_iff_isNowhereKOptimal.mp h.isNowhereKOptimalByOrdering

/-- Any nowhere $k$-optimal edge set `F` is incompatible with TSP optimality (Section 1.2, line
220). -/
theorem isIncompatible_of_isNowhereKOptimal {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (h : IsNowhereKOptimal G d k F) : IsIncompatible G d F := by
  rw [isIncompatible_iff]
  intro T hT hF
  obtain ⟨mov, _⟩ := h T hF
  exact mov.not_isOptimal hT

theorem isIncompatible_of_isNowhereKOptimalByOrdering {d : Sym2 V → ℝ} {k m : ℕ}
    {P : PathSystem G m} (h : IsNowhereKOptimalByOrdering G d k P) :
    IsIncompatible G d P.edgeSet :=
  isIncompatible_of_isNowhereKOptimal (isNowhereKOptimalByOrdering_iff_isNowhereKOptimal.mp h)

theorem isIncompatible_of_isUniformlyNowhereKOptimal {d : Sym2 V → ℝ} {k m : ℕ}
    {P : PathSystem G m} (h : IsUniformlyNowhereKOptimal G d k P) :
    IsIncompatible G d P.edgeSet :=
  isIncompatible_of_isNowhereKOptimal h.isNowhereKOptimal

/-- In any compressed-tour $k$-opt move deleting only edges in `P.edgeSetSub`, the outside matching
`P.outsideMatchingSub ord` is preserved in `mov.newTour.edgeSet` (Section 2.1.1, line 383). -/
theorem KOptMove.outsideMatching_subset_newTour_edgeSet {m : ℕ} {P : PathSystem G m}
    (hm : 1 ≤ m) (h3 : 3 ≤ P.vertexSet.card) {ord : PathOrdering m} {d : Sym2 V → ℝ} {k : ℕ}
    (mov : KOptMove (⊤ : SimpleGraph ↥P.vertexSet) (inducedDist d) k (P.compressedTour hm h3 ord))
    (hdel : mov.deleted ⊆ P.edgeSetSub) :
    P.outsideMatchingSub ord ⊆ mov.newTour.edgeSet := by
  intro e heO
  have hdisj := P.disjoint_edgeSetSub_outsideMatchingSub ord h3
  rw [mov.newTour_edgeSet, mem_union, mem_sdiff, P.compressedTour_edgeSet hm h3 ord]
  exact Or.inl ⟨mem_union_right _ heO, fun hD ↦ Finset.disjoint_left.mp hdisj (hdel hD) heO⟩

/-- **Endpoint localization** (Section 1.2, line 221): if a $k$-opt move `mov` for a tour `T`
deletes only edges in `P.edgeSet`, then every added edge `e ∈ mov.added` has both endpoints in
`P.vertexSet`. -/
theorem KOptMove.added_endpoints_subset_vertexSet {d : Sym2 V → ℝ} {k m : ℕ} {P : PathSystem G m}
    {T : Tour G} (mov : KOptMove G d k T) (hdel : mov.deleted ⊆ P.edgeSet)
    {e : Sym2 V} (he : e ∈ mov.added) {v : V} (hv : v ∈ e) :
    v ∈ P.vertexSet := by
  have hmem_v : ∀ f ∈ P.edgeSet, ∀ w ∈ f, w ∈ P.vertexSet := fun f hf w hw ↦ by
    obtain ⟨i, hi⟩ := PathSystem.mem_edgeSet_iff.mp hf
    have hfi := PathSystem.mem_pathEdges_iff.mp hi
    induction f with
    | h a b =>
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact PathSystem.mem_vertexSet_iff.mpr ⟨i, (P.path i).fst_mem_support_of_mem_edges hfi⟩
      · exact PathSystem.mem_vertexSet_iff.mpr ⟨i, (P.path i).snd_mem_support_of_mem_edges hfi⟩
  by_contra hv_notP
  have hinc_sub : incidentEdges T.edgeSet v ⊆ incidentEdges mov.newTour.edgeSet v := fun f hf ↦ by
    obtain ⟨hfT, hvf⟩ := mem_incidentEdges_iff.mp hf
    have hf_new : f ∈ mov.newTour.edgeSet := by
      rw [mov.newTour_edgeSet]
      exact mem_union_left _ (mem_sdiff.mpr ⟨hfT, fun hD ↦ hv_notP (hmem_v f (hdel hD) v hvf)⟩)
    exact mem_incidentEdges_iff.mpr ⟨hf_new, hvf⟩
  have hinc_eq : incidentEdges T.edgeSet v = incidentEdges mov.newTour.edgeSet v :=
    eq_of_subset_of_card_le hinc_sub (by
      rw [← incidentDegree_def, ← incidentDegree_def, T.incidentDegree_eq_two,
        mov.newTour.incidentDegree_eq_two])
  have he_T : e ∈ T.edgeSet := by
    have : e ∈ incidentEdges mov.newTour.edgeSet v :=
      mem_incidentEdges_iff.mpr ⟨mov.added_subset_newTour_edgeSet he, hv⟩
    rw [← hinc_eq] at this
    exact (mem_incidentEdges_iff.mp this).1
  have he_notD : e ∉ mov.deleted := fun heD ↦ hv_notP (hmem_v e (hdel heD) v hv)
  exact Finset.disjoint_left.mp mov.disjoint_sdiff_added (mem_sdiff.mpr ⟨he_T, he_notD⟩) he

omit [DecidableEq V] in
private lemma walk_support_mem_iff_of_ne {H : SimpleGraph V} {a b : V} (w : H.Walk a b)
    (hne : a ≠ b) (v : V) :
    v ∈ w.support ↔ v = a ∨ v = b ∨ v ∈ w.support.tail.dropLast := by
  rcases w with _ | @⟨_, _, _, _, q'⟩
  · exact (hne rfl).elim
  · have hq : q'.support.dropLast ++ [b] = q'.support :=
      (congrArg (q'.support.dropLast ++ [·]) q'.getLast_support.symm).trans
        (List.dropLast_append_getLast q'.support_ne_nil)
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
    conv_lhs => rw [← hq, List.mem_append, List.mem_singleton]
    tauto

private lemma nextFin_inj {m : ℕ} : Function.Injective (nextFin (m := m)) := fun i j h ↦ by
  have hval : (i.val + 1) % m = (j.val + 1) % m := by simpa [val_nextFin] using congrArg Fin.val h
  by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; exact Fin.ext (by lia)
  · have : j.val + 1 = m := by have := j.isLt; lia
    rw [Nat.mod_eq_of_lt hi, this, Nat.mod_self] at hval; lia
  · have : i.val + 1 = m := by have := i.isLt; lia
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; lia
  · have : i.val + 1 = m := by have := i.isLt; lia
    have : j.val + 1 = m := by have := j.isLt; lia
    exact Fin.ext (by lia)

private def ExternalSegmentSystem.toPathSystem {m : ℕ} {P : PathSystem G m}
    {ord : PathOrdering m} {H : SimpleGraph V} (extSeg : ExternalSegmentSystem P ord H) :
    PathSystem H m where
  startVert i := P.exitVert (ord.perm i) (ord.orient (ord.perm i))
  endVert i := P.entryVert (ord.perm (nextFin i)) (ord.orient (ord.perm (nextFin i)))
  start_ne_end i := P.outsideEdge_ne_diag ord i
  path i := extSeg.seg i
  isPath i := extSeg.isPath i
  pairwise_disjoint_support i₁ i₂ hne := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [List.mem_toFinset, walk_support_mem_iff_of_ne _ (P.outsideEdge_ne_diag ord i₁)] at hv₁
    rw [List.mem_toFinset, walk_support_mem_iff_of_ne _ (P.outsideEdge_ne_diag ord i₂)] at hv₂
    rcases hv₁ with rfl | rfl | hi₁ <;> rcases hv₂ with h | h | hi₂
    · exact hne (ord.perm.injective (P.exitVert_eq_iff.mp h).1)
    · exact P.entryVert_ne_exitVert_all ord.orient _ _ h.symm
    · exact extSeg.interior_disjoint_vertexSet i₂ _ hi₂
        (P.endpoints_subset_vertexSet (P.exitVert_mem_endpoints _ _))
    · exact P.entryVert_ne_exitVert_all ord.orient _ _ h
    · exact hne (nextFin_inj (ord.perm.injective (P.entryVert_eq_iff.mp h).1))
    · exact extSeg.interior_disjoint_vertexSet i₂ _ hi₂
        (P.endpoints_subset_vertexSet (P.entryVert_mem_endpoints _ _))
    · exact extSeg.interior_disjoint_vertexSet i₁ _ hi₁
        (P.endpoints_subset_vertexSet (h ▸ P.exitVert_mem_endpoints _ _))
    · exact extSeg.interior_disjoint_vertexSet i₁ _ hi₁
        (P.endpoints_subset_vertexSet (h ▸ P.entryVert_mem_endpoints _ _))
    · exact Finset.disjoint_left.mp (extSeg.interior_pairwise_disjoint i₁ i₂ hne)
        (List.mem_toFinset.mpr hi₁) (List.mem_toFinset.mpr hi₂)

private lemma endpoints_toPathSystem_eq {m : ℕ} {P : PathSystem G m} {ord : PathOrdering m}
    {H : SimpleGraph V} (extSeg : ExternalSegmentSystem P ord H) :
    extSeg.toPathSystem.endpoints = P.endpoints := by
  refine eq_of_subset_of_card_le (fun v hv ↦ ?_)
    (by rw [extSeg.toPathSystem.card_endpoints, P.card_endpoints])
  rcases PathSystem.mem_endpoints_iff.mp hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact P.exitVert_mem_endpoints _ _
  · exact P.entryVert_mem_endpoints _ _

/-- **Tour-level inside path cover extraction** (Section 1.2, lines 208–210): given a tour
`T ∈ P.orderingClass ord` ($m \ge 1$) and a $k$-opt move `mov : KOptMove G d k T` deleting only
edges in `P.edgeSet`, deleting the external segments of `T` from `mov.newTour` yields an inside
path cover `cov : InsidePathCover P G` whose inside matching forms an endpoint circuit with `ord`
and whose edge set is `(P.edgeSet \ mov.deleted) ∪ mov.added`. -/
theorem KOptMove.extractInsidePathCover_of_tour {d : Sym2 V → ℝ} {k m : ℕ} {P : PathSystem G m}
    (hm : 1 ≤ m) {ord : PathOrdering m} {T : Tour G} (hT : T ∈ P.orderingClass ord)
    (mov : KOptMove G d k T) (hdel : mov.deleted ⊆ P.edgeSet) :
    ∃ cov : InsidePathCover P G,
      cov.inside.FormsEndpointCircuit ord ∧
      cov.edgeSet = (P.edgeSet \ mov.deleted) ∪ mov.added := by
  have hP := (PathSystem.mem_orderingClass_iff.mp hT).1
  obtain ⟨extSeg, hExtEdges⟩ := extractExternalSegmentSystem P hm hT
  let Q := extSeg.toPathSystem
  have hQ_edges : Q.edgeSet = T.edgeSet \ P.edgeSet := by
    rw [← hExtEdges]; ext e
    simp [Q, ExternalSegmentSystem.toPathSystem, PathSystem.mem_edgeSet_iff,
      PathSystem.mem_pathEdges_iff, ExternalSegmentSystem.mem_edgeSet_iff]
  have hQ_sub : Q.edgeSet ⊆ mov.newTour.edgeSet := fun e he ↦ by
    rw [hQ_edges, mem_sdiff] at he
    rw [mov.newTour_edgeSet]
    exact mem_union_left _ (mem_sdiff.mpr ⟨he.1, fun hD ↦ he.2 (hdel hD)⟩)
  let ordQ := mov.newTour.pathOrdering Q
  obtain ⟨extQ, hExtQ_edges⟩ := extractExternalSegmentSystem Q hm (Q.mem_orderingClass_self hQ_sub)
  have hQ_end_eq : Q.endpoints = P.endpoints := endpoints_toPathSystem_eq extSeg
  let u : Fin m → V := fun r ↦ Q.exitVert (ordQ.perm r) (ordQ.orient (ordQ.perm r))
  let v : Fin m → V := fun r ↦
    Q.entryVert (ordQ.perm (nextFin r)) (ordQ.orient (ordQ.perm (nextFin r)))
  have hu_end : ∀ r, u r ∈ P.endpoints := fun r ↦ hQ_end_eq ▸ Q.exitVert_mem_endpoints _ _
  have hv_end : ∀ r, v r ∈ P.endpoints := fun r ↦ hQ_end_eq ▸ Q.entryVert_mem_endpoints _ _
  have hu_inj : Function.Injective u := fun _ _ h ↦ ordQ.perm.injective (Q.exitVert_eq_iff.mp h).1
  have hv_inj : Function.Injective v := fun _ _ h ↦
    nextFin_inj (ordQ.perm.injective (Q.entryVert_eq_iff.mp h).1)
  have huv_disj : ∀ r₁ r₂, u r₁ ≠ v r₂ := fun _ _ h ↦
    Q.entryVert_ne_exitVert_all ordQ.orient _ _ h.symm
  let I : InsideMatching P :=
    { firstEnd := u, secondEnd := v, firstEnd_ne_secondEnd := fun r ↦ huv_disj r r
      firstEnd_mem_endpoints := hu_end, secondEnd_mem_endpoints := hv_end }
  have hI_perf : I.IsPerfectMatching :=
    (InsideMatching.isPerfectMatching_def I).mpr ⟨hu_inj, hv_inj, huv_disj⟩
  have hQ2_supp : Finset.univ.biUnion (fun r ↦ (extQ.seg r).support.toFinset) = P.vertexSet := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨r, hxr⟩
      rw [walk_support_mem_iff_of_ne _ (Q.outsideEdge_ne_diag ordQ r)] at hxr
      rcases hxr with rfl | rfl | hx_int
      · exact P.endpoints_subset_vertexSet (hu_end r)
      · exact P.endpoints_subset_vertexSet (hv_end r)
      · have hx_notQ := extQ.interior_disjoint_vertexSet r x hx_int
        exact (extSeg.cover_univ x).resolve_right fun ⟨i, hxi⟩ ↦
          hx_notQ (PathSystem.mem_vertexSet_iff.mpr
            ⟨i, List.tail_subset _ (List.dropLast_subset _ hxi)⟩)
    · intro hxP
      by_cases hxE : x ∈ P.endpoints
      · rw [← hI_perf.endpoints_eq, mem_union, mem_image, mem_image] at hxE
        rcases hxE with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
        · exact ⟨r, (extQ.seg r).start_mem_support⟩
        · exact ⟨r, (extQ.seg r).end_mem_support⟩
      · have hx_notQ : x ∉ Q.vertexSet := fun hxQ ↦ by
          obtain ⟨i, hxi⟩ := PathSystem.mem_vertexSet_iff.mp hxQ
          change x ∈ (extSeg.seg i).support at hxi
          rw [walk_support_mem_iff_of_ne _ (P.outsideEdge_ne_diag ord i)] at hxi
          rcases hxi with rfl | rfl | hx_int
          · exact hxE (P.exitVert_mem_endpoints _ _)
          · exact hxE (P.entryVert_mem_endpoints _ _)
          · exact extSeg.interior_disjoint_vertexSet i x hx_int hxP
        obtain ⟨r, hxr⟩ := (extQ.cover_univ x).resolve_left hx_notQ
        exact ⟨r, List.tail_subset _ (List.dropLast_subset _ hxr)⟩
  let cov : InsidePathCover P G :=
    { inside := I, isPerfect := hI_perf, path := extQ.seg, isPath := extQ.isPath
      pairwise_disjoint := extQ.toPathSystem.pairwise_disjoint_support, support_biUnion :=
        hQ2_supp }
  refine ⟨cov, (InsideMatching.formsEndpointCircuit_def cov.inside ord).mpr
    ⟨u, v, fun r ↦ ⟨hu_end r, hv_end r⟩, hu_inj, hv_inj, huv_disj,
      fun r ↦ InsideMatching.mem_edgeSet_iff.mpr ⟨r, by rw [InsideMatching.edge_def]⟩,
      fun r ↦ ?_⟩, ?_⟩
  · refine PathSystem.mem_outsideMatching_iff.mpr ⟨ordQ.perm (nextFin r), ?_⟩
    rw [PathSystem.outsideEdge_def]
    dsimp only [v, u]
    cases ordQ.orient (ordQ.perm (nextFin r))
    · simp [Q, ExternalSegmentSystem.toPathSystem]
    · simp [Q, ExternalSegmentSystem.toPathSystem, Sym2.eq_swap]
  · have hcov_eq : cov.edgeSet = extQ.edgeSet := by
      ext e; simp [cov, InsidePathCover.mem_edgeSet_iff, ExternalSegmentSystem.mem_edgeSet_iff]
    rw [hcov_eq, hExtQ_edges, hQ_edges, mov.newTour_edgeSet]
    ext e
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨⟨heT, heD⟩ | heA, hnot⟩
      · exact Or.inl ⟨by by_contra heP; exact hnot ⟨heT, heP⟩, heD⟩
      · exact Or.inr heA
    · rintro (⟨heP, heD⟩ | heA)
      · exact ⟨Or.inl ⟨hP heP, heD⟩, fun h ↦ h.2 heP⟩
      · exact ⟨Or.inr heA, fun ⟨heT, heP⟩ ↦
          Finset.disjoint_left.mp mov.disjoint_sdiff_added
            (mem_sdiff.mpr ⟨heT, fun hD ↦ heP (hdel hD)⟩) heA⟩

/-- **Section 1.2 class invariance** (lines 208–210): a $k$-opt move `mov` for a tour
`T₁ ∈ P.orderingClass ord` ($m \ge 1$) deleting only edges in `P.edgeSet` applies identically
(with the exact same `deleted` and `added` edge sets) to every other tour
`T₂ ∈ P.orderingClass ord`. -/
theorem KOptMove.applyToSameOrdering {d : Sym2 V → ℝ} {k m : ℕ} {P : PathSystem G m}
    (hm : 1 ≤ m) {ord : PathOrdering m} {T₁ T₂ : Tour G}
    (hT₁ : T₁ ∈ P.orderingClass ord) (hT₂ : T₂ ∈ P.orderingClass ord)
    (mov : KOptMove G d k T₁) (hdel : mov.deleted ⊆ P.edgeSet) :
    ∃ mov₂ : KOptMove G d k T₂, mov₂.deleted = mov.deleted ∧ mov₂.added = mov.added := by
  let _ : Fintype V := T₂.isHamiltonianCycle.isHamiltonian_tail.fintype
  have hP₂ := (PathSystem.mem_orderingClass_iff.mp hT₂).1
  obtain ⟨cov, hCirc, hCovEdges⟩ := mov.extractInsidePathCover_of_tour hm hT₁ hdel
  obtain ⟨extSeg₂, hExt₂⟩ := extractExternalSegmentSystem P hm hT₂
  obtain ⟨T₂', hT₂'⟩ := gluePathCoverAndExternalSegments hm T₂.three_le_card_verts cov extSeg₂ hCirc
  have hEdges₂ : T₂'.edgeSet =
      (T₂.edgeSet \ (mov.toLocalKOptMove hdel).deleted) ∪ (mov.toLocalKOptMove hdel).added := by
    rw [KOptMove.deleted_toLocalKOptMove, KOptMove.added_toLocalKOptMove, hT₂', hCovEdges, hExt₂]
    ext e
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((⟨heP, heD⟩ | heA) | ⟨heT₂, heP⟩)
      · exact Or.inl ⟨hP₂ heP, heD⟩
      · exact Or.inr heA
      · exact Or.inl ⟨heT₂, fun hD ↦ heP (hdel hD)⟩
    · rintro (⟨heT₂, heD⟩ | heA)
      · by_cases heP : e ∈ P.edgeSet
        · exact Or.inl (Or.inl ⟨heP, heD⟩)
        · exact Or.inr ⟨heT₂, heP⟩
      · exact Or.inl (Or.inr heA)
  exact ⟨(mov.toLocalKOptMove hdel).toKOptMove hP₂ T₂' hEdges₂, by simp, by simp⟩

/-- If every nonempty path-ordering class `P.orderingClass ord` ($m \ge 1$) contains at least one
tour admitting a $k$-opt move deleting only edges of `P`, then `P` is uniformly nowhere
$k$-optimal (and hence `P.edgeSet` is incompatible with TSP optimality). -/
theorem isUniformlyNowhereKOptimal_of_exists_in_class {d : Sym2 V → ℝ} {k m : ℕ}
    {P : PathSystem G m} (hm : 1 ≤ m)
    (hClass : ∀ ord : PathOrdering m, (P.orderingClass ord).Nonempty →
      ∃ T ∈ P.orderingClass ord, ∃ mov : KOptMove G d k T, mov.deleted ⊆ P.edgeSet) :
    IsUniformlyNowhereKOptimal G d k P := by
  intro ord hne
  obtain ⟨T₁, hT₁, mov, hdel⟩ := hClass ord hne
  refine ⟨mov.toLocalKOptMove hdel, fun T₂ hT₂ ↦ ?_⟩
  obtain ⟨mov₂, hdel₂, hadd₂⟩ := mov.applyToSameOrdering hm hT₁ hT₂ hdel
  exact ⟨mov₂.newTour, by simp [mov₂.newTour_edgeSet, hdel₂, hadd₂]⟩

end NowhereKOptimalAndInvariance

/-! ### Part 2: Section 2.1.1 compressed-tour $k$-opt reuse and worklist pruning -/

section CompressedTourReuse

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private lemma sum_image_liftEdgeSub (d : Sym2 V → ℝ) {S : Finset V} (E : Finset (Sym2 ↥S)) :
    ∑ e ∈ E.image (Sym2.map Subtype.val), d e = ∑ e ∈ E, inducedDist d e := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)]
  refine Finset.sum_congr rfl fun e _ ↦ (inducedDist_def d e).symm

/-- **Compressed-tour move extraction** (Section 2.1.1, lines 387–391): any $k$-opt move `mov` on
the compressed tour `P.compressedTour hm h3 ord` deleting only edges in `P.edgeSetSub` yields an
inside path cover `cov : InsidePathCover P ⊤` whose inside matching forms an endpoint circuit with
`ord`, whose edge set is `(P.edgeSet \ mov.deleted.image (Sym2.map Subtype.val)) ∪
mov.added.image (Sym2.map Subtype.val)`, and whose total edge length is strictly less than
`∑ e ∈ P.edgeSet, d e`. -/
theorem extractInsidePathCover_of_compressedMove {d : Sym2 V → ℝ} {k m : ℕ} {P : PathSystem G m}
    (hm : 1 ≤ m) (h3 : 3 ≤ P.vertexSet.card) {ord : PathOrdering m}
    (mov : KOptMove (⊤ : SimpleGraph ↥P.vertexSet) (inducedDist d) k (P.compressedTour hm h3 ord))
    (hdel : mov.deleted ⊆ P.edgeSetSub) :
    ∃ cov : InsidePathCover P (⊤ : SimpleGraph V),
      cov.inside.FormsEndpointCircuit ord ∧
      cov.edgeSet =
        (P.edgeSet \ mov.deleted.image (Sym2.map Subtype.val)) ∪
          mov.added.image (Sym2.map Subtype.val) ∧
      ∑ e ∈ cov.edgeSet, d e < ∑ e ∈ P.edgeSet, d e := by
  have hO := mov.outsideMatching_subset_newTour_edgeSet hm h3 hdel
  obtain ⟨cov, hCirc, hCovEdges⟩ := extractInsidePathCover P hm ord mov.newTour hO
  have hdisjO := P.disjoint_edgeSetSub_outsideMatchingSub ord h3
  have hsdiff_eq : mov.newTour.edgeSet \ P.outsideMatchingSub ord =
      (P.edgeSetSub \ mov.deleted) ∪ mov.added := by
    rw [mov.newTour_edgeSet, P.compressedTour_edgeSet hm h3 ord]
    ext e
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨⟨heP | heO, heD⟩ | heA, hnotO⟩
      · exact Or.inl ⟨heP, heD⟩
      · exact (hnotO heO).elim
      · exact Or.inr heA
    · rintro (⟨heP, heD⟩ | heA)
      · exact ⟨Or.inl ⟨Or.inl heP, heD⟩, fun heO ↦ Finset.disjoint_left.mp hdisjO heP heO⟩
      · refine ⟨Or.inr heA, fun heO ↦ ?_⟩
        have he_sdiff : e ∈ (P.compressedTour hm h3 ord).edgeSet \ mov.deleted := by
          rw [P.compressedTour_edgeSet hm h3 ord, mem_sdiff]
          exact ⟨mem_union_right _ heO, fun hD ↦ Finset.disjoint_left.mp hdisjO (hdel hD) heO⟩
        exact Finset.disjoint_left.mp mov.disjoint_sdiff_added he_sdiff heA
  have hCovEq : cov.edgeSet =
      (P.edgeSet \ mov.deleted.image (Sym2.map Subtype.val)) ∪
        mov.added.image (Sym2.map Subtype.val) := by
    rw [hCovEdges, hsdiff_eq, image_union, ← P.image_liftEdgeSub_edgeSetSub,
      Finset.image_sdiff P.edgeSetSub mov.deleted (Sym2.map.injective Subtype.val_injective)]
  have hdisj_sub : Disjoint (P.edgeSetSub \ mov.deleted) mov.added :=
    mov.disjoint_sdiff_added.mono_left (by
      rw [P.compressedTour_edgeSet hm h3 ord]
      exact sdiff_subset_sdiff subset_union_left Subset.rfl)
  have hlt : ∑ e ∈ cov.edgeSet, d e < ∑ e ∈ P.edgeSet, d e := by
    rw [hCovEdges, hsdiff_eq, sum_image_liftEdgeSub, sum_union hdisj_sub,
      ← P.image_liftEdgeSub_edgeSetSub, sum_image_liftEdgeSub]
    linarith [sum_sdiff hdel (f := inducedDist d), mov.sum_added_lt_sum_deleted]
  exact ⟨cov, hCirc, hCovEq, hlt⟩

private def singleEdgeExtSeg {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    ExternalSegmentSystem P.toSubgraph ord (⊤ : SimpleGraph ↥P.vertexSet) where
  seg i := Walk.cons (P.toSubgraph.outsideEdge_ne_diag ord i) Walk.nil
  isPath i := Walk.IsPath.of_adj (P.toSubgraph.outsideEdge_ne_diag ord i)
  interior_disjoint_vertexSet _ _ hv := by simp at hv
  interior_pairwise_disjoint _ _ _ := by simp
  cover_univ _ := Or.inl (by simp [P.vertexSet_toSubgraph])

/-- **Compressed-tour $k$-opt reuse** (Section 2.1.1, lines 399–401): if a $k$-opt move `mov` on
`P.compressedTour hm h3 ord` deletes only edges in `P.edgeSetSub`, then for any other ordering
`ord'` whose outside matching forms an endpoint circuit with the move's inside matching, the exact
same `(mov.deleted, mov.added)` exchange is a valid $k$-opt move on `P.compressedTour hm h3 ord'`.
-/
theorem KOptMove.reuseOnCompressedTour {d : Sym2 V → ℝ} {k m : ℕ} {P : PathSystem G m}
    (hm : 1 ≤ m) (h3 : 3 ≤ P.vertexSet.card) {ord ord' : PathOrdering m}
    (mov : KOptMove (⊤ : SimpleGraph ↥P.vertexSet) (inducedDist d) k (P.compressedTour hm h3 ord))
    (hdel : mov.deleted ⊆ P.edgeSetSub)
    (hCompat : ∃ covSub : InsidePathCover P.toSubgraph (⊤ : SimpleGraph ↥P.vertexSet),
      covSub.inside.FormsEndpointCircuit ord' ∧
      covSub.edgeSet = mov.newTour.edgeSet \ P.outsideMatchingSub ord) :
    ∃ mov' : KOptMove (⊤ : SimpleGraph ↥P.vertexSet) (inducedDist d) k
        (P.compressedTour hm h3 ord'),
      mov'.deleted = mov.deleted ∧ mov'.added = mov.added := by
  obtain ⟨covSub, hCirc', hCovEdges⟩ := hCompat
  have hcard : 3 ≤ Fintype.card ↥P.vertexSet := by simpa using h3
  obtain ⟨T', hT'⟩ :=
    gluePathCoverAndExternalSegments hm hcard covSub (singleEdgeExtSeg P ord') hCirc'
  have hExt_eq : (singleEdgeExtSeg P ord').edgeSet = P.outsideMatchingSub ord' := by
    ext e
    simp only [ExternalSegmentSystem.mem_edgeSet_iff, singleEdgeExtSeg, Walk.edges_cons,
      Walk.edges_nil, List.mem_singleton, PathSystem.outsideMatchingSub_def,
      PathSystem.mem_outsideMatching_iff, PathSystem.outsideEdge_def, eq_comm]
  have hdisjO := P.disjoint_edgeSetSub_outsideMatchingSub ord h3
  have hdisjO' := P.disjoint_edgeSetSub_outsideMatchingSub ord' h3
  have hT'_edges : T'.edgeSet =
      ((P.compressedTour hm h3 ord').edgeSet \ (mov.toLocalKOptMove hdel).deleted) ∪
        (mov.toLocalKOptMove hdel).added := by
    rw [KOptMove.deleted_toLocalKOptMove, KOptMove.added_toLocalKOptMove, hT', hCovEdges, hExt_eq,
      mov.newTour_edgeSet, P.compressedTour_edgeSet hm h3 ord, P.compressedTour_edgeSet hm h3 ord']
    ext e
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨⟨heP | heO, heD⟩ | heA, hnotO⟩ | heO')
      · exact Or.inl ⟨Or.inl heP, heD⟩
      · exact (hnotO heO).elim
      · exact Or.inr heA
      · exact Or.inl ⟨Or.inr heO', fun hD ↦ Finset.disjoint_left.mp hdisjO' (hdel hD) heO'⟩
    · rintro (⟨heP | heO', heD⟩ | heA)
      · exact Or.inl ⟨Or.inl ⟨Or.inl heP, heD⟩, fun heO ↦ Finset.disjoint_left.mp hdisjO heP heO⟩
      · exact Or.inr heO'
      · refine Or.inl ⟨Or.inr heA, fun heO ↦ ?_⟩
        have he_sdiff : e ∈ (P.compressedTour hm h3 ord).edgeSet \ mov.deleted := by
          rw [P.compressedTour_edgeSet hm h3 ord, mem_sdiff]
          exact ⟨mem_union_right _ heO, fun hD ↦ Finset.disjoint_left.mp hdisjO (hdel hD) heO⟩
        exact Finset.disjoint_left.mp mov.disjoint_sdiff_added he_sdiff heA
  have hSub' : P.edgeSetSub ⊆ (P.compressedTour hm h3 ord').edgeSet := by
    rw [P.compressedTour_edgeSet hm h3 ord']; exact subset_union_left
  exact ⟨(mov.toLocalKOptMove hdel).toKOptMove hSub' T' hT'_edges, by simp, by simp⟩

private lemma walk_support_card_le_two_of_edge_endpoints {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (hp : p.IsPath) (he : s(u, v) ∈ p.edges) : p.support.toFinset.card ≤ 2 := by
  rcases p with _ | @⟨_, w, _, huw, q⟩
  · simp at he
  rw [Walk.cons_isPath_iff] at hp
  rcases List.mem_cons.mp he with hEq | hmem
  · have hvw : v = w := by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (huw.ne h).elim
    subst hvw
    cases Walk.isPath_iff_nil.mp hp.1
    simpa [Walk.support_cons, Walk.support_nil] using card_le_two (a := u) (b := v)
  · exact (hp.2 (q.fst_mem_support_of_mem_edges hmem)).elim

omit [DecidableEq V] in
private lemma exists_cons_of_ne_nil' {H : SimpleGraph V} :
    ∀ {u v : V} (w : H.Walk u v), ¬w.Nil →
      ∃ (x : V) (h : H.Adj u x) (w' : H.Walk x v), w = Walk.cons h w'
  | _, _, Walk.nil, h => (h Walk.Nil.nil).elim
  | _, _, Walk.cons h w', _ => ⟨_, h, w', rfl⟩

private lemma disjoint_insidePathCover_externalSegmentSystem {m : ℕ} {P : PathSystem G m}
    {ord' : PathOrdering m} {H : SimpleGraph V} (cov : InsidePathCover P H)
    (extSeg : ExternalSegmentSystem P ord' G) (hCirc : cov.inside.FormsEndpointCircuit ord')
    (hExt_disj : Disjoint P.edgeSet extSeg.edgeSet) :
    Disjoint cov.edgeSet extSeg.edgeSet := by
  rw [Finset.disjoint_left]
  intro e heCov heExt
  obtain ⟨j, hj⟩ := InsidePathCover.mem_edgeSet_iff.mp heCov
  obtain ⟨i, hi⟩ := ExternalSegmentSystem.mem_edgeSet_iff.mp heExt
  induction e with
  | h x y =>
    have hxP : x ∈ P.vertexSet := by
      rw [← cov.support_biUnion, mem_biUnion]
      exact ⟨j, mem_univ _, List.mem_toFinset.mpr ((cov.path j).fst_mem_support_of_mem_edges hj)⟩
    have hyP : y ∈ P.vertexSet := by
      rw [← cov.support_biUnion, mem_biUnion]
      exact ⟨j, mem_univ _, List.mem_toFinset.mpr ((cov.path j).snd_mem_support_of_mem_edges hj)⟩
    have hend_of_seg : ∀ w ∈ (extSeg.seg i).support, w ∈ P.vertexSet →
        w = P.exitVert (ord'.perm i) (ord'.orient (ord'.perm i)) ∨
        w = P.entryVert (ord'.perm (nextFin i)) (ord'.orient (ord'.perm (nextFin i))) :=
      fun w hw hwP ↦ by
        rw [walk_support_mem_iff_of_ne _ (P.outsideEdge_ne_diag ord' i)] at hw
        exact hw.elim Or.inl fun h ↦ h.elim Or.inr fun hint ↦
          (extSeg.interior_disjoint_vertexSet i w hint hwP).elim
    have hx_end := hend_of_seg x ((extSeg.seg i).fst_mem_support_of_mem_edges hi) hxP
    have hy_end := hend_of_seg y ((extSeg.seg i).snd_mem_support_of_mem_edges hi) hyP
    have hxy_ne : x ≠ y := ((cov.path j).adj_of_mem_edges hj).ne
    have he_O : s(x, y) = P.outsideEdge ord' i := by
      rw [PathSystem.outsideEdge_def]
      rcases hx_end with rfl | rfl <;> rcases hy_end with h | h
      · exact (hxy_ne h.symm).elim
      · rw [h]
      · rw [h, Sym2.eq_swap]
      · exact (hxy_ne h.symm).elim
    have hpt_on_j : ∀ w ∈ (cov.path j).support, w ∈ P.endpoints →
        w = cov.inside.firstEnd j ∨ w = cov.inside.secondEnd j := fun w hw hwE ↦ by
      rw [← cov.isPerfect.endpoints_eq, mem_union, mem_image, mem_image] at hwE
      rcases hwE with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · have hkj : k = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (cov.pairwise_disjoint k j hne)
            (List.mem_toFinset.mpr (cov.path k).start_mem_support) (List.mem_toFinset.mpr hw)
        exact Or.inl (by rw [hkj])
      · have hkj : k = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (cov.pairwise_disjoint k j hne)
            (List.mem_toFinset.mpr (cov.path k).end_mem_support) (List.mem_toFinset.mpr hw)
        exact Or.inr (by rw [hkj])
    have hxE := hx_end.elim (fun h ↦ h ▸ P.exitVert_mem_endpoints _ _)
      (fun h ↦ h ▸ P.entryVert_mem_endpoints _ _)
    have hyE := hy_end.elim (fun h ↦ h ▸ P.exitVert_mem_endpoints _ _)
      (fun h ↦ h ▸ P.entryVert_mem_endpoints _ _)
    have he_I : s(x, y) = cov.inside.edge j := by
      rw [InsideMatching.edge_def]
      rcases hpt_on_j x ((cov.path j).fst_mem_support_of_mem_edges hj) hxE with rfl | rfl <;>
        rcases hpt_on_j y ((cov.path j).snd_mem_support_of_mem_edges hj) hyE with h | h
      · exact (hxy_ne h.symm).elim
      · rw [h]
      · rw [h, Sym2.eq_swap]
      · exact (hxy_ne h.symm).elim
    by_cases hm2 : 2 ≤ m
    · obtain ⟨u, v, _, hu_inj, hv_inj, huv_disj, hI_circ, hO_circ⟩ :=
        (InsideMatching.formsEndpointCircuit_def cov.inside ord').mp hCirc
      have hcov_r : ∃ r : Fin m, s(u r, v r) = s(x, y) := by
        have hcard : (Finset.univ.image fun r : Fin m ↦ s(u r, v r)).card = m := by
          rw [card_image_of_injective _ fun r₁ r₂ hEq ↦ by
            rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hu_inj h
            · exact (huv_disj r₁ r₂ h).elim, card_fin]
        have hsub : (Finset.univ.image fun r : Fin m ↦ s(u r, v r)) ⊆ cov.inside.edgeSet :=
          fun f hf ↦ by obtain ⟨r, _, rfl⟩ := mem_image.mp hf; exact hI_circ r
        have heq_set := eq_of_subset_of_card_le hsub (by rw [hcard, cov.isPerfect.card_edgeSet])
        obtain ⟨r, _, hr⟩ := mem_image.mp (heq_set.symm ▸ he_I ▸ cov.inside.edge_mem_edgeSet j)
        exact ⟨r, hr⟩
      have hO_r : ∃ r' : Fin m, s(v r', u (nextFin r')) = s(x, y) := by
        have hcard : (Finset.univ.image fun r : Fin m ↦ s(v r, u (nextFin r))).card = m := by
          rw [card_image_of_injective _ fun r₁ r₂ hEq ↦ by
            rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hv_inj h
            · exact (huv_disj (nextFin r₂) r₁ h.symm).elim, card_fin]
        have hsub : (Finset.univ.image fun r : Fin m ↦ s(v r, u (nextFin r))) ⊆
            P.outsideMatching ord' :=
          fun f hf ↦ by obtain ⟨r, _, rfl⟩ := mem_image.mp hf; exact hO_circ r
        have heq_set := eq_of_subset_of_card_le hsub (by rw [hcard, P.card_outsideMatching ord'])
        obtain ⟨r', _, hr'⟩ :=
          mem_image.mp (heq_set.symm ▸ he_O ▸ P.outsideEdge_mem_outsideMatching ord' i)
        exact ⟨r', hr'⟩
      obtain ⟨r, hr⟩ := hcov_r; obtain ⟨r', hr'⟩ := hO_r
      rcases Sym2.eq_iff.mp (hr.trans hr'.symm) with ⟨h, _⟩ | ⟨h1, h2⟩
      · exact huv_disj r r' h
      · exact nextFin_ne_self hm2 r' ((hv_inj h2).symm.trans (hu_inj h1)).symm
    · have hm1 : m = 1 := by have := i.pos; lia
      subst hm1
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      have hcard_le : (cov.path 0).support.toFinset.card ≤ 2 :=
        walk_support_card_le_two_of_edge_endpoints (cov.path 0) (cov.isPath 0)
          (by rwa [← InsideMatching.edge_def, ← he_I])
      have hv_eq : P.vertexSet = (cov.path 0).support.toFinset := by
        rw [← cov.support_biUnion]; ext w; simp
      have hp0_eq : (P.path 0).support.toFinset = {P.startVert 0, P.endVert 0} := by
        refine (eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact List.mem_toFinset.mpr (P.path 0).start_mem_support
          · exact List.mem_toFinset.mpr (P.path 0).end_mem_support
        · rw [card_pair (P.start_ne_end 0)]
          exact (card_le_card fun w hw ↦
            PathSystem.mem_vertexSet_iff.mpr ⟨0, List.mem_toFinset.mp hw⟩).trans (hv_eq ▸ hcard_le)
      have hlen1 : (P.path 0).length = 1 := by
        have hc : (P.path 0).support.length = 2 := by
          rw [← List.toFinset_card_of_nodup (P.isPath 0).support_nodup, hp0_eq,
            card_pair (P.start_ne_end 0)]
        rw [Walk.length_support] at hc; lia
      obtain ⟨w, h0, q0, hp⟩ :=
        exists_cons_of_ne_nil' (P.path 0) (Walk.not_nil_of_ne (P.start_ne_end 0))
      rw [hp, Walk.length_cons] at hlen1
      cases Walk.length_eq_zero_iff.mp (by lia : q0.length = 0)
      have hpe : s(P.startVert 0, P.endVert 0) ∈ P.edgeSet :=
        PathSystem.mem_edgeSet_iff.mpr ⟨0, PathSystem.mem_pathEdges_iff.mpr (by rw [hp]; simp)⟩
      have he_eq : s(x, y) = s(P.startVert 0, P.endVert 0) := by
        have hor0 : ord'.orient 0 = false := ord'.orient_zero Nat.one_pos
        rw [he_O, PathSystem.outsideEdge_def, Subsingleton.elim (ord'.perm i) 0,
          Subsingleton.elim (ord'.perm (nextFin i)) 0, hor0]
        simp [Sym2.eq_swap]
      exact Finset.disjoint_left.mp hExt_disj (he_eq ▸ hpe) heExt

/-- **Reusing an inside path cover on any full tour in a compatible ordering class (in `⊤`)**
(Section 2.1.1, lines 399–401): given an inside path cover `cov : InsidePathCover P ⊤` strictly
shorter than `P.edgeSet` and any ordering `ord'` with `cov.inside.FormsEndpointCircuit ord'`,
every tour `T ∈ P.orderingClass ord'` in `G` yields a strictly shorter tour `T' : Tour ⊤`. -/
theorem InsidePathCover.reuseOnTopTour {d : Sym2 V → ℝ} {m : ℕ} {P : PathSystem G m}
    (hm : 1 ≤ m) (cov : InsidePathCover P (⊤ : SimpleGraph V))
    (hlt : ∑ e ∈ cov.edgeSet, d e < ∑ e ∈ P.edgeSet, d e)
    {ord' : PathOrdering m} (hCirc : cov.inside.FormsEndpointCircuit ord')
    {T : Tour G} (hT : T ∈ P.orderingClass ord') :
    ∃ T' : Tour (⊤ : SimpleGraph V),
      T'.edgeSet = cov.edgeSet ∪ (T.edgeSet \ P.edgeSet) ∧ T'.length d < T.length d := by
  let _ : Fintype V := T.isHamiltonianCycle.isHamiltonian_tail.fintype
  have hP := (PathSystem.mem_orderingClass_iff.mp hT).1
  obtain ⟨extSeg, hExt⟩ := extractExternalSegmentSystem P hm hT
  have hdisj : Disjoint cov.edgeSet (T.edgeSet \ P.edgeSet) :=
    hExt ▸ disjoint_insidePathCover_externalSegmentSystem cov extSeg hCirc
      (hExt ▸ disjoint_sdiff_self_right)
  let extSegTop : ExternalSegmentSystem P ord' (⊤ : SimpleGraph V) :=
    { seg := fun i ↦ (extSeg.seg i).mapLe le_top
      isPath := fun i ↦ (extSeg.isPath i).map Function.injective_id
      interior_disjoint_vertexSet := fun i v hv ↦
        extSeg.interior_disjoint_vertexSet i v (by simpa using hv)
      interior_pairwise_disjoint := fun i₁ i₂ hne ↦ by
        simpa using extSeg.interior_pairwise_disjoint i₁ i₂ hne
      cover_univ := fun v ↦ by simpa using extSeg.cover_univ v }
  have hExtTop : extSegTop.edgeSet = T.edgeSet \ P.edgeSet := by
    rw [← hExt]; ext e; simp [ExternalSegmentSystem.mem_edgeSet_iff, extSegTop]
  obtain ⟨T', hT'⟩ :=
    gluePathCoverAndExternalSegments hm T.three_le_card_verts cov extSegTop hCirc
  rw [hExtTop] at hT'
  refine ⟨T', hT', ?_⟩
  rw [Tour.length_def, hT', sum_union hdisj, Tour.length_def]
  linarith [sum_sdiff hP (f := d)]

/-- **Reusing an inside path cover in `G`** whenever all edges of `cov` lie in `G.edgeSet`. -/
theorem InsidePathCover.reuseOnGraphTour {d : Sym2 V → ℝ} {m : ℕ} {P : PathSystem G m}
    (hm : 1 ≤ m) (cov : InsidePathCover P (⊤ : SimpleGraph V))
    (hG : ∀ e ∈ cov.edgeSet, e ∈ G.edgeSet)
    (hlt : ∑ e ∈ cov.edgeSet, d e < ∑ e ∈ P.edgeSet, d e)
    {ord' : PathOrdering m} (hCirc : cov.inside.FormsEndpointCircuit ord')
    {T : Tour G} (hT : T ∈ P.orderingClass ord') :
    ∃ T' : Tour G,
      T'.edgeSet = cov.edgeSet ∪ (T.edgeSet \ P.edgeSet) ∧ T'.length d < T.length d := by
  obtain ⟨T', hEdges, hlt'⟩ := cov.reuseOnTopTour hm hlt hCirc hT
  have hT'G : ∀ e ∈ T'.edgeSet, e ∈ G.edgeSet := fun e he ↦ by
    rw [hEdges, mem_union, mem_sdiff] at he
    exact he.elim (hG e) fun h ↦ T.mem_graph_edgeSet_of_mem_edgeSet h.1
  exact ⟨T'.transfer G hT'G, by simpa using hEdges, by simpa using hlt'⟩

/-- **Compressed-tour cover incompatibility theorem** (Section 2.1.1, lines 382–410): under the
standing assumption `ContainsAllOptimalTours G d`, if every path ordering `ord' : PathOrdering m`
is covered by some compressed-tour $k$-opt move (deleting only edges of `P.edgeSetSub`) via
endpoint-circuit compatibility, then `P.edgeSet` is incompatible with TSP optimality in `(G, d)`.
-/
theorem isIncompatible_of_compressedTours_covered {d : Sym2 V → ℝ} {m : ℕ} {P : PathSystem G m}
    (hAll : ContainsAllOptimalTours G d) (hm : 1 ≤ m) (h3 : 3 ≤ P.vertexSet.card)
    (hCov : ∀ ord' : PathOrdering m,
      ∃ (ord : PathOrdering m) (k : ℕ)
        (mov : KOptMove (⊤ : SimpleGraph ↥P.vertexSet) (inducedDist d) k
          (P.compressedTour hm h3 ord)),
        mov.deleted ⊆ P.edgeSetSub ∧
        ∃ cov : InsidePathCover P (⊤ : SimpleGraph V),
          cov.edgeSet =
            (P.edgeSet \ mov.deleted.image (Sym2.map Subtype.val)) ∪
              mov.added.image (Sym2.map Subtype.val) ∧
          cov.inside.FormsEndpointCircuit ord') :
    IsIncompatible G d P.edgeSet := by
  refine isIncompatible_of_exists_shorter_top_tour hAll fun T hP ↦ ?_
  obtain ⟨ord, k, mov, hdel, cov, hCovEq, hCirc'⟩ := hCov (T.pathOrdering P)
  obtain ⟨cov₀, _, hCov₀Eq, hlt₀⟩ := extractInsidePathCover_of_compressedMove hm h3 mov hdel
  have hlt : ∑ e ∈ cov.edgeSet, d e < ∑ e ∈ P.edgeSet, d e := by rwa [hCovEq, ← hCov₀Eq]
  obtain ⟨T', _, hlt'⟩ := cov.reuseOnTopTour hm hlt hCirc' (P.mem_orderingClass_self hP)
  exact ⟨T', hlt'⟩

private lemma mem_foldl_filter {α β : Type*}
    (l : List α) (p : α → β → Prop) [∀ a, DecidablePred (p a)]
    (init : Finset β) (x : β) :
    x ∈ l.foldl (fun rem a ↦ rem.filter (p a)) init ↔ x ∈ init ∧ ∀ a ∈ l, p a x := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, mem_filter, List.mem_cons, forall_eq_or_imp]
    tauto

/-- The worklist of remaining uncovered path orderings after sequentially pruning all outside
matchings forming an endpoint circuit with each inside path cover in `covers` (Section 2.1.1,
lines 409–410). -/
noncomputable def remainingOrderings {m : ℕ} {P : PathSystem G m} {H : SimpleGraph V}
    (covers : List (InsidePathCover P H)) : Finset (PathOrdering m) := by
  classical
  exact covers.foldl
    (fun rem cov ↦ rem.filter fun ord ↦ ¬cov.inside.FormsEndpointCircuit ord) Finset.univ

@[simp, grind =]
lemma mem_remainingOrderings_iff {m : ℕ} {P : PathSystem G m} {H : SimpleGraph V}
    {covers : List (InsidePathCover P H)} {ord : PathOrdering m} :
    ord ∈ remainingOrderings covers ↔ ∀ cov ∈ covers, ¬cov.inside.FormsEndpointCircuit ord := by
  classical
  simpa [remainingOrderings] using
    mem_foldl_filter covers (fun cov o ↦ ¬cov.inside.FormsEndpointCircuit o) Finset.univ ord

/-- **Section 2.1.1 worklist pruning soundness** (lines 409–410): starting from the full list of
$2^{m-1}(m-1)!$ path orderings, if pruning all orderings compatible with each shorter inside path
cover in `covers` empties the worklist (`remainingOrderings covers = ∅`), then `P.edgeSet` is
incompatible with TSP optimality in `(G, d)` (under `ContainsAllOptimalTours G d`). -/
theorem isIncompatible_of_insideMatchingCoverList {d : Sym2 V → ℝ} {m : ℕ} {P : PathSystem G m}
    (hAll : ContainsAllOptimalTours G d) (hm : 1 ≤ m)
    (covers : List (InsidePathCover P (⊤ : SimpleGraph V)))
    (hShorter : ∀ cov ∈ covers, ∑ e ∈ cov.edgeSet, d e < ∑ e ∈ P.edgeSet, d e)
    (hEmpty : remainingOrderings covers = ∅) :
    IsIncompatible G d P.edgeSet := by
  refine isIncompatible_of_exists_shorter_top_tour hAll fun T hP ↦ ?_
  have hnot : T.pathOrdering P ∉ remainingOrderings covers := by rw [hEmpty]; simp
  rw [mem_remainingOrderings_iff, not_forall] at hnot
  obtain ⟨cov, hcov⟩ := hnot
  rw [not_imp, not_not] at hcov
  obtain ⟨T', _, hlt⟩ :=
    cov.reuseOnTopTour hm (hShorter cov hcov.1) hcov.2 (P.mem_orderingClass_self hP)
  exact ⟨T', hlt⟩

end CompressedTourReuse

/-! ### Part 3: Section 2.1.3 brute-force small $k$-opt search (`k ∈ {3, 4, 5}` deleting `e`) -/

section BruteForceSmallKOpt

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Existence of a local $k$-opt move for `T` deleting only edges in `F` and specifically deleting
the target edge `e` (Section 2.1.3, lines 457–458). -/
def HasLocalKOptMoveDeleting (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ)
    (F : Finset (Sym2 V)) (e : Sym2 V) (T : Tour G) : Prop :=
  ∃ mov : KOptMove G d k T, mov.deleted ⊆ F ∧ e ∈ mov.deleted

lemma hasLocalKOptMoveDeleting_def (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ)
    (F : Finset (Sym2 V)) (e : Sym2 V) (T : Tour G) :
    HasLocalKOptMoveDeleting G d k F e T ↔
      ∃ mov : KOptMove G d k T, mov.deleted ⊆ F ∧ e ∈ mov.deleted := Iff.rfl

/-- Brute-force small $k$-opt search coverage ($k \in \{3, 4, 5\}$) restricting to moves that delete
the target edge `e` (Section 2.1.3, lines 457–458). -/
def bruteForceSmallKOptCovered (G : SimpleGraph V) (d : Sym2 V → ℝ)
    (F : Finset (Sym2 V)) (e : Sym2 V) (T : Tour G) : Prop :=
  HasLocalKOptMoveDeleting G d 3 F e T ∨
    HasLocalKOptMoveDeleting G d 4 F e T ∨
    HasLocalKOptMoveDeleting G d 5 F e T

lemma bruteForceSmallKOptCovered_def (G : SimpleGraph V) (d : Sym2 V → ℝ)
    (F : Finset (Sym2 V)) (e : Sym2 V) (T : Tour G) :
    bruteForceSmallKOptCovered G d F e T ↔
      HasLocalKOptMoveDeleting G d 3 F e T ∨
        HasLocalKOptMoveDeleting G d 4 F e T ∨
        HasLocalKOptMoveDeleting G d 5 F e T := Iff.rfl

/-- **Soundness of brute-force small $k$-opt search** (Section 2.1.3, lines 454–459): if every
tour containing `F` admits a local $3$-, $4$-, or $5$-opt move deleting the target edge `e`, then
`F` is incompatible with TSP optimality in `(G, d)`. -/
theorem isIncompatible_of_bruteForceSmallKOpt {d : Sym2 V → ℝ} {F : Finset (Sym2 V)} {e : Sym2 V}
    (hCov : ∀ T : Tour G, F ⊆ T.edgeSet → bruteForceSmallKOptCovered G d F e T) :
    IsIncompatible G d F := by
  rw [isIncompatible_iff]
  intro T hT hF
  rcases hCov T hF with ⟨mov, _, _⟩ | ⟨mov, _, _⟩ | ⟨mov, _, _⟩
  · exact mov.not_isOptimal hT
  · exact mov.not_isOptimal hT
  · exact mov.not_isOptimal hT

/-- Whenever `5 ≤ F.card`, brute-force small $k$-opt coverage ($k \in \{3, 4, 5\}$) implies
`IsNowhereKOptimal G d 5 F` via move padding. -/
theorem isNowhereKOptimal_five_of_bruteForceSmallKOpt {d : Sym2 V → ℝ} {F : Finset (Sym2 V)}
    {e : Sym2 V} (h5 : 5 ≤ F.card)
    (hCov : ∀ T : Tour G, F ⊆ T.edgeSet → bruteForceSmallKOptCovered G d F e T) :
    IsNowhereKOptimal G d 5 F := by
  intro T hF
  rcases hCov T hF with ⟨mov, hdel, _⟩ | ⟨mov, hdel, _⟩ | ⟨mov, hdel, _⟩
  · obtain ⟨mov', hdel', _⟩ := mov.exists_padTo_subset hF hdel (by lia) h5; exact ⟨mov', hdel'⟩
  · obtain ⟨mov', hdel', _⟩ := mov.exists_padTo_subset hF hdel (by lia) h5; exact ⟨mov', hdel'⟩
  · exact ⟨mov, hdel⟩

end BruteForceSmallKOpt

/-! ### Part 4: Section 5.1.2 order-specific Tutte moves and $2m$ ordering extensions -/

section OrderSpecificTutte

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
private lemma walk_snd_copy' {H : SimpleGraph V} {u v u' v' : V}
    (w : H.Walk u v) (hu : u = u') (hv : v = v') : (w.copy hu hv).snd = w.snd := by
  subst hu hv; rfl

/-- Extending a path system `P : PathSystem G m` by adjoining a new vertex-disjoint simple path
`p_new : G.Walk s_new t_new` as path index `Fin.last m`. -/
def PathSystem.extendPath {m : ℕ} (P : PathSystem G m) {s_new t_new : V} (hne : s_new ≠ t_new)
    (p_new : G.Walk s_new t_new) (hp_new : p_new.IsPath)
    (hdisj : ∀ i : Fin m, Disjoint (P.path i).support.toFinset p_new.support.toFinset) :
    PathSystem G (m + 1) where
  startVert i := if h : i.val < m then P.startVert ⟨i.val, h⟩ else s_new
  endVert i := if h : i.val < m then P.endVert ⟨i.val, h⟩ else t_new
  start_ne_end i := by
    split_ifs with h
    · exact P.start_ne_end ⟨i.val, h⟩
    · exact hne
  path i :=
    if h : i.val < m then (P.path ⟨i.val, h⟩).copy (by simp [h]) (by simp [h])
    else p_new.copy (by simp [h]) (by simp [h])
  isPath i := by
    split_ifs with h
    · exact (Walk.isPath_copy _ _ _).mpr (P.isPath ⟨i.val, h⟩)
    · exact (Walk.isPath_copy _ _ _).mpr hp_new
  pairwise_disjoint_support i j hij := by
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simpa [hi, hj] using P.pairwise_disjoint_support ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := m)) h)))
    · simpa [hi, hj] using hdisj ⟨i.val, hi⟩
    · simpa [hi, hj] using (hdisj ⟨j.val, hj⟩).symm
    · exact (hij (Fin.ext (by have := i.isLt; have := j.isLt; lia))).elim

@[simp, grind =]
lemma PathSystem.startVert_extendPath_castSucc {m : ℕ} (P : PathSystem G m) {s_new t_new : V}
    (hne : s_new ≠ t_new) (p_new : G.Walk s_new t_new) (hp_new : p_new.IsPath)
    (hdisj : ∀ i : Fin m, Disjoint (P.path i).support.toFinset p_new.support.toFinset) (i : Fin m) :
    (P.extendPath hne p_new hp_new hdisj).startVert i.castSucc = P.startVert i := by
  simp [PathSystem.extendPath, i.isLt]

@[simp, grind =]
lemma PathSystem.endVert_extendPath_castSucc {m : ℕ} (P : PathSystem G m) {s_new t_new : V}
    (hne : s_new ≠ t_new) (p_new : G.Walk s_new t_new) (hp_new : p_new.IsPath)
    (hdisj : ∀ i : Fin m, Disjoint (P.path i).support.toFinset p_new.support.toFinset) (i : Fin m) :
    (P.extendPath hne p_new hp_new hdisj).endVert i.castSucc = P.endVert i := by
  simp [PathSystem.extendPath, i.isLt]

theorem PathSystem.edgeSet_extendPath {m : ℕ} (P : PathSystem G m) {s_new t_new : V}
    (hne : s_new ≠ t_new) (p_new : G.Walk s_new t_new) (hp_new : p_new.IsPath)
    (hdisj : ∀ i : Fin m, Disjoint (P.path i).support.toFinset p_new.support.toFinset) :
    (P.extendPath hne p_new hp_new hdisj).edgeSet = P.edgeSet ∪ p_new.edges.toFinset := by
  ext e
  simp only [PathSystem.mem_edgeSet_iff, PathSystem.mem_pathEdges_iff, mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi⟩
    dsimp only [PathSystem.extendPath] at hi
    split_ifs at hi with h
    · exact Or.inl ⟨⟨i.val, h⟩, by simpa using hi⟩
    · exact Or.inr (by simpa using hi)
  · rintro (⟨j, hj⟩ | hnew)
    · refine ⟨j.castSucc, ?_⟩
      dsimp only [PathSystem.extendPath]; simp [j.isLt, hj]
    · refine ⟨Fin.last m, ?_⟩
      dsimp only [PathSystem.extendPath]; simp [hnew]

private lemma perm_eq_of_strictMono_comp {m : ℕ} {f : Fin m → ℕ} (hf : Function.Injective f)
    {σ₁ σ₂ : Equiv.Perm (Fin m)} (h₁ : Monotone (f ∘ σ₁)) (h₂ : Monotone (f ∘ σ₂)) :
    σ₁ = σ₂ := by
  have hsm₁ : StrictMono (f ∘ σ₁) := h₁.strictMono_of_injective (hf.comp σ₁.injective)
  have hsm₂ : StrictMono (f ∘ σ₂) := h₂.strictMono_of_injective (hf.comp σ₂.injective)
  have hτ_sm : StrictMono (σ₂.trans σ₁.symm) := fun a b hab ↦ by
    by_contra hle
    have h1 : f (σ₁ (σ₁.symm (σ₂ b))) ≤ f (σ₁ (σ₁.symm (σ₂ a))) := h₁ (not_lt.mp hle)
    simp only [Equiv.apply_symm_apply] at h1
    exact not_le_of_gt (hsm₂ hab) h1
  have hτ_inv_sm : StrictMono (σ₁.trans σ₂.symm) := fun a b hab ↦ by
    by_contra hle
    have h1 : f (σ₂ (σ₂.symm (σ₁ b))) ≤ f (σ₂ (σ₂.symm (σ₁ a))) := h₂ (not_lt.mp hle)
    simp only [Equiv.apply_symm_apply] at h1
    exact not_le_of_gt (hsm₁ hab) h1
  have hle_id : ∀ (g : Equiv.Perm (Fin m)), StrictMono g → ∀ i : Fin m, i ≤ g i := by
    intro g hg i
    suffices ∀ n : ℕ, ∀ (j : Fin m), j.val = n → j ≤ g j from this i.val i rfl
    intro n; induction n with
    | zero => intro j hj; rw [Fin.le_def, hj]; exact Nat.zero_le _
    | succ n ih =>
      intro j hj
      let j' : Fin m := ⟨n, by have := j.isLt; lia⟩
      have h1 : j' < j := by rw [Fin.lt_def]; simp [j', hj]
      have h2 := ih j' rfl
      have h3 : g j' < g j := hg h1
      rw [Fin.le_def]; have : n ≤ (g j').val := h2; have : (g j').val < (g j).val := h3; lia
  apply Equiv.ext; intro i
  have hA : i ≤ σ₁.symm (σ₂ i) := hle_id _ hτ_sm i
  have hB : σ₁.symm (σ₂ i) ≤ σ₂.symm (σ₁ (σ₁.symm (σ₂ i))) := hle_id _ hτ_inv_sm (σ₁.symm (σ₂ i))
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hB
  exact ((Equiv.symm_apply_eq σ₁).mp (le_antisymm hB hA)).symm

/-- **Path-ordering restriction theorem** (Section 5.1.2, lines 1004–1005): for any tour `T`
and extended path system `P_ext = P.extendPath ...` ($m \ge 1$), restricting
`T.pathOrdering P_ext` to the first $m$ paths recovers `T.pathOrdering P` exactly. -/
theorem PathSystem.pathOrdering_restrict_eq {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    {s_new t_new : V} (hne : s_new ≠ t_new) (p_new : G.Walk s_new t_new) (hp_new : p_new.IsPath)
    (hdisj : ∀ i : Fin m, Disjoint (P.path i).support.toFinset p_new.support.toFinset)
    (T : Tour G) :
    (T.pathOrdering (P.extendPath hne p_new hp_new hdisj)).restrict hm = T.pathOrdering P := by
  let P_ext := P.extendPath hne p_new hp_new hdisj
  have h0m : 0 < m := hm
  have hs0 : P_ext.startVert ⟨0, Nat.succ_pos m⟩ = P.startVert ⟨0, h0m⟩ := by
    simp [P_ext, PathSystem.extendPath, h0m]
  have hp0_snd : (P_ext.path ⟨0, Nat.succ_pos m⟩).snd = (P.path ⟨0, h0m⟩).snd := by
    simp only [P_ext, PathSystem.extendPath, h0m, ↓reduceDIte]
    exact walk_snd_copy' (P.path ⟨0, h0m⟩) _ _
  have hcan : T.canonicalFor P_ext = T.canonicalFor P := by
    rw [Tour.canonicalFor_def, Tour.canonicalFor_def,
      dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
      dite_eq_left_of_eq_true (eq_true h0m), hp0_snd, hs0]
  have hvis : ∀ v : V, T.visitIndex P_ext v = T.visitIndex P v := fun v ↦ by
    rw [Tour.visitIndex_def, Tour.visitIndex_def, hcan]
  have hkey : ∀ j : Fin m, T.pathOrderKey P_ext j.castSucc = T.pathOrderKey P j := fun j ↦ by
    rw [Tour.pathOrderKey_def, Tour.pathOrderKey_def]
    simp [hvis, P_ext]
  apply PathOrdering.ext
  · have hkey_inj : Function.Injective (T.pathOrderKey P) := by
      intro i j hEq
      by_cases hi0 : i.val = 0
      · have hj0 : j.val = 0 := by
          have : T.pathOrderKey P j = 0 := by rw [← hEq, Tour.pathOrderKey_def]; simp [hi0]
          exact (T.pathOrderKey_eq_zero_iff P j).mp this
        exact Fin.ext (hi0.trans hj0.symm)
      · have hj0 : j.val ≠ 0 := fun h0 ↦ hi0 ((T.pathOrderKey_eq_zero_iff P i).mp
          (hEq.trans ((T.pathOrderKey_eq_zero_iff P j).mpr h0)))
        rw [Tour.pathOrderKey_def, Tour.pathOrderKey_def,
          ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim] at hEq
        have hmin : min (T.visitIndex P (P.startVert i)) (T.visitIndex P (P.endVert i)) =
            min (T.visitIndex P (P.startVert j)) (T.visitIndex P (P.endVert j)) := by lia
        have hvis_inj : Function.Injective (T.visitIndex P) := fun u v huv ↦ by
          rw [Tour.visitIndex_def, Tour.visitIndex_def] at huv
          exact (List.idxOf_inj ((T.canonicalFor P).isHamiltonianCycle.mem_support u)).mp huv
        have hcase : ∀ a b : V, a ∈ (P.path i).support → b ∈ (P.path j).support →
            T.visitIndex P a = T.visitIndex P b → i = j := fun a b ha hb h ↦
          P.mem_path_support_unique ha (hvis_inj h ▸ hb)
        rcases min_choice (T.visitIndex P (P.startVert i)) (T.visitIndex P (P.endVert i)) with
          h1 | h1 <;>
        rcases min_choice (T.visitIndex P (P.startVert j)) (T.visitIndex P (P.endVert j)) with
          h2 | h2
        · exact hcase _ _ (P.path i).start_mem_support (P.path j).start_mem_support
            (h1.symm.trans (hmin.trans h2))
        · exact hcase _ _ (P.path i).start_mem_support (P.path j).end_mem_support
            (h1.symm.trans (hmin.trans h2))
        · exact hcase _ _ (P.path i).end_mem_support (P.path j).start_mem_support
            (h1.symm.trans (hmin.trans h2))
        · exact hcase _ _ (P.path i).end_mem_support (P.path j).end_mem_support
            (h1.symm.trans (hmin.trans h2))
    refine perm_eq_of_strictMono_comp hkey_inj ?_ (by
      rw [Tour.perm_pathOrdering]; exact Tuple.monotone_sort (T.pathOrderKey P))
    intro i j hij
    change T.pathOrderKey P (((T.pathOrdering P_ext).restrict hm).perm i) ≤
      T.pathOrderKey P (((T.pathOrdering P_ext).restrict hm).perm j)
    rw [← hkey, ← hkey, PathOrdering.castSucc_perm_restrict, PathOrdering.castSucc_perm_restrict,
      Tour.perm_pathOrdering]
    exact Tuple.monotone_sort (T.pathOrderKey P_ext)
      ((Fin.strictMono_succAbove _).monotone hij)
  · funext j
    simp [PathOrdering.orient_restrict, Tour.orient_pathOrdering, hvis, P_ext]

/-- **Section 5.1.2 order-specific Tutte moves soundness** (lines 998–1006): given a path system
`P : PathSystem G m` ($m \ge 1$) and a set `failed : Finset (PathOrdering m)` of failed path
orderings, suppose every tour in every non-failed class `ord ∉ failed` is non-optimal, and for each
failed ordering `ord ∈ failed` there is a Tutte move `v : V` such that every Hamilton reveal
`H ∈ hamiltonReveals G P.edgeSet v` either yields an incompatible edge set `P.edgeSet ∪ H`, or
extends `P` by a vertex-disjoint path `p_new` (with `P_ext.edgeSet = P.edgeSet ∪ H`) whose `2 * m`
extended orderings `{ord' // ord'.restrict hm = ord}` contain no optimal tours. Then `P.edgeSet`
is incompatible with TSP optimality in `(G, d)`. -/
theorem isIncompatible_of_orderSpecificTutteMoves [Fintype V] [DecidableRel G.Adj]
    {d : Sym2 V → ℝ} {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    (failed : Finset (PathOrdering m))
    (hNonFailed : ∀ ord : PathOrdering m, ord ∉ failed →
      ∀ T ∈ P.orderingClass ord, ¬T.IsOptimal d)
    (hFailed : ∀ ord ∈ failed, ∃ v : V, ∀ H ∈ hamiltonReveals G P.edgeSet v,
      IsIncompatible G d (P.edgeSet ∪ H) ∨
      ∃ (s_new t_new : V) (hne : s_new ≠ t_new) (p_new : G.Walk s_new t_new)
        (hp_new : p_new.IsPath)
        (hdisj : ∀ i : Fin m, Disjoint (P.path i).support.toFinset p_new.support.toFinset),
        (P.extendPath hne p_new hp_new hdisj).edgeSet = P.edgeSet ∪ H ∧
        ∀ ord' : PathOrdering (m + 1), ord'.restrict hm = ord →
          ∀ T ∈ (P.extendPath hne p_new hp_new hdisj).orderingClass ord', ¬T.IsOptimal d) :
    IsIncompatible G d P.edgeSet := by
  rw [isIncompatible_iff]
  intro T hOpt hP
  by_cases hfail : T.pathOrdering P ∈ failed
  · obtain ⟨v, hv⟩ := hFailed (T.pathOrdering P) hfail
    obtain ⟨H, hH, hFH⟩ := exists_hamiltonReveal_subset_tour T hP v
    rcases hv H hH with hInc | ⟨s_new, t_new, hne, p_new, hp_new, hdisj, hExtEq, hExtCov⟩
    · exact isIncompatible_iff.mp hInc T hOpt hFH
    · let P_ext := P.extendPath hne p_new hp_new hdisj
      have hExtSub : P_ext.edgeSet ⊆ T.edgeSet := hExtEq ▸ hFH
      have hres := P.pathOrdering_restrict_eq hm hne p_new hp_new hdisj T
      exact hExtCov (T.pathOrdering P_ext) hres T (P_ext.mem_orderingClass_self hExtSub) hOpt
  · exact hNonFailed (T.pathOrdering P) hfail T (P.mem_orderingClass_self hP) hOpt

end OrderSpecificTutte

/-! ### Part 5: Hamilton-Tutte winning trees with nowhere $k$-optimal leaves -/

section HTGameTreeNowhereKOptimal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Winning Hamilton-Tutte strategy with threshold-compliant nowhere $k$-optimal leaves**
(Section 1.3, lines 248–267; Section 2.3, lines 494–502): if every initial $e$-centered path edge
set `F₀ ∈ centeredPathWitnessFamily G e t` (`1 ≤ t < Fintype.card V`) is the root of a valid
Hamilton-Tutte game tree whose nodes all satisfy `cfg.WithinThreshold F (numPaths F)` and whose
leaves are all nowhere $k$-optimal in `(G, d)`, then the union of leaf edge sets is an
`e`-witness family of threshold-compliant nowhere $k$-optimal edge sets, and `e` is eliminated from
`(G, d)`. -/
theorem isEliminatedEdge_of_winning_htGameTrees_nowhereKOpt {d : Sym2 V → ℝ} {e : Sym2 V}
    {t k : ℕ} (cfg : HTThresholdConfig) (numPaths : Finset (Sym2 V) → ℕ)
    (ht₁ : 1 ≤ t) (ht₂ : t < Fintype.card V)
    (trees : Finset (Sym2 V) → HTGameTree V)
    (hRoot : ∀ F₀ ∈ centeredPathWitnessFamily G e t, (trees F₀).rootEdgeSet = F₀)
    (hValid : ∀ F₀ ∈ centeredPathWitnessFamily G e t, (trees F₀).IsValidFor G)
    (hThresh : ∀ F₀ ∈ centeredPathWitnessFamily G e t,
      (trees F₀).AllBelowThreshold fun F ↦ cfg.WithinThreshold F (numPaths F))
    (hLeaves : ∀ F₀ ∈ centeredPathWitnessFamily G e t,
      ∀ F ∈ (trees F₀).leafEdgeSets, IsNowhereKOptimal G d k F) :
    ∃ Q : Finset (Finset (Sym2 V)),
      IsEdgeWitnessFamily G e Q ∧
      (∀ F ∈ Q, cfg.WithinThreshold F (numPaths F)) ∧
      (∀ F ∈ Q, IsNowhereKOptimal G d k F) ∧
      IsEliminatedEdge G d e := by
  refine ⟨(centeredPathWitnessFamily G e t).biUnion (fun F₀ ↦ (trees F₀).leafEdgeSets),
    isEdgeWitnessFamily_biUnion_leafEdgeSets ht₁ ht₂ trees hRoot hValid,
    fun F hF ↦ ?_, fun F hF ↦ ?_,
    isEliminatedEdge_of_winning_htGameTrees ht₁ ht₂ trees hRoot hValid
      fun F₀ hF₀ F hF ↦ isIncompatible_of_isNowhereKOptimal (hLeaves F₀ hF₀ F hF)⟩
  · obtain ⟨F₀, hF₀, hFL⟩ := mem_biUnion.mp hF
    exact (hThresh F₀ hF₀).of_mem_leafEdgeSets hFL
  · obtain ⟨F₀, hF₀, hFL⟩ := mem_biUnion.mp hF
    exact hLeaves F₀ hF₀ F hFL

end HTGameTreeNowhereKOptimal

end Papers.arxiv_2307_07054
