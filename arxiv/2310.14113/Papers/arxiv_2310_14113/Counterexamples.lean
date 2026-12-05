module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Vitercik, Manolis Zampetakis, David
   Zhang, "Sorting from Crowdsourced Comparisons using Expert Verifications", arXiv:2310.14113,
   https://arxiv.org/abs/2310.14113. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14113.Analysis

import Mathlib.Tactic.Linarith

/-!
# Parametric Counterexamples to Literal `CandidateSort` (`arXiv:2310.14113`)

Constructive, kernel-verified disproofs on standard Lean axioms for the literal control flow of
Algorithm 1 (`StepPolicy.literal`, `main.tex:244-274,311-318`) and the missing $\nu_+ + \nu_- < n$
boundary hypothesis in Theorem 3.6 (`main.tex:388-396`):

1. **Algorithm 1 (`StepPolicy.literal`) single-edge explosion**: on `n = 2δ + 1`, `ν_+ = ν_- = δ`
   (`δ ≥ 3`), switching a single two-cycle `{u, v}` (even in the correct ground-truth direction
   `u → v`) causes literal `CandidateSort` to enter a zero-threshold descending round while `A`
   holds two candidates, dumping `δ + 2 - v` unsorted elements into an empty heap in one round.
   This refutes Proposition 3.5 (`app(G) ≤ app(H) + 2k`) and Theorem 3.6 (`O(k)` verifications
   and `∑ log c_t = O(k)`) for `StepPolicy.literal`, and drives the JND expectation disproof in
   `JND.lean`.
2. **Theorem 3.6 boundary condition**: without $\nu_+ + \nu_- < n$, even at $k = 0$ on
   `canonicalNuAmbiguousGraph n (n - 1)` ($n \ge 2$), both policies spend at least $n - 1$
   verifications and $\log n$ log-heap cost.

Concrete `n = 6, ν = 2` counterexamples to literal Lemma 3.4 and pairwise Proposition 3.5 live in
`Papers.arxiv_2310_14113.FiniteCounterexamples`.

## Main definitions

* `Papers.arxiv_2310_14113.canonicalCmp`: exact oracle for `canonicalVal n`.
* `Papers.arxiv_2310_14113.switchListGraph`: graph obtained from `canonicalNuAmbiguousGraph n ν`
  by switching a list of two-cycles to simple edges.
* `Papers.arxiv_2310_14113.singleEdgeGraph`: graph obtained by switching a single two-cycle
  `{u, v}` to `u → v`.

## Main results

* `Papers.arxiv_2310_14113.literalCandidateSort_singleEdge_explosion`: exact parametric lower
  bound (`≥ δ + 2 - v` verifications, `≥ δ + 2 - v` universal heap-insertion comparisons,
  `≥ (2δ + 1) + (δ + 2 - v)` appearances, and `≥ log(δ + 2 - v)` log-heap sum) for `k = 1`.
* `Papers.arxiv_2310_14113.prop_monotonicity_upper_counterexample_literal` and
  `Papers.arxiv_2310_14113.thm_general_result_counterexample_literal`: disproofs of literal
  Proposition 3.5 and Theorem 3.6 for `StepPolicy.literal`.
* `Papers.arxiv_2310_14113.thm_general_result_nu_boundary_counterexample`: necessity of
  $\nu_+ + \nu_- < n$ in Theorem 3.6 for both policies.
-/

public section

namespace Papers.arxiv_2310_14113

section SwitchGraphHelpers

/-- Exact ground-truth comparison oracle for `canonicalVal n`. -/
def canonicalCmp (n : ℕ) (a b : Fin n) : Bool :=
  decide (a < b)

/-- `canonicalCmp n` agrees with the strict inequality on `canonicalVal n`. -/
theorem canonicalCmp_spec (n : ℕ) (a b : Fin n) :
    canonicalCmp n a b = decide (canonicalVal n a < canonicalVal n b) := by
  simp [canonicalCmp, (canonicalVal_strictMono n).lt_iff_lt]

/-- Graph obtained from `canonicalNuAmbiguousGraph n ν` by switching each ordered pair `(u, v)` in
`es` from a two-cycle `{u, v}` to a simple edge `u → v` (deleting the reverse edge `(v, u)`). -/
def switchListGraph (n ν : ℕ) (es : List (Fin n × Fin n)) : Digraph (Fin n) where
  Adj i j := (canonicalNuAmbiguousGraph n ν).Adj i j ∧ (j, i) ∉ es

/-- Computable decidability of adjacency in `switchListGraph`. -/
instance instDecidableRelSwitchListGraph (n ν : ℕ) (es : List (Fin n × Fin n)) :
    DecidableRel (switchListGraph n ν es).Adj := fun i j ↦
  inferInstanceAs (Decidable ((canonicalNuAmbiguousGraph n ν).Adj i j ∧ (j, i) ∉ es))

/-- Adjacency characterization for `switchListGraph`. -/
theorem switchListGraph_adj (n ν : ℕ) (es : List (Fin n × Fin n)) (i j : Fin n) :
    (switchListGraph n ν es).Adj i j ↔
      (canonicalNuAmbiguousGraph n ν).Adj i j ∧ (j, i) ∉ es :=
  Iff.rfl

/-- Graph obtained from `canonicalNuAmbiguousGraph n ν` by switching a single two-cycle `{u, v}` to
the simple edge `u → v`. -/
abbrev singleEdgeGraph (n ν : ℕ) (u v : Fin n) : Digraph (Fin n) :=
  switchListGraph n ν [(u, v)]

/-- Adjacency characterization for `singleEdgeGraph`. -/
theorem singleEdgeGraph_adj (n ν : ℕ) (u v i j : Fin n) :
    (singleEdgeGraph n ν u v).Adj i j ↔
      (canonicalNuAmbiguousGraph n ν).Adj i j ∧ (j, i) ≠ (u, v) := by
  simp [switchListGraph_adj]

private lemma switchListGraph_tournament {n ν : ℕ} {es : List (Fin n × Fin n)}
    (hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν)
    (hasym : ∀ p ∈ es, (p.2, p.1) ∉ es) :
    IsCompleteTournament (switchListGraph n ν es) := by
  have hH := isNuAmbiguous_canonicalNuAmbiguousGraph n ν
  refine ⟨fun x h ↦ hH.tournament.loopless x h.1, fun x y hxy ↦ ?_⟩
  by_cases hxy_in : (x, y) ∈ es
  · exact Or.inl ⟨((isTwoCycle_iff _ _ _).1
      ((canonicalNuAmbiguousGraph_isTwoCycle_iff n ν x y).2 (hvalid (x, y) hxy_in))).2.1,
      hasym (x, y) hxy_in⟩
  · by_cases hyx_in : (y, x) ∈ es
    · exact Or.inr ⟨((isTwoCycle_iff _ _ _).1
        ((canonicalNuAmbiguousGraph_isTwoCycle_iff n ν y x).2 (hvalid (y, x) hyx_in))).2.1,
        hasym (y, x) hyx_in⟩
    · rcases hH.tournament.complete x y hxy with h | h
      · exact Or.inl ⟨h, hyx_in⟩
      · exact Or.inr ⟨h, hxy_in⟩

private lemma switchListGraph_isSimpleEdge_iff {n ν : ℕ} {es : List (Fin n × Fin n)}
    (hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν)
    (hasym : ∀ p ∈ es, (p.2, p.1) ∉ es) (i j : Fin n) :
    IsSimpleEdge (switchListGraph n ν es) i j ↔
      IsSimpleEdge (canonicalNuAmbiguousGraph n ν) i j ∨ (i, j) ∈ es := by
  rw [isSimpleEdge_iff, isSimpleEdge_iff, switchListGraph_adj, switchListGraph_adj]
  constructor
  · rintro ⟨⟨hij, _⟩, hnot⟩
    by_cases hji : (canonicalNuAmbiguousGraph n ν).Adj j i
    · right
      by_contra hmem
      exact hnot ⟨hji, hmem⟩
    · exact Or.inl ⟨hij, hji⟩
  · rintro (⟨hij, hji⟩ | hmem)
    · refine ⟨⟨hij, ?_⟩, fun h ↦ hji h.1⟩
      intro hrev
      have hv := hvalid (j, i) hrev
      have htc := (canonicalNuAmbiguousGraph_isTwoCycle_iff n ν j i).2 hv
      exact hji ((isTwoCycle_iff _ _ _).1 htc).2.1
    · have hv := hvalid (i, j) hmem
      have htc := (canonicalNuAmbiguousGraph_isTwoCycle_iff n ν i j).2 hv
      have hpair := (isTwoCycle_iff _ _ _).1 htc
      exact ⟨⟨hpair.2.1, hasym (i, j) hmem⟩, fun h ↦ h.2 hmem⟩

private lemma switchListGraph_isTwoCycle_iff {n ν : ℕ} {es : List (Fin n × Fin n)}
    (i j : Fin n) :
    IsTwoCycle (switchListGraph n ν es) i j ↔
      IsTwoCycle (canonicalNuAmbiguousGraph n ν) i j ∧ (i, j) ∉ es ∧ (j, i) ∉ es := by
  simp only [isTwoCycle_iff, switchListGraph_adj]
  tauto

/-- Switching a valid antisymmetric duplicate-free list `es` of two-cycles in
`canonicalNuAmbiguousGraph n ν` satisfies `ObtainedBySwitching` with `k = es.length`. -/
theorem obtainedBySwitching_switchListGraph (n ν : ℕ) (es : List (Fin n × Fin n))
    (hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν)
    (hnodup : es.Nodup) (hasym : ∀ p ∈ es, (p.2, p.1) ∉ es) :
    ObtainedBySwitching (canonicalNuAmbiguousGraph n ν) (switchListGraph n ν es) es.length := by
  classical
  have hH := isNuAmbiguous_canonicalNuAmbiguousGraph n ν
  refine ⟨hH.tournament, switchListGraph_tournament hvalid hasym, fun _ _ h ↦ h.1, ?_⟩
  have hset : {p : Fin n × Fin n |
      IsTwoCycle (canonicalNuAmbiguousGraph n ν) p.1 p.2 ∧
        IsSimpleEdge (switchListGraph n ν es) p.1 p.2} = {p | p ∈ es} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, switchListGraph_isSimpleEdge_iff hvalid hasym]
    constructor
    · rintro ⟨htc, hs | hmem⟩
      · exfalso
        exact ((isSimpleEdge_iff _ _ _).1 hs).2 ((isTwoCycle_iff _ _ _).1 htc).2.2
      · exact hmem
    · intro hmem
      exact ⟨(canonicalNuAmbiguousGraph_isTwoCycle_iff n ν a b).2 (hvalid (a, b) hmem),
        Or.inr hmem⟩
  rw [hset]
  have hfin : ({p : Fin n × Fin n | p ∈ es} : Set (Fin n × Fin n)) = (es.toFinset : Set _) := by
    ext p; simp
  rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]

/-- `switchListGraph n ν es` has `es.length` ambiguous simple edges with respect to
`canonicalVal n`. -/
theorem hasKAmbiguousSimpleEdges_switchListGraph (n ν : ℕ) (es : List (Fin n × Fin n))
    (hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν)
    (hnodup : es.Nodup) (hasym : ∀ p ∈ es, (p.2, p.1) ∉ es) :
    HasKAmbiguousSimpleEdges (switchListGraph n ν es) (canonicalVal n) ν ν es.length :=
  (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).2
    ⟨canonicalNuAmbiguousGraph n ν, isNuAmbiguous_canonicalNuAmbiguousGraph n ν,
      obtainedBySwitching_switchListGraph n ν es hvalid hnodup hasym⟩

/-- Appending one new two-cycle `(u, v)` to `es` yields `ObtainedBySwitching G₁ G₂ 1`. -/
theorem obtainedBySwitching_switchListGraph_append_one (n ν : ℕ) (es : List (Fin n × Fin n))
    (u v : Fin n)
    (hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν)
    (hasym : ∀ p ∈ es, (p.2, p.1) ∉ es)
    (huv : u ≠ v ∧ Nat.dist u.val v.val ≤ ν)
    (hnot1 : (u, v) ∉ es) (hnot2 : (v, u) ∉ es) :
    ObtainedBySwitching (switchListGraph n ν es) (switchListGraph n ν (es ++ [(u, v)])) 1 := by
  have hvalid2 : ∀ p ∈ es ++ [(u, v)], p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν := by
    intro p hp
    rcases List.mem_append.1 hp with h | h
    · exact hvalid p h
    · rw [List.mem_singleton.1 h]; exact huv
  have hasym2 : ∀ p ∈ es ++ [(u, v)], (p.2, p.1) ∉ es ++ [(u, v)] := by
    intro p hp hrev
    rcases List.mem_append.1 hp with h | h
    · rcases List.mem_append.1 hrev with hr | hr
      · exact hasym p h hr
      · have heq : p = (v, u) := by
          have := List.mem_singleton.1 hr
          cases p; simp_all
        rw [heq] at h
        exact hnot2 h
    · have hpEq := List.mem_singleton.1 h
      rw [hpEq] at hrev
      rcases List.mem_append.1 hrev with hr | hr
      · exact hnot2 hr
      · exact huv.1 (Prod.mk.inj (List.mem_singleton.1 hr)).1.symm
  refine ⟨switchListGraph_tournament hvalid hasym, switchListGraph_tournament hvalid2 hasym2,
    fun _ _ h ↦ ⟨h.1, fun hm ↦ h.2 (List.mem_append_left _ hm)⟩, ?_⟩
  have hset : {p : Fin n × Fin n |
      IsTwoCycle (switchListGraph n ν es) p.1 p.2 ∧
        IsSimpleEdge (switchListGraph n ν (es ++ [(u, v)])) p.1 p.2} = {(u, v)} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, switchListGraph_isTwoCycle_iff,
      switchListGraph_isSimpleEdge_iff hvalid2 hasym2, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨⟨htc, hab, _⟩, hs | hmem | heq⟩
      · exfalso
        exact ((isSimpleEdge_iff _ _ _).1 hs).2 ((isTwoCycle_iff _ _ _).1 htc).2.2
      · exact absurd hmem hab
      · exact heq
    · intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨(canonicalNuAmbiguousGraph_isTwoCycle_iff n ν a b).2 huv, hnot1, hnot2⟩,
        Or.inr (Or.inr rfl)⟩
  rw [hset, Set.ncard_singleton]

/-- Exact simple in-degree formula for `switchListGraph n ν es`. -/
theorem switchListGraph_simpleInDeg (n ν : ℕ) (es : List (Fin n × Fin n))
    (hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν)
    (hnodup : es.Nodup) (hasym : ∀ p ∈ es, (p.2, p.1) ∉ es) (x : Fin n) :
    simpleInDeg (switchListGraph n ν es) x =
      (n - 1 - x.val - ν) + (es.filter fun p ↦ p.2 == x).length := by
  classical
  rw [simpleInDeg_eq_ncard]
  have hunion : {y : Fin n | IsSimpleEdge (switchListGraph n ν es) y x} =
      {y : Fin n | IsSimpleEdge (canonicalNuAmbiguousGraph n ν) y x} ∪
        {y : Fin n | (y, x) ∈ es} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, switchListGraph_isSimpleEdge_iff hvalid hasym]
  have hdisj : Disjoint {y : Fin n | IsSimpleEdge (canonicalNuAmbiguousGraph n ν) y x}
      {y : Fin n | (y, x) ∈ es} := by
    rw [Set.disjoint_left]
    intro y hs hmem
    have htc := (canonicalNuAmbiguousGraph_isTwoCycle_iff n ν y x).2 (hvalid (y, x) hmem)
    exact ((isSimpleEdge_iff _ _ _).1 hs).2 ((isTwoCycle_iff _ _ _).1 htc).2.2
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hbase : ({y : Fin n | IsSimpleEdge (canonicalNuAmbiguousGraph n ν) y x}).ncard =
      n - 1 - x.val - ν := by
    rw [← simpleInDeg_eq_ncard]
    have hdeg := (isNuAmbiguous_canonicalNuAmbiguousGraph n ν).simpleInDeg_eq
      (canonicalVal_injective n) x
    rw [Fintype.card_fin, rank_canonicalVal] at hdeg
    omega
  have hadd : ({y : Fin n | (y, x) ∈ es}).ncard = (es.filter fun p ↦ p.2 == x).length := by
    set L := (es.filter fun p ↦ p.2 == x).map Prod.fst
    have hLnodup : L.Nodup := by
      refine List.Nodup.map_on ?_ (hnodup.filter _)
      intro p₁ hp₁ p₂ hp₂ hf
      simp only [List.mem_filter, beq_iff_eq] at hp₁ hp₂
      exact Prod.ext hf (hp₁.2.trans hp₂.2.symm)
    have hset : ({y : Fin n | (y, x) ∈ es} : Set (Fin n)) = (L.toFinset : Set (Fin n)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, L, List.mem_map,
        List.mem_filter, beq_iff_eq]
      constructor
      · intro h; exact ⟨(y, x), ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hLnodup, List.length_map]
  rw [hbase, hadd]

/-- Exact simple out-degree formula for `switchListGraph n ν es`. -/
theorem switchListGraph_simpleOutDeg (n ν : ℕ) (es : List (Fin n × Fin n))
    (hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν)
    (hnodup : es.Nodup) (hasym : ∀ p ∈ es, (p.2, p.1) ∉ es) (x : Fin n) :
    simpleOutDeg (switchListGraph n ν es) x =
      (x.val - ν) + (es.filter fun p ↦ p.1 == x).length := by
  classical
  rw [simpleOutDeg_eq_ncard]
  have hunion : {y : Fin n | IsSimpleEdge (switchListGraph n ν es) x y} =
      {y : Fin n | IsSimpleEdge (canonicalNuAmbiguousGraph n ν) x y} ∪
        {y : Fin n | (x, y) ∈ es} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, switchListGraph_isSimpleEdge_iff hvalid hasym]
  have hdisj : Disjoint {y : Fin n | IsSimpleEdge (canonicalNuAmbiguousGraph n ν) x y}
      {y : Fin n | (x, y) ∈ es} := by
    rw [Set.disjoint_left]
    intro y hs hmem
    have htc := (canonicalNuAmbiguousGraph_isTwoCycle_iff n ν x y).2 (hvalid (x, y) hmem)
    exact ((isSimpleEdge_iff _ _ _).1 hs).2 ((isTwoCycle_iff _ _ _).1 htc).2.2
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hbase : ({y : Fin n | IsSimpleEdge (canonicalNuAmbiguousGraph n ν) x y}).ncard =
      x.val - ν := by
    rw [← simpleOutDeg_eq_ncard]
    have hdeg := (isNuAmbiguous_canonicalNuAmbiguousGraph n ν).simpleOutDeg_eq
      (canonicalVal_injective n) x
    rw [rank_canonicalVal] at hdeg
    omega
  have hadd : ({y : Fin n | (x, y) ∈ es}).ncard = (es.filter fun p ↦ p.1 == x).length := by
    set L := (es.filter fun p ↦ p.1 == x).map Prod.snd
    have hLnodup : L.Nodup := by
      refine List.Nodup.map_on ?_ (hnodup.filter _)
      intro p₁ hp₁ p₂ hp₂ hs
      simp only [List.mem_filter, beq_iff_eq] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) hs
    have hset : ({y : Fin n | (x, y) ∈ es} : Set (Fin n)) = (L.toFinset : Set (Fin n)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, L, List.mem_map,
        List.mem_filter, beq_iff_eq]
      constructor
      · intro h; exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hLnodup, List.length_map]
  rw [hbase, hadd]

private lemma singleEdge_list_valid {n ν : ℕ} {u v : Fin n}
    (hne : u ≠ v) (hdist : Nat.dist u.val v.val ≤ ν) :
    (∀ p ∈ [(u, v)], p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ ν) ∧
    (∀ p ∈ [(u, v)], (p.2, p.1) ∉ [(u, v)]) := by
  refine ⟨fun p hp ↦ ?_, fun p hp hrev ↦ ?_⟩
  · rw [List.mem_singleton.1 hp]; exact ⟨hne, hdist⟩
  · rw [List.mem_singleton.1 hp] at hrev
    exact hne (Prod.mk.inj (List.mem_singleton.1 hrev)).1.symm

/-- `singleEdgeGraph n ν u v` is obtained by switching 1 two-cycle of
`canonicalNuAmbiguousGraph n ν`. -/
theorem singleEdgeGraph_obtainedBySwitching (n ν : ℕ) {u v : Fin n}
    (hne : u ≠ v) (hdist : Nat.dist u.val v.val ≤ ν) :
    ObtainedBySwitching (canonicalNuAmbiguousGraph n ν) (singleEdgeGraph n ν u v) 1 := by
  have ⟨hv, ha⟩ := singleEdge_list_valid hne hdist
  exact obtainedBySwitching_switchListGraph n ν [(u, v)] hv (List.nodup_singleton _) ha

/-- `singleEdgeGraph n ν u v` has `k = 1` ambiguous simple edge under `canonicalVal n`. -/
theorem singleEdgeGraph_hasKAmbiguousSimpleEdges (n ν : ℕ) {u v : Fin n}
    (hne : u ≠ v) (hdist : Nat.dist u.val v.val ≤ ν) :
    HasKAmbiguousSimpleEdges (singleEdgeGraph n ν u v) (canonicalVal n) ν ν 1 :=
  (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).2
    ⟨canonicalNuAmbiguousGraph n ν, isNuAmbiguous_canonicalNuAmbiguousGraph n ν,
      singleEdgeGraph_obtainedBySwitching n ν hne hdist⟩

/-- Exact simple in-degree in `singleEdgeGraph n ν u v`. -/
theorem singleEdgeGraph_simpleInDeg (n ν : ℕ) {u v : Fin n}
    (hne : u ≠ v) (hdist : Nat.dist u.val v.val ≤ ν) (x : Fin n) :
    simpleInDeg (singleEdgeGraph n ν u v) x =
      (n - 1 - x.val - ν) + if x = v then 1 else 0 := by
  have ⟨hv, ha⟩ := singleEdge_list_valid hne hdist
  rw [switchListGraph_simpleInDeg n ν [(u, v)] hv (List.nodup_singleton _) ha x]
  by_cases hxv : x = v
  · subst hxv; simp
  · have hvx : v ≠ x := Ne.symm hxv
    simp [hxv, hvx]

/-- Exact simple out-degree in `singleEdgeGraph n ν u v`. -/
theorem singleEdgeGraph_simpleOutDeg (n ν : ℕ) {u v : Fin n}
    (hne : u ≠ v) (hdist : Nat.dist u.val v.val ≤ ν) (x : Fin n) :
    simpleOutDeg (singleEdgeGraph n ν u v) x =
      (x.val - ν) + if x = u then 1 else 0 := by
  have ⟨hv, ha⟩ := singleEdge_list_valid hne hdist
  rw [switchListGraph_simpleOutDeg n ν [(u, v)] hv (List.nodup_singleton _) ha x]
  by_cases hxu : x = u
  · subst hxu; simp
  · have hux : u ≠ x := Ne.symm hxu
    simp [hxu, hux]

end SwitchGraphHelpers

section LiteralSingleEdgeExplosion

private lemma filter_range_card {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ b).card = b + 1 - a := by
  have hEq : (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ b) =
      Finset.Icc ⟨a, by omega⟩ ⟨b, hb⟩ := by
    ext x
    simp [Fin.le_def]
  rw [hEq, Fin.card_Icc]

private lemma singleEdge_deg_formulas {δ : ℕ} (hδ : 3 ≤ δ) {u v : Fin (2 * δ + 1)}
    (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ δ - 2) (hu1 : δ + 1 ≤ u.val) (hu2 : u.val ≤ v.val + δ) :
    u ≠ v ∧ Nat.dist u.val v.val ≤ δ ∧
    (∀ x : Fin (2 * δ + 1),
      simpleInDeg (singleEdgeGraph (2 * δ + 1) δ u v) x =
        (δ - x.val) + if x = v then 1 else 0) ∧
    (∀ x : Fin (2 * δ + 1),
      simpleOutDeg (singleEdgeGraph (2 * δ + 1) δ u v) x =
        (x.val - δ) + if x = u then 1 else 0) := by
  have hne : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have hdist : Nat.dist u.val v.val ≤ δ := by
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
  refine ⟨hne, hdist, ?_, singleEdgeGraph_simpleOutDeg (2 * δ + 1) δ hne hdist⟩
  intro x
  rw [singleEdgeGraph_simpleInDeg (2 * δ + 1) δ hne hdist x]
  omega

private lemma singleEdge_phase1 {δ : ℕ} (hδ : 3 ≤ δ) {u v : Fin (2 * δ + 1)}
    (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ δ - 2) (hu1 : δ + 1 ≤ u.val) (hu2 : u.val ≤ v.val + δ) :
    let G := singleEdgeGraph (2 * δ + 1) δ u v
    ∀ t ≤ v.val - 1,
      let st := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal t
      st.unsorted = Finset.univ.filter (fun x : Fin (2 * δ + 1) ↦ t ≤ x.val) ∧
      st.candAsc = ∅ ∧ st.candDesc = ∅ ∧ st.sortedAsc = t ∧ st.sortedDesc = 0 ∧
      st.proc = .asc := by
  intro G
  have ⟨_, _, hdegIn, _⟩ := singleEdge_deg_formulas hδ hv1 hv2 hu1 hu2
  intro t
  induction t with
  | zero =>
    intro _
    simp [candidateSortSteps_zero]
  | succ m ih =>
    intro hm
    have hP := ih (by omega)
    set st := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal m
    let xm : Fin (2 * δ + 1) := ⟨m, by omega⟩
    have hxm_val : xm.val = m := rfl
    have hneU : st.unsorted ≠ ∅ := by
      apply Finset.ne_empty_of_mem (a := xm)
      rw [hP.1]
      simp [xm]
    have hSA : newAscCandidates G δ st = {xm} := by
      ext x
      rw [mem_newAscCandidates, hP.1, hP.2.1, hP.2.2.2.1, ascThreshold_eq, hdegIn x]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        not_false_eq_true, Finset.mem_singleton, Fin.ext_iff, hxm_val]
      split_ifs <;> omega
    have hch : chooseProcess G δ δ .literal st = (.asc, .asc) := by
      have h := chooseProcess_eq_of_cur_one G δ δ .literal st
      rw [hP.2.2.2.2.2] at h
      exact h (by rw [hP.2.1, hSA]; simp)
    rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G _ δ δ .literal hneU, hch]
    dsimp only
    have hpool : st.candAsc ∪ newAscCandidates G δ st = {xm} := by rw [hP.2.1, hSA]; simp
    rw [runSubroutine_asc_spec G (canonicalVal_injective _) (canonicalCmp_spec _) δ δ .asc st xm
      (by rw [hpool]; exact Finset.mem_singleton_self _)
      (by intro y hy; rw [hpool, Finset.mem_singleton] at hy; subst hy; exact le_rfl)]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
    · ext x
      simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, hxm_val, hP.1, Finset.mem_filter,
        Finset.mem_univ, true_and]
      omega
    · rw [hpool]; simp
    · rw [hP.2.2.1]; simp
    · rw [hP.2.2.2.1]
    · exact hP.2.2.2.2.1

private lemma singleEdge_phase2a {δ : ℕ} (hδ : 3 ≤ δ) {u v : Fin (2 * δ + 1)}
    (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ δ - 2) (hu1 : δ + 1 ≤ u.val) (hu2 : u.val ≤ v.val + δ) :
    let G := singleEdgeGraph (2 * δ + 1) δ u v
    ∀ s ≤ 2 * δ - u.val - 1,
      let st := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal ((v.val - 1) + s)
      st.unsorted = Finset.univ.filter
          (fun x : Fin (2 * δ + 1) ↦ v.val - 1 ≤ x.val ∧ x.val ≤ 2 * δ - s) ∧
      st.candAsc = ∅ ∧ st.candDesc = ∅ ∧ st.sortedAsc = v.val - 1 ∧ st.sortedDesc = s ∧
      (s = 0 → st.proc = .asc) ∧ (0 < s → st.proc = .desc) := by
  intro G
  have ⟨_, _, hdegIn, hdegOut⟩ := singleEdge_deg_formulas hδ hv1 hv2 hu1 hu2
  intro s
  induction s with
  | zero =>
    intro _
    have h1 := singleEdge_phase1 hδ hv1 hv2 hu1 hu2 (v.val - 1) le_rfl
    refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, fun _ ↦ h1.2.2.2.2.2, by omega⟩
    simp only [Nat.add_zero, Nat.sub_zero]
    rw [h1.1]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  | succ m ih =>
    intro hm
    have hP := ih (by omega)
    set st := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal ((v.val - 1) + m)
    let xM : Fin (2 * δ + 1) := ⟨2 * δ - m, by omega⟩
    have hxM_val : xM.val = 2 * δ - m := rfl
    have hneU : st.unsorted ≠ ∅ := by
      apply Finset.ne_empty_of_mem (a := xM)
      rw [hP.1]; simp [hxM_val]; omega
    have hSD : newDescCandidates G δ st = {xM} := by
      ext x
      rw [mem_newDescCandidates, hP.1, hP.2.2.1, hP.2.2.2.2.1, descThreshold_eq, hdegOut x]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        not_false_eq_true, Finset.mem_singleton, Fin.ext_iff, hxM_val]
      split_ifs <;> omega
    have hch : chooseProcess G δ δ .literal st = (.desc, .desc) := by
      by_cases hm0 : m = 0
      · have hproc := hP.2.2.2.2.2.1 hm0
        let xv1 : Fin (2 * δ + 1) := ⟨v.val - 1, by omega⟩
        have hxv1_val : xv1.val = v.val - 1 := rfl
        have hSA : newAscCandidates G δ st = {xv1, v} := by
          ext x
          rw [mem_newAscCandidates, hP.1, hP.2.1, hP.2.2.2.1, ascThreshold_eq, hdegIn x]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            not_false_eq_true, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hxv1_val]
          split_ifs <;> omega
        have hcardA : (newAscCandidates G δ st).card = 2 := by
          rw [hSA, Finset.card_pair]
          intro heq
          have := congrArg Fin.val heq
          omega
        have h := chooseProcess_eq_of_opp_one G δ δ .literal st
        rw [hproc] at h
        exact h (by rw [hP.2.1, hcardA]; simp) (by rw [hP.2.2.1, hSD]; simp)
      · have hproc := hP.2.2.2.2.2.2 (by omega)
        have h := chooseProcess_eq_of_cur_one G δ δ .literal st
        rw [hproc] at h
        exact h (by rw [hP.2.2.1, hSD]; simp)
    have hstepEq : (v.val - 1) + (m + 1) = ((v.val - 1) + m) + 1 := by omega
    rw [hstepEq, candidateSortSteps_succ,
      candidateSortStep_of_nonempty G _ δ δ .literal hneU, hch]
    dsimp only
    have hpool : st.candDesc ∪ newDescCandidates G δ st = {xM} := by rw [hP.2.2.1, hSD]; simp
    rw [runSubroutine_desc_spec G (canonicalVal_injective _) (canonicalCmp_spec _) δ δ .desc st xM
      (by rw [hpool]; exact Finset.mem_singleton_self _)
      (by intro y hy; rw [hpool, Finset.mem_singleton] at hy; subst hy; exact le_rfl)]
    dsimp only
    refine ⟨?_, ?_, ?_, hP.2.2.2.1, ?_, by omega, fun _ ↦ rfl⟩
    · ext x
      simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, hxM_val, hP.1, Finset.mem_filter,
        Finset.mem_univ, true_and]
      omega
    · rw [hP.2.1]; simp
    · rw [hpool]; simp
    · rw [hP.2.2.2.2.1]

private lemma singleEdge_after_u {δ : ℕ} (hδ : 3 ≤ δ) {u v : Fin (2 * δ + 1)}
    (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ δ - 2) (hu1 : δ + 1 ≤ u.val) (hu2 : u.val ≤ v.val + δ) :
    let G := singleEdgeGraph (2 * δ + 1) δ u v
    let t0 := (v.val - 1) + (2 * δ - u.val - 1) + 2
    let st := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal t0
    st.unsorted = Finset.univ.filter
        (fun x : Fin (2 * δ + 1) ↦ v.val - 1 ≤ x.val ∧ x.val ≤ u.val - 1) ∧
    st.candAsc = ∅ ∧ st.candDesc = ∅ ∧ st.sortedAsc = v.val - 1 ∧
    st.sortedDesc = 2 * δ - u.val + 1 ∧ st.proc = .desc ∧
    1 ≤ st.verifications ∧ 1 ≤ st.minHeapInsertVerifs := by
  intro G t0
  have ⟨_, _, hdegIn, hdegOut⟩ := singleEdge_deg_formulas hδ hv1 hv2 hu1 hu2
  set t2 := (v.val - 1) + (2 * δ - u.val - 1)
  have h2a := singleEdge_phase2a hδ hv1 hv2 hu1 hu2 (2 * δ - u.val - 1) le_rfl
  set st2 := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal t2
  have hproc2 : st2.proc = .desc := h2a.2.2.2.2.2.2 (by omega)
  let xv1 : Fin (2 * δ + 1) := ⟨v.val - 1, by omega⟩
  have hxv1_val : xv1.val = v.val - 1 := rfl
  let xu1 : Fin (2 * δ + 1) := ⟨u.val + 1, by omega⟩
  have hxu1_val : xu1.val = u.val + 1 := rfl
  have hneU2 : st2.unsorted ≠ ∅ := by
    apply Finset.ne_empty_of_mem (a := xu1)
    rw [h2a.1]; simp [hxu1_val]; omega
  have hSA2 : newAscCandidates G δ st2 = {xv1, v} := by
    ext x
    rw [mem_newAscCandidates, h2a.1, h2a.2.1, h2a.2.2.2.1, ascThreshold_eq, hdegIn x]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      not_false_eq_true, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hxv1_val]
    split_ifs <;> omega
  have hSD2 : newDescCandidates G δ st2 = {xu1, u} := by
    ext x
    rw [mem_newDescCandidates, h2a.1, h2a.2.2.1, h2a.2.2.2.2.1, descThreshold_eq, hdegOut x]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      not_false_eq_true, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hxu1_val]
    split_ifs <;> omega
  have hcardA2 : (newAscCandidates G δ st2).card = 2 := by
    rw [hSA2, Finset.card_pair]; intro heq; have := congrArg Fin.val heq; omega
  have hcardD2 : (newDescCandidates G δ st2).card = 2 := by
    rw [hSD2, Finset.card_pair]; intro heq; have := congrArg Fin.val heq; omega
  have hch2 : chooseProcess G δ δ .literal st2 = (.desc, .asc) := by
    have h := chooseProcess_literal_else G δ δ st2
    rw [hproc2] at h
    exact h (by rw [h2a.2.2.1, hcardD2]; simp) (by rw [h2a.2.1, hcardA2]; simp)
  set st2b := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal (t2 + 1)
  have hpool2 : st2.candDesc ∪ newDescCandidates G δ st2 = {xu1, u} := by
    rw [h2a.2.2.1, hSD2]; simp
  have hst2b :
      st2b.unsorted = Finset.univ.filter
        (fun x : Fin (2 * δ + 1) ↦ v.val - 1 ≤ x.val ∧ x.val ≤ u.val) ∧
      st2b.candAsc = ∅ ∧ st2b.candDesc = {u} ∧ st2b.sortedAsc = v.val - 1 ∧
      st2b.sortedDesc = 2 * δ - u.val ∧ st2b.proc = .asc ∧
      1 ≤ st2b.verifications ∧ 1 ≤ st2b.minHeapInsertVerifs := by
    have hEq : st2b = runSubroutine G (canonicalCmp (2 * δ + 1)) δ δ .desc .asc st2 := by
      dsimp only [st2b]
      rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G _ δ δ .literal hneU2, hch2]
    rw [hEq, runSubroutine_desc_spec G (canonicalVal_injective _) (canonicalCmp_spec _) δ δ .asc
      st2 xu1
      (by rw [hpool2]; exact Finset.mem_insert_self _ _)
      (by
        intro y hy
        rw [hpool2, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact le_rfl
        · exact le_of_lt ((canonicalVal_strictMono _).lt_iff_lt.2
            (by rw [Fin.lt_def, hxu1_val]; omega)))]
    dsimp only
    have hne_xu : xu1 ≠ u := fun heq ↦ by have := congrArg Fin.val heq; omega
    have hcardP2 : ({xu1, u} : Finset (Fin (2 * δ + 1))).card = 2 := Finset.card_pair hne_xu
    refine ⟨?_, ?_, ?_, h2a.2.2.2.1, ?_, rfl, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, hxu1_val, h2a.1, Finset.mem_filter,
        Finset.mem_univ, true_and]
      omega
    · rw [h2a.2.1]; simp
    · rw [hpool2, Finset.erase_insert (by simp [hne_xu])]
    · rw [h2a.2.2.2.2.1]; omega
    · rw [hpool2, hcardP2]; omega
    · rw [hpool2, hcardP2, hcardD2, h2a.2.2.1]; simp
  -- Step 2c: pop u from singleton candDesc = {u}
  have hneU2b : st2b.unsorted ≠ ∅ := by
    apply Finset.ne_empty_of_mem (a := u)
    rw [hst2b.1]; simp; omega
  have hSA2b : newAscCandidates G δ st2b = {xv1, v} := by
    ext x
    rw [mem_newAscCandidates, hst2b.1, hst2b.2.1, hst2b.2.2.2.1, ascThreshold_eq, hdegIn x]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      not_false_eq_true, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hxv1_val]
    split_ifs <;> omega
  have hSD2b : newDescCandidates G δ st2b = ∅ := by
    ext x
    rw [mem_newDescCandidates, hst2b.1, hst2b.2.2.1, hst2b.2.2.2.2.1, descThreshold_eq, hdegOut x]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    intro hmem hne_u hdeg
    simp only [hne_u, ↓reduceIte, add_zero] at hdeg
    have hvalne : x.val ≠ u.val := fun h ↦ hne_u (Fin.ext h)
    omega
  have hcardA2b : (newAscCandidates G δ st2b).card = 2 := by
    rw [hSA2b, Finset.card_pair]; intro heq; have := congrArg Fin.val heq; omega
  have hch2b : chooseProcess G δ δ .literal st2b = (.desc, .desc) := by
    have h := chooseProcess_eq_of_opp_one G δ δ .literal st2b
    rw [hst2b.2.2.2.2.2.1] at h
    exact h (by rw [hst2b.2.1, hcardA2b]; simp) (by rw [hst2b.2.2.1, hSD2b]; simp)
  have ht0Eq : t0 = (t2 + 1) + 1 := rfl
  have hpool2b : st2b.candDesc ∪ newDescCandidates G δ st2b = {u} := by
    rw [hst2b.2.2.1, hSD2b]; simp
  dsimp only
  rw [ht0Eq, candidateSortSteps_succ,
    candidateSortStep_of_nonempty G _ δ δ .literal hneU2b, hch2b]
  dsimp only
  rw [runSubroutine_desc_spec G (canonicalVal_injective _) (canonicalCmp_spec _) δ δ .desc st2b u
    (by rw [hpool2b]; exact Finset.mem_singleton_self _)
    (by intro y hy; rw [hpool2b, Finset.mem_singleton] at hy; subst hy; exact le_rfl)]
  dsimp only
  refine ⟨?_, ?_, ?_, hst2b.2.2.2.1, ?_, rfl, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, hst2b.1, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  · rw [hst2b.2.1]; simp
  · rw [hpool2b]; simp
  · rw [hst2b.2.2.2.2.1]
  · have := hst2b.2.2.2.2.2.2.1; omega
  · have := hst2b.2.2.2.2.2.2.2; omega

private lemma singleEdge_phase3 {δ : ℕ} (hδ : 3 ≤ δ) {u v : Fin (2 * δ + 1)}
    (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ δ - 2) (hu1 : δ + 1 ≤ u.val) (hu2 : u.val ≤ v.val + δ) :
    let G := singleEdgeGraph (2 * δ + 1) δ u v
    let t0 := (v.val - 1) + (2 * δ - u.val - 1) + 2
    ∀ r ≤ u.val - δ - 1,
      let st := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal (t0 + r)
      st.unsorted = Finset.univ.filter
          (fun x : Fin (2 * δ + 1) ↦ v.val - 1 ≤ x.val ∧ x.val ≤ u.val - 1 - r) ∧
      st.candAsc = ∅ ∧ st.candDesc = ∅ ∧ st.sortedAsc = v.val - 1 ∧
      st.sortedDesc = (2 * δ - u.val + 1) + r ∧ st.proc = .desc ∧
      1 ≤ st.verifications ∧ 1 ≤ st.minHeapInsertVerifs := by
  intro G t0
  have ⟨_, _, _, hdegOut⟩ := singleEdge_deg_formulas hδ hv1 hv2 hu1 hu2
  intro r
  induction r with
  | zero =>
    intro _
    simpa only [Nat.add_zero, Nat.sub_zero] using singleEdge_after_u hδ hv1 hv2 hu1 hu2
  | succ m ih =>
    intro hm
    have hP := ih (by omega)
    set st := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal (t0 + m)
    let xM : Fin (2 * δ + 1) := ⟨u.val - 1 - m, by omega⟩
    have hxM_val : xM.val = u.val - 1 - m := rfl
    have hneU : st.unsorted ≠ ∅ := by
      apply Finset.ne_empty_of_mem (a := xM)
      rw [hP.1]; simp [hxM_val]; omega
    have hSD : newDescCandidates G δ st = {xM} := by
      ext x
      rw [mem_newDescCandidates, hP.1, hP.2.2.1, hP.2.2.2.2.1, descThreshold_eq, hdegOut x]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        not_false_eq_true, Finset.mem_singleton, Fin.ext_iff, hxM_val]
      split_ifs <;> omega
    have hch : chooseProcess G δ δ .literal st = (.desc, .desc) := by
      have h := chooseProcess_eq_of_cur_one G δ δ .literal st
      rw [hP.2.2.2.2.2.1] at h
      exact h (by rw [hP.2.2.1, hSD]; simp)
    have hpool : st.candDesc ∪ newDescCandidates G δ st = {xM} := by rw [hP.2.2.1, hSD]; simp
    have hEq : t0 + (m + 1) = (t0 + m) + 1 := by omega
    rw [hEq, candidateSortSteps_succ, candidateSortStep_of_nonempty G _ δ δ .literal hneU, hch]
    dsimp only
    rw [runSubroutine_desc_spec G (canonicalVal_injective _) (canonicalCmp_spec _) δ δ .desc st xM
      (by rw [hpool]; exact Finset.mem_singleton_self _)
      (by intro y hy; rw [hpool, Finset.mem_singleton] at hy; subst hy; exact le_rfl)]
    dsimp only
    refine ⟨?_, ?_, ?_, hP.2.2.2.1, ?_, rfl, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, hxM_val, hP.1, Finset.mem_filter,
        Finset.mem_univ, true_and]
      omega
    · rw [hP.2.1]; simp
    · rw [hpool]; simp
    · rw [hP.2.2.2.2.1]; omega
    · have := hP.2.2.2.2.2.2.1; omega
    · have := hP.2.2.2.2.2.2.2; omega

/-- **Parametric single-edge explosion of literal `CandidateSort`** (`main.tex:244-274,311-318`):
for any $\delta \ge 3$, $n = 2\delta + 1$, and any single two-cycle $\{u, v\}$ with
$1 \le v \le \delta - 2$ and $\delta + 1 \le u \le v + \delta$ switched to the correctly-oriented
simple edge $u \to v$, `StepPolicy.literal` enters a zero-threshold descending round while $A$ has
two candidates and dumps all $\delta + 2 - v$ remaining unsorted vertices into an empty heap in one
round. Consequently:
1. exact verifications $\ge \delta + 2 - v$;
2. universal comparison-based heap-insertion lower bound $\ge \delta + 2 - v$;
3. total appearances $\ge (2\delta + 1) + (\delta + 2 - v)$;
4. log-heap sum $\sum_t \log c_t \ge \log(\delta + 2 - v)$. -/
theorem literalCandidateSort_singleEdge_explosion {δ : ℕ} (hδ : 3 ≤ δ)
    {u v : Fin (2 * δ + 1)} (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ δ - 2)
    (hu1 : δ + 1 ≤ u.val) (hu2 : u.val ≤ v.val + δ) :
    let G := singleEdgeGraph (2 * δ + 1) δ u v
    let st := candidateSortState G (canonicalCmp (2 * δ + 1)) δ δ .literal
    δ + 2 - v.val ≤ st.verifications ∧
    δ + 2 - v.val ≤ st.minHeapInsertVerifs ∧
    (2 * δ + 1) + (δ + 2 - v.val) ≤ totalAppearances st ∧
    Real.log ((δ + 2 - v.val : ℕ) : ℝ) ≤ logHeapSum st := by
  intro G
  have ⟨hne, hdist, hdegIn, _⟩ := singleEdge_deg_formulas hδ hv1 hv2 hu1 hu2
  set t4 := (v.val - 1) + (2 * δ - u.val - 1) + 2 + (u.val - δ - 1)
  have h3 := singleEdge_phase3 hδ hv1 hv2 hu1 hu2 (u.val - δ - 1) le_rfl
  set st4 := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal t4
  have huns4 : st4.unsorted = Finset.univ.filter
      (fun x : Fin (2 * δ + 1) ↦ v.val - 1 ≤ x.val ∧ x.val ≤ δ) := by
    rw [h3.1]
    congr 1; ext x; omega
  have hsd4 : st4.sortedDesc = δ := by
    have := h3.2.2.2.2.1; omega
  have hcardU4 : st4.unsorted.card = δ + 2 - v.val := by
    rw [huns4, filter_range_card (by omega) (by omega)]
    omega
  let xδ : Fin (2 * δ + 1) := ⟨δ, by omega⟩
  have hxδ_val : xδ.val = δ := rfl
  have hneU4 : st4.unsorted ≠ ∅ := by
    apply Finset.ne_empty_of_mem (a := xδ)
    rw [huns4]; simp [hxδ_val]; omega
  let xv1 : Fin (2 * δ + 1) := ⟨v.val - 1, by omega⟩
  have hxv1_val : xv1.val = v.val - 1 := rfl
  have hSA4 : newAscCandidates G δ st4 = {xv1, v} := by
    ext x
    rw [mem_newAscCandidates, huns4, h3.2.1, h3.2.2.2.1, ascThreshold_eq, hdegIn x]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      not_false_eq_true, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hxv1_val]
    split_ifs <;> omega
  have hSD4 : newDescCandidates G δ st4 = st4.unsorted := by
    ext x
    rw [mem_newDescCandidates, h3.2.2.1, hsd4, descThreshold_eq]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and, and_iff_left_iff_imp]
    intro _
    omega
  have hcardA4 : (newAscCandidates G δ st4).card = 2 := by
    rw [hSA4, Finset.card_pair]; intro heq; have := congrArg Fin.val heq; omega
  have hch4 : chooseProcess G δ δ .literal st4 = (.desc, .asc) := by
    have h := chooseProcess_literal_else G δ δ st4
    rw [h3.2.2.2.2.2.1] at h
    exact h (by rw [h3.2.2.1, hSD4, hcardU4]; simp; omega)
      (by rw [h3.2.1, hcardA4]; simp)
  set st5 := candidateSortSteps G (canonicalCmp (2 * δ + 1)) δ δ .literal (t4 + 1)
  have hpool4 : st4.candDesc ∪ newDescCandidates G δ st4 = st4.unsorted := by
    rw [h3.2.2.1, hSD4]; simp
  have hst5_eq : st5 = runSubroutine G (canonicalCmp (2 * δ + 1)) δ δ .desc .asc st4 := by
    dsimp only [st5]
    rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G _ δ δ .literal hneU4, hch4]
  have hst5_spec :
      δ + 2 - v.val ≤ st5.verifications ∧
      δ + 2 - v.val ≤ st5.minHeapInsertVerifs ∧
      Real.log ((δ + 2 - v.val : ℕ) : ℝ) ≤ logHeapSum st5 := by
    rw [hst5_eq, runSubroutine_desc_spec G (canonicalVal_injective _) (canonicalCmp_spec _) δ δ
      .asc st4 xδ
      (by rw [hpool4, huns4]; simp [hxδ_val]; omega)
      (by
        intro y hy
        rw [hpool4, huns4, Finset.mem_filter] at hy
        exact (canonicalVal_strictMono _).monotone (by rw [Fin.le_def, hxδ_val]; omega))]
    dsimp only
    have hlog4 : 0 ≤ logHeapSum st4 :=
      candidateSortSteps_logHeapSum_nonneg G (canonicalCmp (2 * δ + 1)) δ δ .literal t4
    refine ⟨?_, ?_, ?_⟩
    · rw [hpool4, hcardU4]; have := h3.2.2.2.2.2.2.1; omega
    · rw [hpool4, hSD4, h3.2.2.1, hcardU4]
      have hgt1 : δ + 2 - v.val > 1 := by omega
      simp only [hgt1, ↓reduceIte, Finset.card_empty]
      have := h3.2.2.2.2.2.2.2
      omega
    · rw [logHeapSum_eq, List.map_cons, List.sum_cons, ← logHeapSum_eq, hpool4, hcardU4]
      linarith
  have hmono := candidateSortSteps_mono G (canonicalCmp (2 * δ + 1)) δ δ .literal
    (t₁ := t4 + 1) (t₂ := 2 * δ + 1) (by omega)
  rw [← candidateSortState_eq] at hmono
  have hhas : HasKAmbiguousSimpleEdges G (canonicalVal (2 * δ + 1)) δ δ 1 :=
    singleEdgeGraph_hasKAmbiguousSimpleEdges (2 * δ + 1) δ hne hdist
  have hσ : StrictMono (canonicalVal (2 * δ + 1) ∘ Equiv.refl (Fin (2 * δ + 1))) :=
    canonicalVal_strictMono (2 * δ + 1)
  have hlen := (candidateSort_correct (canonicalVal_injective _) (canonicalCmp_spec _) hσ hhas
    .literal).2.2
  have hacc := candidateSort_verifications_add_rounds G (canonicalCmp (2 * δ + 1)) δ δ .literal
  refine ⟨le_trans hst5_spec.1 hmono.1, le_trans hst5_spec.2.1 hmono.2.1, ?_,
    le_trans hst5_spec.2.2 hmono.2.2.1⟩
  have hver := le_trans hst5_spec.1 hmono.1
  omega

/-- **Disproof of Proposition 3.5 upper bound (`monotonicity-appearances`, `main.tex:377-383`) for
`StepPolicy.literal`**: for every $\delta \ge 3$, on $n = 2\delta + 1$ with $\nu_+ = \nu_- = \delta$
and $k = 1$, there exists a graph $G$ obtained from
$H = \mathrm{canonicalNuAmbiguousGraph}\,n\,\delta$ by switching a single two-cycle such that
$\mathrm{app}(G) \ge \mathrm{app}(H) + \delta + 1 > \mathrm{app}(H) + 2$. -/
theorem prop_monotonicity_upper_counterexample_literal {δ : ℕ} (hδ : 3 ≤ δ) :
    ∃ G : Digraph (Fin (2 * δ + 1)), ∃ _ : DecidableRel G.Adj,
      ObtainedBySwitching (canonicalNuAmbiguousGraph (2 * δ + 1) δ) G 1 ∧
      totalAppearances (candidateSortState (canonicalNuAmbiguousGraph (2 * δ + 1) δ)
        (canonicalCmp (2 * δ + 1)) δ δ .literal) + (δ + 1) ≤
        totalAppearances (candidateSortState G (canonicalCmp (2 * δ + 1)) δ δ .literal) := by
  let u : Fin (2 * δ + 1) := ⟨δ + 1, by omega⟩
  let v : Fin (2 * δ + 1) := ⟨1, by omega⟩
  have hu_val : u.val = δ + 1 := rfl
  have hv_val : v.val = 1 := rfl
  have hne : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have hdist : Nat.dist u.val v.val ≤ δ := by
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
  refine ⟨singleEdgeGraph (2 * δ + 1) δ u v, inferInstance,
    singleEdgeGraph_obtainedBySwitching (2 * δ + 1) δ hne hdist, ?_⟩
  have hbase := (candidateSort_nuAmbiguous_appearances_and_verifications
    (canonicalVal_injective (2 * δ + 1)) (canonicalCmp_spec (2 * δ + 1)) (by omega)
    (isNuAmbiguous_canonicalNuAmbiguousGraph (2 * δ + 1) δ) .literal).1
  have hexp := (literalCandidateSort_singleEdge_explosion hδ
    (u := u) (v := v) (by omega) (by omega) (by omega) (by omega)).2.2.1
  omega

/-- **Disproof of Theorem 3.6 (`thm:general-result`, `main.tex:388-396`) for `StepPolicy.literal`**:
for every constant $C \in \mathbb{R}$, there exists a graph $G$ with $\nu_+ + \nu_- < n$ and only
$k = 1$ ambiguous simple edge on which literal `CandidateSort` incurs strictly more than $C$ exact
verifications, universal heap-insertion comparisons, and log-heap cost $\sum_t \log c_t$. -/
theorem thm_general_result_counterexample_literal (C : ℝ) :
    ∃ n ν : ℕ, ∃ G : Digraph (Fin n), ∃ _ : DecidableRel G.Adj,
      ν + ν < n ∧
      HasKAmbiguousSimpleEdges G (canonicalVal n) ν ν 1 ∧
      C < ((candidateSortState G (canonicalCmp n) ν ν .literal).verifications : ℝ) ∧
      C < ((candidateSortState G (canonicalCmp n) ν ν .literal).minHeapInsertVerifs : ℝ) ∧
      C < logHeapSum (candidateSortState G (canonicalCmp n) ν ν .literal) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp C)
  let δ : ℕ := max 3 m
  have hδ : 3 ≤ δ := le_max_left 3 m
  have hmδ : m ≤ δ := le_max_right 3 m
  let u : Fin (2 * δ + 1) := ⟨δ + 1, by omega⟩
  let v : Fin (2 * δ + 1) := ⟨1, by omega⟩
  have hu_val : u.val = δ + 1 := rfl
  have hv_val : v.val = 1 := rfl
  have hne : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have hdist : Nat.dist u.val v.val ≤ δ := by
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
  have hexp := literalCandidateSort_singleEdge_explosion hδ
    (u := u) (v := v) (by omega) (by omega) (by omega) (by omega)
  have hC_exp : C < Real.exp C := by linarith [Real.add_one_le_exp C]
  have hC_nat : C < ((δ + 1 : ℕ) : ℝ) := by
    have h2 : (m : ℝ) ≤ (δ : ℝ) := Nat.cast_le.2 hmδ
    have h3 : ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) + 1 := by push_cast; ring
    linarith
  refine ⟨2 * δ + 1, δ, singleEdgeGraph (2 * δ + 1) δ u v, inferInstance, by omega,
    singleEdgeGraph_hasKAmbiguousSimpleEdges (2 * δ + 1) δ hne hdist, ?_, ?_, ?_⟩
  · have h1 : ((δ + 1 : ℕ) : ℝ) ≤
        ((candidateSortState (singleEdgeGraph (2 * δ + 1) δ u v) (canonicalCmp (2 * δ + 1)) δ δ
          .literal).verifications : ℝ) := by
      exact_mod_cast (show δ + 1 ≤ _ by have := hexp.1; omega)
    linarith
  · have h1 : ((δ + 1 : ℕ) : ℝ) ≤
        ((candidateSortState (singleEdgeGraph (2 * δ + 1) δ u v) (canonicalCmp (2 * δ + 1)) δ δ
          .literal).minHeapInsertVerifs : ℝ) := by
      exact_mod_cast (show δ + 1 ≤ _ by have := hexp.2.1; omega)
    linarith
  · have hlogC : C < Real.log ((δ + 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp C]
      apply Real.log_lt_log (Real.exp_pos C)
      have h2 : (m : ℝ) ≤ (δ : ℝ) := Nat.cast_le.2 hmδ
      have h3 : ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) + 1 := by push_cast; ring
      linarith
    have hEq : δ + 2 - v.val = δ + 1 := by omega
    have hlog := hexp.2.2.2
    rw [hEq] at hlog
    linarith

/-- **Necessity of $\nu_+ + \nu_- < n$ in Theorem 3.6** (`main.tex:388-396`): for every $n \ge 2$
and BOTH policies (`.literal` and `.guarded`), on `canonicalNuAmbiguousGraph n (n - 1)` (which has
$k = 0$ ambiguous simple edges), the very first round has threshold $0$ on both processes and dumps
all $n$ vertices into the ascending heap, incurring at least $n - 1 > 0$ verifications, $n - 1 > 0$
universal heap-insertion comparisons, and $\log n > 0$ log-heap cost. -/
theorem thm_general_result_nu_boundary_counterexample {n : ℕ} (hn : 2 ≤ n) (policy : StepPolicy) :
    let G := canonicalNuAmbiguousGraph n (n - 1)
    let st := candidateSortState G (canonicalCmp n) (n - 1) (n - 1) policy
    HasKAmbiguousSimpleEdges G (canonicalVal n) (n - 1) (n - 1) 0 ∧
    n - 1 ≤ st.verifications ∧
    n - 1 ≤ st.minHeapInsertVerifs ∧
    Real.log (n : ℝ) ≤ logHeapSum st := by
  intro G
  have hhas : HasKAmbiguousSimpleEdges G (canonicalVal n) (n - 1) (n - 1) 0 :=
    (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).2
      ⟨G, isNuAmbiguous_canonicalNuAmbiguousGraph n (n - 1),
        ObtainedBySwitching.refl (isNuAmbiguous_canonicalNuAmbiguousGraph n (n - 1)).tournament⟩
  let st0 := initSortState n
  let x0 : Fin n := ⟨0, by omega⟩
  have hx0_val : x0.val = 0 := rfl
  have hneU : st0.unsorted ≠ ∅ := Finset.ne_empty_of_mem (a := x0) (by simp [st0])
  have hSA : newAscCandidates G (n - 1) st0 = Finset.univ := by
    ext x
    rw [mem_newAscCandidates, ascThreshold_eq]
    simp [st0]
  have hSD : newDescCandidates G (n - 1) st0 = Finset.univ := by
    ext x
    rw [mem_newDescCandidates, descThreshold_eq]
    simp [st0]
  have hch : chooseProcess G (n - 1) (n - 1) policy st0 = (.asc, .desc) := by
    cases policy with
    | literal =>
      have h := chooseProcess_literal_else G (n - 1) (n - 1) st0
      simp only [st0, initSortState_proc, initSortState_candAsc, initSortState_candDesc, hSA, hSD,
        Finset.card_empty, Finset.card_univ, Fintype.card_fin, zero_add] at h
      exact h (by omega) (by omega)
    | guarded =>
      have h := chooseProcess_guarded_else G (n - 1) (n - 1) st0
      simp only [st0, initSortState_proc, initSortState_candAsc, initSortState_candDesc,
        initSortState_sortedAsc, initSortState_sortedDesc, hSA, hSD, ascThreshold_eq,
        descThreshold_eq, Finset.card_empty, Finset.card_univ, Fintype.card_fin, zero_add] at h
      have h' := h (by omega) (by omega)
      simpa [st0] using h'
  have hstep1 : candidateSortSteps G (canonicalCmp n) (n - 1) (n - 1) policy 1 =
      runSubroutine G (canonicalCmp n) (n - 1) (n - 1) .asc .desc st0 := by
    rw [candidateSortSteps_succ, candidateSortSteps_zero,
      candidateSortStep_of_nonempty G _ (n - 1) (n - 1) policy hneU, hch]
  have hpool : st0.candAsc ∪ newAscCandidates G (n - 1) st0 = Finset.univ := by
    rw [hSA]; simp [st0]
  have h1 :
      n - 1 ≤ (candidateSortSteps G (canonicalCmp n) (n - 1) (n - 1) policy 1).verifications ∧
      n - 1 ≤ (candidateSortSteps G (canonicalCmp n) (n - 1) (n - 1) policy 1).minHeapInsertVerifs ∧
      Real.log (n : ℝ) ≤
        logHeapSum (candidateSortSteps G (canonicalCmp n) (n - 1) (n - 1) policy 1) := by
    rw [hstep1, runSubroutine_asc_spec G (canonicalVal_injective n) (canonicalCmp_spec n)
      (n - 1) (n - 1) .desc st0 x0
      (by rw [hpool]; exact Finset.mem_univ _)
      (by
        intro y _
        exact (canonicalVal_strictMono n).monotone (by rw [Fin.le_def, hx0_val]; omega))]
    dsimp only
    rw [hpool, hSA, Finset.card_univ, Fintype.card_fin]
    have hgt1 : n > 1 := by omega
    refine ⟨by simp [st0], by simp [st0, hgt1], ?_⟩
    rw [logHeapSum_eq]
    simp [st0]
  have hmono := candidateSortSteps_mono G (canonicalCmp n) (n - 1) (n - 1) policy
    (t₁ := 1) (t₂ := n) (by omega)
  rw [← candidateSortState_eq] at hmono
  exact ⟨hhas, le_trans h1.1 hmono.1, le_trans h1.2.1 hmono.2.1, le_trans h1.2.2 hmono.2.2.1⟩

end LiteralSingleEdgeExplosion

end Papers.arxiv_2310_14113
