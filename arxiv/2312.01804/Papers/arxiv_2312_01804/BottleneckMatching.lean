module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2312_01804.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Bottleneck `k`-Cardinality Bipartite Matching (Lemma 3)

This module formalizes **Lemma 3 (`matching-k-min-sum`)** of arXiv:2312.01804: given a bipartite
graph having a perfect matching, edge weights, and `k ≤ |V|/2`, a `k`-cardinality matching
minimizing the maximum edge weight exists (proved abstractly over arbitrary linearly ordered
weights such as `ℝ≥0`) and can be computed in polynomial time (proved constructively over `ℚ` via
`Cslib.Complexity.BipartitePerfectMatching.maximumMatching`).

## Main definitions

* `Papers.arxiv_2312_01804.HasKMatchingMaxWeightLe`: existence of a `k`-cardinality matching of
  maximum edge weight at most `t`.
* `Papers.arxiv_2312_01804.IsOptimalBottleneckKMatching`: optimality predicate for a
  `k`-cardinality bottleneck matching.
* `Papers.arxiv_2312_01804.WeightedBipartiteInstance`,
  `Papers.arxiv_2312_01804.solveBottleneckKMatchingRat`: polynomial-time solver for Lemma 3 on
  `ℚ`-weighted bipartite graphs.

## Main results

* `Papers.arxiv_2312_01804.exists_optimalBottleneckKMatching`: **Lemma 3 (existence)** over
  arbitrary linearly ordered weights (including `ℝ≥0`).
* `Papers.arxiv_2312_01804.isOptimalBottleneckKMatching_solveBottleneckKMatchingRat` and
  `Papers.arxiv_2312_01804.computableInPolyTime_solveBottleneckKMatchingRat`: **Lemma 3
  (`matching-k-min-sum`, polynomial time)**.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Cslib.Algorithms.Lean.MaxFlow Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lemma 3 (`matching-k-min-sum`): Bottleneck `k`-Cardinality Bipartite Matching -/

section BottleneckAbstract

variable {L R W : Type*} [LinearOrder W]

/-- The threshold subgraph of `E` keeping only edges of weight at most `t`. -/
def thresholdBipartite (E : L × R → Bool) (w : L × R → W) (t : W) : L × R → Bool :=
  fun e => E e && decide (w e ≤ t)

/-- Existence of a matching in `E` of cardinality `k` whose every edge has weight at most `t`. -/
def HasKMatchingMaxWeightLe (E : L × R → Bool) (w : L × R → W) (k : ℕ) (t : W) : Prop :=
  ∃ M : Finset (L × R), IsMatching E M ∧ M.card = k ∧ ∀ e ∈ M, w e ≤ t

/-- `M` is an optimal `k`-cardinality bottleneck matching in `(E, w)` if it is a matching of size
`k` and no `k`-cardinality matching has strictly smaller maximum edge weight. -/
def IsOptimalBottleneckKMatching (E : L × R → Bool) (w : L × R → W) (k : ℕ)
    (M : Finset (L × R)) : Prop :=
  IsMatching E M ∧ M.card = k ∧
    ∀ M' : Finset (L × R), IsMatching E M' → M'.card = k →
      ∀ t : W, (∀ e ∈ M', w e ≤ t) → ∀ e ∈ M, w e ≤ t

theorem thresholdBipartite_eq_true_iff (E : L × R → Bool) (w : L × R → W) (t : W) (e : L × R) :
    thresholdBipartite E w t e = true ↔ E e = true ∧ w e ≤ t := by
  simp [thresholdBipartite]

theorem isMatching_subset {E : L × R → Bool} {M M' : Finset (L × R)}
    (hM : IsMatching E M) (hsub : M' ⊆ M) : IsMatching E M' :=
  ⟨fun e he => hM.1 e (hsub he),
    fun u v₁ v₂ h1 h2 => hM.2.1 u v₁ v₂ (hsub h1) (hsub h2),
    fun u₁ u₂ v h1 h2 => hM.2.2 u₁ u₂ v (hsub h1) (hsub h2)⟩

theorem isMatching_thresholdBipartite_iff (E : L × R → Bool) (w : L × R → W) (t : W)
    (M : Finset (L × R)) :
    IsMatching (thresholdBipartite E w t) M ↔ IsMatching E M ∧ ∀ e ∈ M, w e ≤ t := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun e he => ((thresholdBipartite_eq_true_iff E w t e).mp (h1 e he)).1, h2, h3⟩,
      fun e he => ((thresholdBipartite_eq_true_iff E w t e).mp (h1 e he)).2⟩
  · rintro ⟨⟨h1, h2, h3⟩, hw⟩
    exact ⟨fun e he => (thresholdBipartite_eq_true_iff E w t e).mpr ⟨h1 e he, hw e he⟩, h2, h3⟩

/-- Existence of a `k`-cardinality matching of max weight `≤ t` is equivalent to the threshold
subgraph `thresholdBipartite E w t` admitting a matching of cardinality at least `k`. -/
theorem hasKMatchingMaxWeightLe_iff_exists_matching_ge (E : L × R → Bool) (w : L × R → W)
    (k : ℕ) (t : W) :
    HasKMatchingMaxWeightLe E w k t ↔
      ∃ M : Finset (L × R), IsMatching (thresholdBipartite E w t) M ∧ k ≤ M.card := by
  constructor
  · rintro ⟨M, hM, hcard, hw⟩
    exact ⟨M, (isMatching_thresholdBipartite_iff E w t M).mpr ⟨hM, hw⟩, hcard.ge⟩
  · rintro ⟨M, hM, hcard⟩
    obtain ⟨M', hsub, hcard'⟩ := Finset.exists_subset_card_eq hcard
    have hM' := isMatching_subset hM hsub
    obtain ⟨hME, hMw⟩ := (isMatching_thresholdBipartite_iff E w t M').mp hM'
    exact ⟨M', hME, hcard', hMw⟩

/-- Any maximum-cardinality matching of `thresholdBipartite E w t` certifies whether
`HasKMatchingMaxWeightLe E w k t` holds. -/
theorem hasKMatchingMaxWeightLe_iff_le_card_maxMatching {E : L × R → Bool} {w : L × R → W}
    {k : ℕ} {t : W} {M : Finset (L × R)}
    (hmax : IsMaxMatching (thresholdBipartite E w t) M) :
    HasKMatchingMaxWeightLe E w k t ↔ k ≤ M.card := by
  rw [hasKMatchingMaxWeightLe_iff_exists_matching_ge]
  exact ⟨fun ⟨M', hM', hk⟩ => hk.trans (hmax.2 M' hM'), fun hk => ⟨M, hmax.1, hk⟩⟩

/-- **Lemma 3 (existence over arbitrary linearly ordered weights, e.g. `ℝ≥0`)**:
if a finite bipartite graph `(E, w)` has a matching of cardinality at least `k` (in particular, if
it has a perfect matching and `k ≤ |L|`), then it admits an optimal `k`-cardinality bottleneck
matching. -/
theorem exists_optimalBottleneckKMatching [Finite L] [Finite R]
    (E : L × R → Bool) (w : L × R → W) {k : ℕ}
    (hex : ∃ M : Finset (L × R), IsMatching E M ∧ k ≤ M.card) :
    ∃ M : Finset (L × R), IsOptimalBottleneckKMatching E w k M := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype R := Fintype.ofFinite R
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨∅, ⟨fun _ h => by simp at h, fun _ _ _ h => by simp at h,
      fun _ _ _ h => by simp at h⟩, rfl, fun _ _ _ _ _ _ h => by simp at h⟩
  · obtain ⟨M0, hM0, hkM0⟩ := hex
    obtain ⟨M1, hsub1, hcard1⟩ := Finset.exists_subset_card_eq hkM0
    have hM1 : IsMatching E M1 := isMatching_subset hM0 hsub1
    -- The set of feasible threshold weights among all edge weights of `E` is nonempty and finite.
    let candW : Finset W :=
      (Finset.univ.filter fun e : L × R => E e = true).image w
    let feasW : Finset W := candW.filter fun t => HasKMatchingMaxWeightLe E w k t
    have hM1_ne : M1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e0, he0, he0_max⟩ := M1.exists_max_image w hM1_ne
    have hfeas_ne : feasW.Nonempty := by
      refine ⟨w e0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e0, ?_, rfl⟩,
        ⟨M1, hM1, hcard1, fun e he => he0_max e he⟩⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM1.1 e0 he0⟩
    obtain ⟨tStar, htStar_mem, htStar_min⟩ := feasW.exists_min_image id hfeas_ne
    obtain ⟨MStar, hMStar, hcardStar, hwStar⟩ := (Finset.mem_filter.mp htStar_mem).2
    refine ⟨MStar, hMStar, hcardStar, fun M' hM' hcard' t ht e he => ?_⟩
    have hM'_ne : M'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e', he', he'_max⟩ := M'.exists_max_image w hM'_ne
    have he'_feas : w e' ∈ feasW := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', ?_, rfl⟩,
        ⟨M', hM', hcard', fun x hx => he'_max x hx⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'.1 e' he'⟩
    have hle : tStar ≤ w e' := htStar_min (w e') he'_feas
    exact (hwStar e he).trans (hle.trans (ht e' he'))

/-- Corollary for bipartite graphs with a perfect matching (`HasPerfectMatching E`, `k ≤ |V|`). -/
theorem exists_optimalBottleneckKMatching_of_perfectMatching {V : Type*} [Fintype V]
    (E : V × V → Bool) (w : V × V → W) {k : ℕ}
    (hpm : Cslib.Circuits.BipartiteMatching.HasPerfectMatching E) (hk : k ≤ Fintype.card V) :
    ∃ M : Finset (V × V), IsOptimalBottleneckKMatching E w k M := by
  classical
  obtain ⟨M, hM, hcard⟩ := (hasPerfectMatching_iff_exists_matching_card E).mp hpm
  exact exists_optimalBottleneckKMatching E w ⟨M, hM, hcard ▸ hk⟩

end BottleneckAbstract

/-! ### Polynomial-Time Bottleneck `k`-Cardinality Matching Solver (Lemma 3) -/

/-- Cardinality of a matching edge list on `Fin n × Fin n`, counted by matched left endpoints. -/
def matchingCard (n : ℕ) (M : List (ℕ × ℕ)) : ℕ :=
  (List.range n).countP fun u => M.any fun e => e.1 == u

/-- `matchingCard` agrees with the cardinality of `edgeSet` for `maximumMatching`. -/
theorem matchingCard_eq_card_edgeSet {w : List Bool} {n : ℕ} :
    matchingCard n (BipartitePerfectMatching.maximumMatching w n) =
      (BipartitePerfectMatching.edgeSet n (BipartitePerfectMatching.maximumMatching w n)).card := by
  classical
  set M := BipartitePerfectMatching.maximumMatching w n
  set S := BipartitePerfectMatching.edgeSet n M
  have hmatch := (BipartitePerfectMatching.isMaxMatching_maximumMatching w n).1
  rw [matchingCard, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  -- Bijection between matched left indices `u ∈ Fin n` and matching edges `e ∈ S`.
  have hex : ∀ u ∈ ((List.range n).filter fun u => M.any fun p => p.1 == u).toFinset,
      ∃ e : Fin n × Fin n, e ∈ S ∧ e.1.val = u := by
    intro u hu
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
      beq_iff_eq] at hu
    obtain ⟨hu_lt, e, heM, he1⟩ := hu
    have hlt := BipartitePerfectMatching.lt_of_mem_maximumMatching heM
    refine ⟨(⟨u, hu_lt⟩, ⟨e.2, hlt.2⟩), BipartitePerfectMatching.mem_edgeSet.mpr ?_, rfl⟩
    rcases e with ⟨e1, e2⟩
    dsimp only at he1 ⊢
    exact he1 ▸ heM
  refine Finset.card_bij (fun u hu => Classical.choose (hex u hu)) ?_ ?_ ?_
  · intro u hu
    exact (Classical.choose_spec (hex u hu)).1
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Classical.choose_spec (hex u₁ hu₁)).2
    have h2 := (Classical.choose_spec (hex u₂ hu₂)).2
    rw [← h1, ← h2, heq]
  · intro e heS
    have heM : ((e.1 : ℕ), (e.2 : ℕ)) ∈ M := BipartitePerfectMatching.mem_edgeSet.mp heS
    have hmem : e.1.val ∈ ((List.range n).filter fun u => M.any fun p => p.1 == u).toFinset := by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
      exact ⟨e.1.isLt, ⟨(e.1.val, e.2.val), heM, rfl⟩⟩
    refine ⟨e.1.val, hmem, ?_⟩
    set c := Classical.choose (hex e.1.val hmem)
    have hspec : c ∈ S ∧ c.1.val = e.1.val := Classical.choose_spec (hex e.1.val hmem)
    have h1 : c.1 = e.1 := Fin.ext hspec.2
    have hmem_S : (e.1, c.2) ∈ S := by
      rw [← h1]
      exact hspec.1
    apply Prod.ext h1
    exact hmatch.2.1 e.1 c.2 e.2 hmem_S heS

/-- Concrete `n × n` rational-weighted bipartite graph instance for Lemma 3. -/
@[ext]
structure WeightedBipartiteInstance where
  /-- Number of vertices on each side (`|A| = |B| = numSide`). -/
  numSide : ℕ
  /-- Row-major `numSide * numSide` adjacency bit-string (`bit v + numSide * u` for `(u, v)`). -/
  adj : List Bool
  /-- Row-major `numSide * numSide` list of edge weights `w(u, v) : ℚ`. -/
  weights : List ℚ
  /-- Target matching cardinality `k`. -/
  cardTarget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `WeightedBipartiteInstance`. -/
enc_structure encWeightedBipartite : WeightedBipartiteInstance where
  numSide : encUnary,
  adj : encBits,
  weights : (encList encRat),
  cardTarget : encNat

/-- Edge weight function `Fin inst.numSide × Fin inst.numSide → ℚ` read from `inst.weights`. -/
def WeightedBipartiteInstance.weightFn (inst : WeightedBipartiteInstance) :
    Fin inst.numSide × Fin inst.numSide → ℚ :=
  fun e => inst.weights.getD (e.2.val + inst.numSide * e.1.val) 0

/-- Row-major adjacency bit-string of the threshold subgraph `{e ∈ E : w(e) ≤ t}`. -/
def thresholdWordRat (n : ℕ) (adj : List Bool) (weights : List ℚ) (t : ℚ) : List Bool :=
  (List.range (n * n)).map fun idx => adj.getD idx false && decide (weights.getD idx 0 ≤ t)

private theorem graph_thresholdWordRat (inst : WeightedBipartiteInstance) (t : ℚ) :
    BipartitePerfectMatching.graph (thresholdWordRat inst.numSide inst.adj inst.weights t)
      inst.numSide =
      thresholdBipartite (BipartitePerfectMatching.graph inst.adj inst.numSide)
        inst.weightFn t := by
  funext ⟨u, v⟩
  have hidx : v.val + inst.numSide * u.val < inst.numSide * inst.numSide := by
    have h1 : (u.val + 1) * inst.numSide ≤ inst.numSide * inst.numSide :=
      Nat.mul_le_mul_right inst.numSide u.isLt
    have h2 : (u.val + 1) * inst.numSide = inst.numSide * u.val + inst.numSide := by ring
    have hv := v.isLt
    omega
  simp only [BipartitePerfectMatching.graph, BipartitePerfectMatching.adj, thresholdWordRat,
    thresholdBipartite, WeightedBipartiteInstance.weightFn]
  rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
  rfl

/-- Extract the first `k` distinct-left-endpoint edges of a matching edge list on `Fin n`. -/
def takeKMatchingEdges (n k : ℕ) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range n).filterMap fun u => M.find? fun e => e.1 == u).take k

/-- Polynomial-time solver for Lemma 3 (`matching-k-min-sum`): finds the minimum feasible edge
weight `t*` via `maximumMatching` on threshold subgraphs and extracts a `k`-cardinality matching. -/
def solveBottleneckKMatchingRat (inst : WeightedBipartiteInstance) : List (ℕ × ℕ) :=
  let n := inst.numSide
  let k := inst.cardTarget
  if k == 0 then []
  else
    let feas (t : ℚ) : Bool :=
      decide (k ≤ matchingCard n
        (BipartitePerfectMatching.maximumMatching (thresholdWordRat n inst.adj inst.weights t) n))
    let cands : List ℚ :=
      ((List.range (n * n)).filter fun idx => inst.adj.getD idx false).map fun idx =>
        inst.weights.getD idx 0
    match cands.find? fun t => feas t && cands.all fun t' => !(decide (t' < t) && feas t') with
    | some tStar =>
      takeKMatchingEdges n k
        (BipartitePerfectMatching.maximumMatching
          (thresholdWordRat n inst.adj inst.weights tStar) n)
    | none => []

private theorem isMatching_takeKMatchingEdges {w : List Bool} {n k : ℕ}
    (hk : k ≤ (BipartitePerfectMatching.edgeSet n
      (BipartitePerfectMatching.maximumMatching w n)).card) :
    let M := takeKMatchingEdges n k (BipartitePerfectMatching.maximumMatching w n)
    IsMatching (BipartitePerfectMatching.graph w n) (BipartitePerfectMatching.edgeSet n M) ∧
      (BipartitePerfectMatching.edgeSet n M).card = k := by
  classical
  set raw := BipartitePerfectMatching.maximumMatching w n
  set S := BipartitePerfectMatching.edgeSet n raw
  have hraw := (BipartitePerfectMatching.isMaxMatching_maximumMatching w n).1
  set L := (List.range n).filterMap fun u => raw.find? fun e => e.1 == u
  have hL_sub : ∀ e ∈ L, e ∈ raw := by
    intro e he
    simp only [L, List.mem_filterMap, List.mem_range] at he
    obtain ⟨_, _, hfind⟩ := he
    exact List.mem_of_find?_eq_some hfind
  have hL_nodup : L.Nodup := by
    have hmap : L.map Prod.fst = (List.range n).filter fun u => raw.any fun e => e.1 == u := by
      have aux : ∀ xs : List ℕ,
          (xs.filterMap fun u => raw.find? fun e => e.1 == u).map Prod.fst =
            xs.filter fun u => raw.any fun e => e.1 == u := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          cases hfind : raw.find? (fun e => e.1 == x) with
          | none =>
            have hany : (raw.any fun e => e.1 == x) = false := by
              rw [List.any_eq_false]
              intro e he
              exact List.find?_eq_none.mp hfind e he
            rw [hany]; exact ih
          | some e =>
            have he1_b := List.find?_some (p := fun e : ℕ × ℕ => e.1 == x) hfind
            have he1 : e.1 = x := beq_iff_eq.mp he1_b
            have hany : (raw.any fun e => e.1 == x) = true :=
              List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hfind, beq_iff_eq.mpr he1⟩
            rw [hany, ite_eq_left rfl, List.map_cons, he1, ih]
      exact aux (List.range n)
    exact List.Nodup.of_map Prod.fst (hmap ▸ List.nodup_range.filter _)
  have hL_len : L.length = S.card := by
    have hlen : L.length = (L.map Prod.fst).length := (List.length_map _).symm
    have hmap : L.map Prod.fst = (List.range n).filter fun u => raw.any fun e => e.1 == u := by
      have aux : ∀ xs : List ℕ,
          (xs.filterMap fun u => raw.find? fun e => e.1 == u).map Prod.fst =
            xs.filter fun u => raw.any fun e => e.1 == u := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          cases hfind : raw.find? (fun e => e.1 == x) with
          | none =>
            have hany : (raw.any fun e => e.1 == x) = false := by
              rw [List.any_eq_false]; intro e he; exact List.find?_eq_none.mp hfind e he
            rw [hany]; exact ih
          | some e =>
            have he1_b := List.find?_some (p := fun e : ℕ × ℕ => e.1 == x) hfind
            have he1 : e.1 = x := beq_iff_eq.mp he1_b
            have hany : (raw.any fun e => e.1 == x) = true :=
              List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hfind, beq_iff_eq.mpr he1⟩
            rw [hany, ite_eq_left rfl, List.map_cons, he1, ih]
      exact aux (List.range n)
    rw [hlen, hmap, ← List.countP_eq_length_filter]
    exact matchingCard_eq_card_edgeSet
  set M := L.take k
  have hM_sub : BipartitePerfectMatching.edgeSet n M ⊆ S := by
    intro e he
    rw [BipartitePerfectMatching.mem_edgeSet] at he ⊢
    exact hL_sub _ (List.mem_of_mem_take he)
  refine ⟨isMatching_subset hraw hM_sub, ?_⟩
  have hM_nodup : M.Nodup := hL_nodup.take
  have hM_len : M.length = k := List.length_take_of_le (hL_len ▸ hk)
  have hcard_eq : M.toFinset.card = (BipartitePerfectMatching.edgeSet n M).card := by
    refine Finset.card_bij
      (fun p hp =>
        have hpraw : p ∈ raw := hL_sub p (List.mem_of_mem_take (List.mem_toFinset.mp hp))
        have hlt := BipartitePerfectMatching.lt_of_mem_maximumMatching hpraw
        ((⟨p.1, hlt.1⟩ : Fin n), (⟨p.2, hlt.2⟩ : Fin n))) ?_ ?_ ?_
    · intro p hp
      exact BipartitePerfectMatching.mem_edgeSet.mpr (List.mem_toFinset.mp hp)
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg (fun e : Fin n × Fin n => e.1.val) heq)
        (congrArg (fun e : Fin n × Fin n => e.2.val) heq)
    · intro e he
      exact ⟨(e.1.val, e.2.val), List.mem_toFinset.mpr (BipartitePerfectMatching.mem_edgeSet.mp he),
        Prod.ext (Fin.eta e.1 e.1.isLt) (Fin.eta e.2 e.2.isLt)⟩
  change (BipartitePerfectMatching.edgeSet n M).card = k
  rw [← hcard_eq, List.toFinset_card_of_nodup hM_nodup, hM_len]

/-- **Lemma 3 (`matching-k-min-sum`, correctness)**: on any `n × n` rational-weighted bipartite
graph having a matching of cardinality at least `k` (in particular any graph having a perfect
matching with `k ≤ n`), `solveBottleneckKMatchingRat` returns an optimal `k`-cardinality bottleneck
matching. -/
theorem isOptimalBottleneckKMatching_solveBottleneckKMatchingRat
    (inst : WeightedBipartiteInstance)
    (hex : ∃ M : Finset (Fin inst.numSide × Fin inst.numSide),
      IsMatching (BipartitePerfectMatching.graph inst.adj inst.numSide) M ∧
        inst.cardTarget ≤ M.card) :
    IsOptimalBottleneckKMatching
      (BipartitePerfectMatching.graph inst.adj inst.numSide)
      inst.weightFn inst.cardTarget
      (BipartitePerfectMatching.edgeSet inst.numSide (solveBottleneckKMatchingRat inst)) := by
  classical
  set n := inst.numSide
  set k := inst.cardTarget
  set E := BipartitePerfectMatching.graph inst.adj n
  set w := inst.weightFn
  unfold solveBottleneckKMatchingRat
  dsimp only
  by_cases hk0 : k = 0
  · rw [beq_iff_eq.mpr hk0, ite_eq_left rfl]
    have hempty : BipartitePerfectMatching.edgeSet n [] = ∅ := by
      ext e; simp [BipartitePerfectMatching.mem_edgeSet]
    rw [hempty, hk0]
    exact ⟨⟨fun _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩,
      rfl, fun _ _ _ _ _ _ h => by simp at h⟩
  · rw [ite_eq_right (by simpa [beq_iff_eq] using hk0)]
    set feas : ℚ → Bool := fun t => decide (k ≤ matchingCard n
      (BipartitePerfectMatching.maximumMatching (thresholdWordRat n inst.adj inst.weights t) n))
    set cands : List ℚ :=
      ((List.range (n * n)).filter fun idx => inst.adj.getD idx false).map fun idx =>
        inst.weights.getD idx 0
    have hfeas_iff : ∀ t : ℚ, feas t = true ↔ HasKMatchingMaxWeightLe E w k t := fun t => by
      dsimp only [feas]
      rw [decide_eq_true_eq, matchingCard_eq_card_edgeSet]
      have hmax := BipartitePerfectMatching.isMaxMatching_maximumMatching
        (thresholdWordRat n inst.adj inst.weights t) n
      rw [graph_thresholdWordRat] at hmax
      exact (hasKMatchingMaxWeightLe_iff_le_card_maxMatching hmax).symm
    have hcands_mem : ∀ e : Fin n × Fin n, E e = true → w e ∈ cands := fun e he => by
      dsimp only [cands]
      rw [List.mem_map]
      have hidx : e.2.val + n * e.1.val < n * n := by
        have h1 : (e.1.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n e.1.isLt
        have h2 : (e.1.val + 1) * n = n * e.1.val + n := by ring
        have := e.2.isLt
        omega
      refine ⟨e.2.val + n * e.1.val, List.mem_filter.mpr ⟨List.mem_range.mpr hidx, he⟩, rfl⟩
    -- Obtain an optimal matching from the abstract existence theorem to find its max weight `tOpt`.
    obtain ⟨MOpt, hMOpt_match, hMOpt_card, hMOpt_opt⟩ :=
      exists_optimalBottleneckKMatching E w hex
    have hMOpt_ne : MOpt.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨eOpt, heOpt, heOpt_max⟩ := MOpt.exists_max_image w hMOpt_ne
    have htOpt_cands : w eOpt ∈ cands := hcands_mem eOpt (hMOpt_match.1 eOpt heOpt)
    have htOpt_pred : (feas (w eOpt) &&
        cands.all fun t' => !(decide (t' < w eOpt) && feas t')) = true := by
      rw [Bool.and_eq_true, hfeas_iff, List.all_eq_true]
      refine ⟨⟨MOpt, hMOpt_match, hMOpt_card, fun e he => heOpt_max e he⟩, fun t' _ => ?_⟩
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
      by_cases hlt : t' < w eOpt
      · right
        by_contra hft
        have hft' : feas t' = true := by cases hf : feas t' <;> simp_all
        obtain ⟨M', hM', hcard', hw'⟩ := (hfeas_iff t').mp hft'
        have hle := hMOpt_opt M' hM' hcard' t' hw' eOpt heOpt
        exact not_lt_of_ge hle hlt
      · exact Or.inl (not_lt.mp hlt)
    -- Therefore `cands.find? ...` succeeds with some `tStar`.
    cases hfind : cands.find? (fun t =>
        feas t && cands.all fun t' => !(decide (t' < t) && feas t')) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind (w eOpt) htOpt_cands
      rw [htOpt_pred] at hnone
      exact absurd rfl hnone
    | some tStar =>
      have hpred := List.find?_some hfind
      rw [Bool.and_eq_true, List.all_eq_true] at hpred
      have hcard_ge : k ≤ (BipartitePerfectMatching.edgeSet n
          (BipartitePerfectMatching.maximumMatching
            (thresholdWordRat n inst.adj inst.weights tStar) n)).card := by
        have h1 : k ≤ matchingCard n (BipartitePerfectMatching.maximumMatching
            (thresholdWordRat n inst.adj inst.weights tStar) n) := decide_eq_true_eq.mp hpred.1
        rwa [matchingCard_eq_card_edgeSet] at h1
      obtain ⟨hM_thr, hM_card⟩ := isMatching_takeKMatchingEdges hcard_ge
      rw [graph_thresholdWordRat] at hM_thr
      obtain ⟨hM_E, hM_w⟩ := (isMatching_thresholdBipartite_iff E w tStar _).mp hM_thr
      refine ⟨hM_E, hM_card, fun M' hM' hcard' t ht e he => ?_⟩
      have hM'_ne : M'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e', he', he'_max⟩ := M'.exists_max_image w hM'_ne
      have he'_cands : w e' ∈ cands := hcands_mem e' (hM'.1 e' he')
      have he'_feas : feas (w e') = true :=
        (hfeas_iff (w e')).mpr ⟨M', hM', hcard', fun x hx => he'_max x hx⟩
      have hnotlt : ¬ (w e' < tStar) := by
        have hall := hpred.2 (w e') he'_cands
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          he'_feas] at hall
        exact hall.resolve_right (by simp)
      exact (hM_w e he).trans ((not_lt.mp hnotlt).trans (ht e' he'))

/-! #### Polynomial-Time Computability of `solveBottleneckKMatchingRat` -/

/-- `matchingCard` is computable in polynomial time (returning unary). -/
theorem computableInPolyTime_matchingCard :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => matchingCard p.1 p.2)
      (encPair encUnary BipartitePerfectMatching.encUnaryEdges) encUnary := by
  let encP := encPair encUnary BipartitePerfectMatching.encUnaryEdges
  have hr : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.1)
      encP (encList encUnary) := range.comp (fst _ _)
  have hM : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => q.1.2)
      (encPair encP encUnary) BipartitePerfectMatching.encUnaryEdges := by fun_prop
  have htest : ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => r.2.1 == r.1.2)
      (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encBool :=
    unary_beq (by fun_prop) (by fun_prop)
  exact countPWithInput hr (anyWithInput hM htest)

private theorem computableInPolyTime_thresholdWordRat :
    ComputableInPolyTime
      (fun p : WeightedBipartiteInstance × ℚ =>
        thresholdWordRat p.1.numSide p.1.adj p.1.weights p.2)
      (encPair encWeightedBipartite encRat) encBits := by
  let encP := encPair encWeightedBipartite encRat
  have hn : ComputableInPolyTime (fun p : WeightedBipartiteInstance × ℚ => p.1.numSide)
      encP encUnary := by fun_prop
  have hr : ComputableInPolyTime
      (fun p : WeightedBipartiteInstance × ℚ => List.range (p.1.numSide * p.1.numSide))
      encP (encList encUnary) := range.comp (unary_mul' hn hn)
  have hadj : ComputableInPolyTime
      (fun q : (WeightedBipartiteInstance × ℚ) × ℕ => q.1.1.adj.getD q.2 false)
      (encPair encP encUnary) encBool := bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hw : ComputableInPolyTime
      (fun q : (WeightedBipartiteInstance × ℚ) × ℕ => q.1.1.weights.getD q.2 0)
      (encPair encP encUnary) encRat := listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hle : ComputableInPolyTime
      (fun q : (WeightedBipartiteInstance × ℚ) × ℕ =>
        decide (q.1.1.weights.getD q.2 0 ≤ q.1.2))
      (encPair encP encUnary) encBool := rat_le' hw (by fun_prop)
  exact mapToBitsWithInput hr (bool_and' hadj hle)

private theorem computableInPolyTime_takeKMatchingEdges :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => takeKMatchingEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) BipartitePerfectMatching.encUnaryEdges)
      BipartitePerfectMatching.encUnaryEdges := by
  let encP := encPair (encPair encUnary encUnary) BipartitePerfectMatching.encUnaryEdges
  -- Compute the filtered list of matched edges by scanning `u ∈ range n` and keeping the first `k`.
  have hfind : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.2.find? fun e => e.1 == q.2)
      (encPair encP encUnary) (encOption (encPair encUnary encUnary)) :=
    findWithInput (by fun_prop) (unary_beq (by fun_prop) (by fun_prop))
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => List.range p.1.1)
      encP (encList encUnary) := range.comp (by fun_prop)
  have hfm : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        (List.range p.1.1).filterMap fun u => p.2.find? fun e => e.1 == u)
      encP BipartitePerfectMatching.encUnaryEdges := by
    have hsing : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => [r.2])
        (encPair (encPair encP encUnary) (encPair encUnary encUnary))
        BipartitePerfectMatching.encUnaryEdges := by
      have hr2 : ComputableInPolyTime
          (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => r.2)
          (encPair (encPair encP encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary) := snd _ _
      have hnil : ComputableInPolyTime
          (fun _ : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => ([] : List (ℕ × ℕ)))
          (encPair (encPair encP encUnary) (encPair encUnary encUnary))
          BipartitePerfectMatching.encUnaryEdges := const []
      exact hr2.cons' hnil
    have hopt_to_list : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
          (q.1.2.find? fun e => e.1 == q.2).elim [] (fun e => [e]))
        (encPair encP encUnary) BipartitePerfectMatching.encUnaryEdges :=
      optionElimWithInput (body := fun _ e => [e]) hfind (const []) hsing
    have hflat := flatMapWith hopt_to_list id' hr
    have heq : (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        (List.range p.1.1).flatMap fun u =>
          (p.2.find? fun e => e.1 == u).elim [] (fun e => [e])) =
        (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
          (List.range p.1.1).filterMap fun u => p.2.find? fun e => e.1 == u) := by
      funext p
      induction List.range p.1.1 with
      | nil => rfl
      | cons a l ih =>
        simp only [List.flatMap_cons, List.filterMap_cons]
        cases p.2.find? (fun e => e.1 == a) <;> simp [ih]
    rwa [heq] at hflat
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        ((List.range p.1.1).filterMap fun u => p.2.find? fun e => e.1 == u).zipIdx)
      encP (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (zipIdx (encPair encUnary encUnary)).comp hfm
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        (((List.range p.1.1).filterMap fun u => p.2.find? fun e => e.1 == u).zipIdx.filter
          fun pair => decide (pair.2 < p.1.2)).map Prod.fst)
      encP BipartitePerfectMatching.encUnaryEdges := by
    have hlt_test : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) => decide (q.2.2 < q.1.1.2))
        (encPair encP (encPair (encPair encUnary encUnary) encUnary)) encBool :=
      unary_lt' ((snd _ _).comp (snd _ _)) ((snd _ _).comp ((fst _ _).comp (fst _ _)))
    have hf := filterWith hlt_test id' hzip
    exact mapWith (f := fun q : ℕ × ((ℕ × ℕ) × ℕ) => q.2.1)
      ((fst (encPair encUnary encUnary) encUnary).comp
        (snd encUnary (encPair (encPair encUnary encUnary) encUnary))) (const 0) hf
  have htake_eq : ∀ (L : List (ℕ × ℕ)) (k : ℕ),
      (L.zipIdx.filter fun pair => decide (pair.2 < k)).map Prod.fst = L.take k := by
    intro L k
    have aux : ∀ (xs : List (ℕ × ℕ)) (off m : ℕ),
        ((xs.zipIdx off).filter fun pair => decide (pair.2 < off + m)).map Prod.fst =
          xs.take m := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons a xs ih =>
        intro off m
        cases m with
        | zero =>
          simp only [List.zipIdx_cons, List.filter_cons, Nat.add_zero, lt_self_iff_false,
            decide_false, List.take_zero]
          have hfalse : ∀ p ∈ xs.zipIdx (off + 1), decide (p.2 < off) = false := by
            intro p hp
            have hge : off + 1 ≤ p.2 := (List.mem_zipIdx hp).1
            simp only [decide_eq_false_iff_not, not_lt]; omega
          rw [List.filter_eq_nil_iff.mpr (by intro p hp; simp [hfalse p hp])]
          rfl
        | succ m =>
          simp only [List.zipIdx_cons, List.filter_cons, List.take_succ_cons]
          rw [ite_eq_left (by simp)]
          simp only [List.map_cons]
          congr 1
          have hsum : off + (m + 1) = (off + 1) + m := by omega
          rw [hsum]
          exact ih (off + 1) m
    simpa [Nat.zero_add] using aux L 0 k
  have hfun_eq : (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      (((List.range p.1.1).filterMap fun u => p.2.find? fun e => e.1 == u).zipIdx.filter
        fun pair => decide (pair.2 < p.1.2)).map Prod.fst) =
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => takeKMatchingEdges p.1.1 p.1.2 p.2) := by
    funext p
    exact htake_eq _ p.1.2
  rwa [hfun_eq] at hfilt

/-- **Lemma 3 (`matching-k-min-sum`, polynomial time)**: `solveBottleneckKMatchingRat` is
computable in polynomial time. -/
theorem computableInPolyTime_solveBottleneckKMatchingRat :
    ComputableInPolyTime solveBottleneckKMatchingRat
      encWeightedBipartite BipartitePerfectMatching.encUnaryEdges := by
  have hn : ComputableInPolyTime (fun inst : WeightedBipartiteInstance => inst.numSide)
      encWeightedBipartite encUnary := by fun_prop
  have hk_b : ComputableInPolyTime (fun inst : WeightedBipartiteInstance => inst.cardTarget)
      encWeightedBipartite encNat := by fun_prop
  have hfeas : ComputableInPolyTime
      (fun p : WeightedBipartiteInstance × ℚ =>
        decide (p.1.cardTarget ≤ matchingCard p.1.numSide
          (BipartitePerfectMatching.maximumMatching
            (thresholdWordRat p.1.numSide p.1.adj p.1.weights p.2) p.1.numSide)))
      (encPair encWeightedBipartite encRat) encBool := by
    have hM := BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp
      (computableInPolyTime_thresholdWordRat.prod (hn.comp (fst _ _)))
    have hcard := unary_to_binary.comp
      (computableInPolyTime_matchingCard.comp ((hn.comp (fst _ _)).prod hM))
    exact binary_le' (hk_b.comp (fst _ _)) hcard
  have hcands : ComputableInPolyTime
      (fun inst : WeightedBipartiteInstance =>
        ((List.range (inst.numSide * inst.numSide)).filter fun idx => inst.adj.getD idx false).map
          fun idx => inst.weights.getD idx 0)
      encWeightedBipartite (encList encRat) := by
    have hr := range.comp (unary_mul' hn hn)
    have hadj_get : ComputableInPolyTime
        (fun q : WeightedBipartiteInstance × ℕ => q.1.adj.getD q.2 false)
        (encPair encWeightedBipartite encUnary) encBool :=
      bitsGetDWithInput (by fun_prop) (snd _ _) false
    have hfilt := filterWith hadj_get id' hr
    have hw_get : ComputableInPolyTime
        (fun q : WeightedBipartiteInstance × ℕ => q.1.weights.getD q.2 0)
        (encPair encWeightedBipartite encUnary) encRat :=
      listGetDWithInput (by fun_prop) (snd _ _) 0
    exact mapWith hw_get id' hfilt
  have hpred : ComputableInPolyTime
      (fun p : WeightedBipartiteInstance × ℚ =>
        decide (p.1.cardTarget ≤ matchingCard p.1.numSide
          (BipartitePerfectMatching.maximumMatching
            (thresholdWordRat p.1.numSide p.1.adj p.1.weights p.2) p.1.numSide)) &&
          (((List.range (p.1.numSide * p.1.numSide)).filter fun idx =>
            p.1.adj.getD idx false).map fun idx => p.1.weights.getD idx 0).all fun t' =>
            !(decide (t' < p.2) &&
              decide (p.1.cardTarget ≤ matchingCard p.1.numSide
                (BipartitePerfectMatching.maximumMatching
                  (thresholdWordRat p.1.numSide p.1.adj p.1.weights t') p.1.numSide))))
      (encPair encWeightedBipartite encRat) encBool := by
    have hall_test : ComputableInPolyTime
        (fun r : (WeightedBipartiteInstance × ℚ) × ℚ =>
          !(decide (r.2 < r.1.2) &&
            decide (r.1.1.cardTarget ≤ matchingCard r.1.1.numSide
              (BipartitePerfectMatching.maximumMatching
                (thresholdWordRat r.1.1.numSide r.1.1.adj r.1.1.weights r.2) r.1.1.numSide))))
        (encPair (encPair encWeightedBipartite encRat) encRat) encBool :=
      bool_not.comp (bool_and'
        (rat_lt' (snd _ _) ((snd _ _).comp (fst _ _)))
        (hfeas.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))
    have hall := allWithInput
      (test := fun p t' =>
        !(decide (t' < p.2) &&
          decide (p.1.cardTarget ≤ matchingCard p.1.numSide
            (BipartitePerfectMatching.maximumMatching
              (thresholdWordRat p.1.numSide p.1.adj p.1.weights t') p.1.numSide))))
      (hcands.comp (fst encWeightedBipartite encRat)) hall_test
    exact bool_and' hfeas hall
  have hfind : ComputableInPolyTime
      (fun inst : WeightedBipartiteInstance =>
        (((List.range (inst.numSide * inst.numSide)).filter fun idx =>
          inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).find? fun t =>
          decide (inst.cardTarget ≤ matchingCard inst.numSide
            (BipartitePerfectMatching.maximumMatching
              (thresholdWordRat inst.numSide inst.adj inst.weights t) inst.numSide)) &&
            (((List.range (inst.numSide * inst.numSide)).filter fun idx =>
              inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).all fun t' =>
              !(decide (t' < t) &&
                decide (inst.cardTarget ≤ matchingCard inst.numSide
                  (BipartitePerfectMatching.maximumMatching
                    (thresholdWordRat inst.numSide inst.adj inst.weights t') inst.numSide))))
      encWeightedBipartite (encOption encRat) :=
    findWithInput hcands hpred
  have hbody : ComputableInPolyTime
      (fun p : WeightedBipartiteInstance × ℚ =>
        takeKMatchingEdges p.1.numSide (min p.1.numSide p.1.cardTarget)
          (BipartitePerfectMatching.maximumMatching
            (thresholdWordRat p.1.numSide p.1.adj p.1.weights p.2) p.1.numSide))
      (encPair encWeightedBipartite encRat) BipartitePerfectMatching.encUnaryEdges := by
    have hM := BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp
      (computableInPolyTime_thresholdWordRat.prod (hn.comp (fst _ _)))
    have hmin_u : ComputableInPolyTime
        (fun p : WeightedBipartiteInstance × ℚ => min p.1.numSide p.1.cardTarget)
        (encPair encWeightedBipartite encRat) encUnary :=
      binary_min_unary' (hn.comp (fst _ _)) (hk_b.comp (fst _ _))
    exact computableInPolyTime_takeKMatchingEdges.comp
      (((hn.comp (fst _ _)).prod hmin_u).prod hM)
  have hbody_eq : (fun p : WeightedBipartiteInstance × ℚ =>
      takeKMatchingEdges p.1.numSide (min p.1.numSide p.1.cardTarget)
        (BipartitePerfectMatching.maximumMatching
          (thresholdWordRat p.1.numSide p.1.adj p.1.weights p.2) p.1.numSide)) =
      (fun p : WeightedBipartiteInstance × ℚ =>
        takeKMatchingEdges p.1.numSide p.1.cardTarget
          (BipartitePerfectMatching.maximumMatching
            (thresholdWordRat p.1.numSide p.1.adj p.1.weights p.2) p.1.numSide)) := by
    funext p
    unfold takeKMatchingEdges
    have hlen : ((List.range p.1.numSide).filterMap fun u =>
        (BipartitePerfectMatching.maximumMatching
          (thresholdWordRat p.1.numSide p.1.adj p.1.weights p.2) p.1.numSide).find?
          fun e => e.1 == u).length ≤ p.1.numSide :=
      (List.length_filterMap_le _ _).trans (by simp)
    by_cases hle : p.1.numSide ≤ p.1.cardTarget
    · rw [Nat.min_eq_left hle, List.take_of_length_le hlen,
        List.take_of_length_le (hlen.trans hle)]
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
  rw [hbody_eq] at hbody
  have hmatch : ComputableInPolyTime
      (fun inst : WeightedBipartiteInstance =>
        match (((List.range (inst.numSide * inst.numSide)).filter fun idx =>
            inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).find? fun t =>
            decide (inst.cardTarget ≤ matchingCard inst.numSide
              (BipartitePerfectMatching.maximumMatching
                (thresholdWordRat inst.numSide inst.adj inst.weights t) inst.numSide)) &&
              (((List.range (inst.numSide * inst.numSide)).filter fun idx =>
                inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).all fun t' =>
                !(decide (t' < t) &&
                  decide (inst.cardTarget ≤ matchingCard inst.numSide
                    (BipartitePerfectMatching.maximumMatching
                      (thresholdWordRat inst.numSide inst.adj inst.weights t') inst.numSide))) with
        | some tStar =>
          takeKMatchingEdges inst.numSide inst.cardTarget
            (BipartitePerfectMatching.maximumMatching
              (thresholdWordRat inst.numSide inst.adj inst.weights tStar) inst.numSide)
        | none => [])
      encWeightedBipartite BipartitePerfectMatching.encUnaryEdges := by
    have helim := optionElimWithInput
      (body := fun inst tStar =>
        takeKMatchingEdges inst.numSide inst.cardTarget
          (BipartitePerfectMatching.maximumMatching
            (thresholdWordRat inst.numSide inst.adj inst.weights tStar) inst.numSide))
      hfind (const []) hbody
    have heq : (fun inst : WeightedBipartiteInstance =>
        ((((List.range (inst.numSide * inst.numSide)).filter fun idx =>
            inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).find? fun t =>
            decide (inst.cardTarget ≤ matchingCard inst.numSide
              (BipartitePerfectMatching.maximumMatching
                (thresholdWordRat inst.numSide inst.adj inst.weights t) inst.numSide)) &&
              (((List.range (inst.numSide * inst.numSide)).filter fun idx =>
                inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).all fun t' =>
                !(decide (t' < t) &&
                  decide (inst.cardTarget ≤ matchingCard inst.numSide
                    (BipartitePerfectMatching.maximumMatching
                      (thresholdWordRat inst.numSide inst.adj inst.weights t') inst.numSide)))).elim
          [] fun tStar =>
            takeKMatchingEdges inst.numSide inst.cardTarget
              (BipartitePerfectMatching.maximumMatching
                (thresholdWordRat inst.numSide inst.adj inst.weights tStar) inst.numSide)) =
        (fun inst : WeightedBipartiteInstance =>
          match (((List.range (inst.numSide * inst.numSide)).filter fun idx =>
              inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).find? fun t =>
              decide (inst.cardTarget ≤ matchingCard inst.numSide
                (BipartitePerfectMatching.maximumMatching
                  (thresholdWordRat inst.numSide inst.adj inst.weights t) inst.numSide)) &&
                (((List.range (inst.numSide * inst.numSide)).filter fun idx =>
                  inst.adj.getD idx false).map fun idx => inst.weights.getD idx 0).all fun t' =>
                  !(decide (t' < t) &&
                    decide (inst.cardTarget ≤ matchingCard inst.numSide
                      (BipartitePerfectMatching.maximumMatching
                        (thresholdWordRat inst.numSide inst.adj inst.weights t')
                        inst.numSide))) with
          | some tStar =>
            takeKMatchingEdges inst.numSide inst.cardTarget
              (BipartitePerfectMatching.maximumMatching
                (thresholdWordRat inst.numSide inst.adj inst.weights tStar) inst.numSide)
          | none => []) := by
      funext inst; cases List.find? _ _ <;> rfl
    rwa [heq] at helim
  have hcond : ComputableInPolyTime (fun inst : WeightedBipartiteInstance => inst.cardTarget == 0)
      encWeightedBipartite encBool := by
    have h0 := binary_le' hk_b (const 0)
    have heq : (fun inst : WeightedBipartiteInstance => decide (inst.cardTarget ≤ 0)) =
        (fun inst : WeightedBipartiteInstance => inst.cardTarget == 0) := by
      funext inst; apply Bool.eq_iff_iff.mpr; simp
    rwa [heq] at h0
  exact hcond.ite (const []) hmatch


end Papers.arxiv_2312_01804
