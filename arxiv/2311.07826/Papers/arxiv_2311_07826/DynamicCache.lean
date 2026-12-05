module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakikat Singh, "Adaptive Search
   Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance",
   arXiv:2311.07826, https://arxiv.org/abs/2311.07826, DOI:
   https://doi.org/10.13140/RG.2.2.34751.69281. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Paging.LRU
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2311_07826.BinarySearch
public import Papers.arxiv_2311_07826.InterpolationSearch
public import Papers.arxiv_2311_07826.UniformInterpolation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dynamic Algorithm Selection, LRU Caching, and Space/Time Guarantees

This module formalizes Section 3 (*Proposed Dynamic Search Algorithm* and *Caching Strategy*) and
Section 4 (*Theoretical Analysis*: time complexity in uniform vs. non-uniform regimes, `O(1)`
algorithmic space, and `S(k) = O(k)` cache space complexity) of Hakikat Singh, *Adaptive Search
Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance*
(`arXiv:2311.07826`, `paper.md:140-298`).

The LRU eviction mechanism directly builds on and certifies equivalence with the upstream
`CslibFrontier.DataStructure.Paging.LRU` library (`lruNext`, `lruRun`, `lruFaults`,
`lruStrategy`, and Sleator–Tarjan `k`-competitiveness).

## Main definitions

* `Papers.arxiv_2311_07826.SearchCache`: duplicate-free, capacity-bounded (`size ≤ cap`)
  key-value LRU cache with `getCachedResult`, `cacheResult`, `evictLRU`, and `access`.
* `Papers.arxiv_2311_07826.shouldUseInterpolationDefault`: Section 3's example size threshold
  `arr.size > 10` (`paper.md:152-158`).
* `Papers.arxiv_2311_07826.dynamicSearchWithSteps`, `dynamicSearch`, `dynamicSearchSteps`:
  parameterized dynamic search switching between interpolation search and binary search.
* `Papers.arxiv_2311_07826.cachedDynamicSearch`: dynamic search integrated with an LRU
  `SearchCache`.
* `Papers.arxiv_2311_07826.JavaCacheState`, `javaCacheResult`: faithful model of the literal
  Java `Cache.cacheResult` implementation (`paper.md:260-266`) for the formalization note witness.

## Main results

* `lruCache_space_isBigO`, `SearchCache.size_isBigO`: `S(k) = O(k)` cache space complexity
  (Section 4, `paper.md:291-297`).
* `lruCache_isCompetitive`, `lruCache_isCompetitiveAnyInit`, `lruCache_faults_amortized_bound`:
  direct upstream `CslibFrontier` `k`-competitiveness of the LRU eviction rule.
* `SearchCache.access_keys_eq_lruNext`: exact key-recency correspondence between `SearchCache` and
  `Cslib.DataStructure.Paging.lruNext`.
* `dynamicSearch_some_spec`, `dynamicSearch_none_iff`, `dynamicSearch_isSome_iff`: total
  correctness for every selection predicate `useInterp`.
* `dynamicSearchSteps_nonUniform_le`, `dynamicSearchSteps_nonUniform_isBigO`: `O(log n)` time
  complexity on non-uniform workloads routed to binary search (Section 4, Item 2).
* `dynamicSearchSteps_uniform_expected_le`, `dynamicSearchSteps_uniform_expected_isBigO`:
  `O(log log n)` expected time complexity on uniformly distributed workloads routed to
  interpolation search (Section 4, Item 1).
* `cachedDynamicSearch_coherent`, `cachedDynamicSearch_repeat_zero_probes`: correctness and
  zero-probe temporal locality under LRU caching.
* `shouldUseInterpolationDefault_irregular_linear` and `javaCacheResult_duplicate_bug_witness`:
  compiled witnesses for the two Section 3 implementation remarks in `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2311_07826

open Asymptotics Filter Cslib.DataStructure.Paging

/-! ### Upstream `CslibFrontier` LRU Paging & `S(k) = O(k)` Space Complexity -/

/-- `Cslib.DataStructure.Paging.lruRun` preserves duplicate-freeness across any request trace. -/
theorem lruRun_nodup {α : Type} [DecidableEq α] (k : ℕ) {q : List α} (hq : q.Nodup)
    (reqs : List α) : (lruRun k q reqs).Nodup := by
  induction reqs generalizing q with
  | nil => exact hq
  | cons p ps ih => exact ih (nodup_lruNext hq p)

/-- `Cslib.DataStructure.Paging.lruRun` preserves the capacity bound `length ≤ k` across any
request trace (Section 4, `paper.md:291-297`). -/
theorem lruRun_length_le {α : Type} [DecidableEq α] (k : ℕ) {q : List α} (hq : q.length ≤ k)
    (reqs : List α) : (lruRun k q reqs).length ≤ k := by
  induction reqs generalizing q with
  | nil => exact hq
  | cons p ps ih => exact ih (length_lruNext_le hq p)

/-- **LRU Cache Space Complexity `S(k) = O(k)`** (Section 4, *Caching Mechanism*,
`paper.md:291-297`): for any sequence of valid initial LRU caches `q k` of size at most `k` and any
request traces `reqs k`, the resulting cache occupancy is `O(k)`. -/
theorem lruCache_space_isBigO {α : Type} [DecidableEq α] (q : ℕ → List α)
    (hq : ∀ k, (q k).length ≤ k) (reqs : ℕ → List α) :
    (fun k : ℕ ↦ ((lruRun k (q k) (reqs k)).length : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.cast_le.mpr (lruRun_length_le k (hq k) (reqs k))

/-- **LRU `k`-competitiveness from a common initial cache**, directly instantiating
`Cslib.DataStructure.Paging.lruStrategy_isCompetitive`. -/
theorem lruCache_isCompetitive {α : Type} [DecidableEq α] (k : ℕ) (hk : 0 < k) :
    (lruStrategy (α := α) k hk).IsCompetitive k 0 :=
  lruStrategy_isCompetitive k hk

/-- **LRU `k`-competitiveness across arbitrary initial caches**, directly instantiating
`Cslib.DataStructure.Paging.lruStrategy_isCompetitiveAnyInit`. -/
theorem lruCache_isCompetitiveAnyInit {α : Type} [DecidableEq α] (k : ℕ) (hk : 0 < k) :
    (lruStrategy (α := α) k hk).IsCompetitiveAnyInit k k :=
  lruStrategy_isCompetitiveAnyInit k hk

/-- Computable-list LRU fault bound against any valid offline schedule, directly instantiating
`Cslib.DataStructure.Paging.lruFaults_amortized_bound`. -/
theorem lruCache_faults_amortized_bound {α : Type} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    {s_off : Finset α} {q : List α} {reqs : List α} {offStates : List (Finset α)}
    (hq : q.Nodup ∧ q.length ≤ k) (hv : (problem α k).ValidSchedule s_off reqs offStates) :
    lruFaults k q reqs +
        lruPotential k ((problem α k).finalState s_off offStates) (lruRun k q reqs) ≤
      k * (problem α k).scheduleCost s_off reqs offStates + lruPotential k s_off q :=
  lruFaults_amortized_bound hk hq hv

/-! ### Key-Value LRU `SearchCache` -/

/-- Capacity-bounded key-value LRU cache (`paper.md:243-271`) storing `(key, value)` pairs ordered
from most recently used (`head`) to least recently used (`last`), with unique keys and at most
`cap` entries. -/
@[ext]
structure SearchCache (K V : Type) (cap : ℕ) where
  /-- Recency-ordered association list (MRU first, LRU last). -/
  entries : List (K × V)
  /-- Cached keys are pairwise distinct. -/
  nodupKeys : (entries.map Prod.fst).Nodup
  /-- Number of cached entries does not exceed capacity `cap`. -/
  size_le : entries.length ≤ cap

namespace SearchCache

section Basic

variable {K V : Type} {cap : ℕ}

/-- Empty LRU cache of capacity `cap`. -/
@[expose] def empty (cap : ℕ) : SearchCache K V cap where
  entries := []
  nodupKeys := List.nodup_nil
  size_le := Nat.zero_le cap

/-- Recency-ordered list of cached keys (MRU first). -/
@[expose] def keys (c : SearchCache K V cap) : List K :=
  c.entries.map Prod.fst

/-- Current number of cached query-result pairs. -/
@[expose] def size (c : SearchCache K V cap) : ℕ :=
  c.entries.length

@[simp]
theorem keys_empty (cap : ℕ) : (empty (K := K) (V := V) cap).keys = [] := rfl

@[simp]
theorem size_empty (cap : ℕ) : (empty (K := K) (V := V) cap).size = 0 := rfl

theorem size_le_cap (c : SearchCache K V cap) : c.size ≤ cap := c.size_le

theorem keys_length (c : SearchCache K V cap) : c.keys.length = c.size :=
  List.length_map _

/-- Evict the least recently used entry (tail of `entries`), matching `Cache.evictLRU`
(`paper.md:267-270`). -/
@[expose] def evictLRU (c : SearchCache K V cap) : SearchCache K V cap where
  entries := c.entries.dropLast
  nodupKeys := by
    rw [List.map_dropLast]
    exact c.nodupKeys.sublist (List.dropLast_sublist _)
  size_le := le_trans (by simp) c.size_le

/-- A `SearchCache` is coherent with `f : K → V` if every cached pair `(q, v)` satisfies
`v = f q`. -/
@[expose] def IsCoherent (f : K → V) (c : SearchCache K V cap) : Prop :=
  ∀ q v, (q, v) ∈ c.entries → v = f q

theorem isCoherent_empty (f : K → V) (cap : ℕ) : (empty cap).IsCoherent f := by
  intro _ _ h; cases h

theorem isCoherent_evictLRU {f : K → V} {c : SearchCache K V cap} (hc : c.IsCoherent f) :
    c.evictLRU.IsCoherent f := by
  intro q v hmem
  exact hc q v ((List.dropLast_sublist c.entries).subset hmem)

/-- **Key-value cache space complexity `S(k) = O(k)`** (Section 4, `paper.md:291-297`): for any
family of `SearchCache` states of capacity `k`, the stored entry count is `O(k)`. -/
theorem size_isBigO (caches : ∀ k : ℕ, SearchCache K V k) :
    (fun k : ℕ ↦ ((caches k).size : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.cast_le.mpr (caches k).size_le_cap

end Basic

section Decidable

variable {K V : Type} [DecidableEq K] {cap : ℕ}

/-- Read-only lookup of key `q` in the cache. -/
@[expose] def lookup (c : SearchCache K V cap) (q : K) : Option V :=
  c.entries.lookup q

@[simp]
theorem lookup_empty (cap : ℕ) (q : K) : (empty (K := K) (V := V) cap).lookup q = none := rfl

/-- If `l.lookup q = some v`, then `(q, v) ∈ l`. -/
private theorem list_mem_of_lookup_eq_some {l : List (K × V)} {q : K} {v : V}
    (h : l.lookup q = some v) : (q, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
    simp only [List.lookup] at h
    by_cases hq : (q == p.1) = true
    · simp only [hq, Option.some.injEq] at h
      have hqp : p.1 = q := (beq_iff_eq.mp hq).symm
      rcases p with ⟨k, val⟩
      dsimp only at hqp h
      subst hqp; subst h
      exact List.mem_cons_self
    · have hqf : (q == p.1) = false := Bool.eq_false_iff.mpr hq
      simp only [hqf] at h
      exact List.mem_cons_of_mem p (ih h)

/-- Removing key `q` from a duplicate-free association list agrees with `List.erase` on keys. -/
private theorem map_fst_filter_ne_eq_erase {l : List (K × V)} (hnodup : (l.map Prod.fst).Nodup)
    (q : K) :
    (l.filter (fun p ↦ decide (p.1 ≠ q))).map Prod.fst = (l.map Prod.fst).erase q := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_notMem, hps_nodup⟩
    by_cases h : p.1 = q
    · subst h
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.erase_cons_head]
      have hfilt : ps.filter (fun x ↦ decide (x.1 ≠ p.1)) = ps := by
        refine List.filter_eq_self.mpr fun x hx ↦ ?_
        have hne : x.1 ≠ p.1 := fun heq ↦ hp_notMem (heq ▸ List.mem_map_of_mem hx)
        simp [hne]
      rw [hfilt]
    · have her : (p.1 :: ps.map Prod.fst).erase q = p.1 :: (ps.map Prod.fst).erase q :=
        List.erase_cons_tail (by simp [h])
      simp only [List.filter_cons, ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, her, ih hps_nodup]

/-- Filtering by `p.1 ≠ q` leaves an association list unchanged when `q` is not in its keys. -/
private theorem filter_ne_eq_self_of_notMem {l : List (K × V)} {q : K}
    (hq : q ∉ l.map Prod.fst) :
    l.filter (fun p ↦ decide (p.1 ≠ q)) = l := by
  refine List.filter_eq_self.mpr fun x hx ↦ ?_
  have hne : x.1 ≠ q := fun heq ↦ hq (heq ▸ List.mem_map_of_mem hx)
  simp [hne]

/-- `List.lookup` succeeds iff the key appears in `entries.map Prod.fst`. -/
theorem lookup_isSome_iff_mem_keys (c : SearchCache K V cap) (q : K) :
    (c.lookup q).isSome ↔ q ∈ c.keys := by
  rcases c with ⟨l, _, _⟩
  unfold lookup keys
  induction l with
  | nil => simp
  | cons p ps ih =>
    by_cases h : p.1 = q
    · subst h; simp
    · simp [List.lookup, beq_false_of_ne (Ne.symm h), Ne.symm h]

/-- If `c.lookup q = some v`, then `(q, v) ∈ c.entries`. -/
theorem mem_entries_of_lookup_eq_some {c : SearchCache K V cap} {q : K} {v : V}
    (h : c.lookup q = some v) : (q, v) ∈ c.entries :=
  list_mem_of_lookup_eq_some h

/-- If `(q, v) ∈ c.entries`, then `c.lookup q = some v` (by unique keys). -/
theorem lookup_eq_some_of_mem_entries {c : SearchCache K V cap} {q : K} {v : V}
    (h : (q, v) ∈ c.entries) : c.lookup q = some v := by
  rcases c with ⟨l, hnodup, hsize⟩
  unfold lookup
  dsimp only at h hnodup ⊢
  clear hsize
  induction l with
  | nil => cases h
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h with rfl | hmem
    · simp
    · have hne : q ≠ p.1 := fun heq ↦ hnodup.1 (heq ▸ List.mem_map_of_mem hmem)
      simp [List.lookup, beq_false_of_ne hne, ih hnodup.2 hmem]

/-- Retrieve cached result for `q` and promote `q` to the most recently used position on a hit,
matching `Cache.getCachedResult` (`paper.md:251-259`). -/
def getCachedResult (c : SearchCache K V cap) (q : K) :
    Option V × SearchCache K V cap :=
  match h : c.entries.lookup q with
  | none => (none, c)
  | some v =>
    let rest := c.entries.filter (fun p ↦ decide (p.1 ≠ q))
    (some v, {
      entries := (q, v) :: rest
      nodupKeys := by
        have hkeys : ((q, v) :: rest).map Prod.fst = q :: (c.entries.map Prod.fst).erase q := by
          simp only [List.map_cons, rest, map_fst_filter_ne_eq_erase c.nodupKeys q]
        rw [hkeys]
        exact List.nodup_cons.mpr ⟨c.nodupKeys.not_mem_erase, c.nodupKeys.erase q⟩
      size_le := by
        have hmem : q ∈ c.entries.map Prod.fst :=
          List.mem_map_of_mem (f := Prod.fst) (list_mem_of_lookup_eq_some h)
        have hkeys : ((q, v) :: rest).map Prod.fst = q :: (c.entries.map Prod.fst).erase q := by
          simp only [List.map_cons, rest, map_fst_filter_ne_eq_erase c.nodupKeys q]
        have hlen : ((q, v) :: rest).length = c.entries.length := by
          calc
            ((q, v) :: rest).length = (((q, v) :: rest).map Prod.fst).length :=
              (List.length_map _).symm
            _ = (q :: (c.entries.map Prod.fst).erase q).length := by rw [hkeys]
            _ = (c.entries.map Prod.fst).length := by
                  rw [List.length_cons, List.length_erase_of_mem hmem,
                    Nat.sub_add_cancel (List.length_pos_of_mem hmem)]
            _ = c.entries.length := List.length_map _
        rw [hlen]
        exact c.size_le
    })

/-- Insert or update `(q, v)` at the most recently used position, removing any prior entry for `q`
and evicting the least recently used entry if capacity `cap` would be exceeded. -/
def cacheResult (c : SearchCache K V cap) (q : K) (v : V) : SearchCache K V cap :=
  let rest := c.entries.filter (fun p ↦ decide (p.1 ≠ q))
  {
    entries := ((q, v) :: rest).take cap
    nodupKeys := by
      rw [List.map_take]
      have hkeys : ((q, v) :: rest).map Prod.fst = q :: (c.entries.map Prod.fst).erase q := by
        simp only [List.map_cons, rest, map_fst_filter_ne_eq_erase c.nodupKeys q]
      rw [hkeys]
      exact (List.nodup_cons.mpr ⟨c.nodupKeys.not_mem_erase, c.nodupKeys.erase q⟩).take
    size_le := List.length_take_le cap _
  }

/-- Execute a cached lookup of query `q` backed by computation `f : K → V`, returning
`(value, updatedCache, isHit)`. -/
def access (c : SearchCache K V cap) (f : K → V) (q : K) :
    V × SearchCache K V cap × Bool :=
  match c.getCachedResult q with
  | (some v, c') => (v, c', true)
  | (none, _) => (f q, c.cacheResult q (f q), false)

/-- `getCachedResult` on a cache miss returns `(none, c)`. -/
theorem getCachedResult_of_none {c : SearchCache K V cap} {q : K} (h : c.lookup q = none) :
    c.getCachedResult q = (none, c) := by
  unfold getCachedResult
  split <;> simp_all [lookup]

/-- `getCachedResult` on a cache hit returns `some v` and promotes `(q, v)` to the head. -/
theorem getCachedResult_of_some {c : SearchCache K V cap} {q : K} {v : V}
    (h : c.lookup q = some v) :
    (c.getCachedResult q).1 = some v ∧
      (c.getCachedResult q).2.entries = (q, v) :: c.entries.filter (fun p ↦ decide (p.1 ≠ q)) := by
  unfold getCachedResult
  split <;> simp_all [lookup]

/-- **Exact correspondence with upstream `CslibFrontier` LRU paging**: the recency-ordered key list
after `c.access f q` equals `Cslib.DataStructure.Paging.lruNext cap c.keys q`. -/
theorem access_keys_eq_lruNext (c : SearchCache K V cap) (f : K → V) (q : K) :
    (c.access f q).2.1.keys = lruNext cap c.keys q := by
  unfold access
  cases h : c.lookup q with
  | none =>
    have hnot : q ∉ c.entries.map Prod.fst := by
      intro hmem
      have hsome := (c.lookup_isSome_iff_mem_keys q).mpr hmem
      simp [h] at hsome
    rw [getCachedResult_of_none h]
    simp only [cacheResult, keys, lruNext, hnot, ↓reduceIte, List.map_take,
      filter_ne_eq_self_of_notMem hnot, List.map_cons]
  | some v =>
    have hmem : q ∈ c.entries.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) (list_mem_of_lookup_eq_some h)
    have hget := getCachedResult_of_some h
    cases hg : c.getCachedResult q with
    | mk res c' =>
      rw [hg] at hget
      dsimp only at hget
      rcases hget with ⟨rfl, hent⟩
      simp only [keys, hent, lruNext, hmem, ↓reduceIte, List.map_cons,
        map_fst_filter_ne_eq_erase c.nodupKeys q]

/-- `c.access f q` reports a cache hit iff `q ∈ c.keys`. -/
theorem access_hit_iff (c : SearchCache K V cap) (f : K → V) (q : K) :
    (c.access f q).2.2 = true ↔ q ∈ c.keys := by
  unfold access
  cases h : c.lookup q with
  | none =>
    rw [getCachedResult_of_none h]
    simp only [Bool.false_eq_true, false_iff]
    intro hmem
    have hsome := (c.lookup_isSome_iff_mem_keys q).mpr hmem
    simp [h] at hsome
  | some v =>
    have hget := (getCachedResult_of_some h).1
    cases hg : c.getCachedResult q with
    | mk res c' =>
      rw [hg] at hget
      dsimp only at hget
      subst hget
      simp only [true_iff]
      exact List.mem_map_of_mem (f := Prod.fst) (list_mem_of_lookup_eq_some h)

theorem isCoherent_getCachedResult {f : K → V} {c : SearchCache K V cap} (hc : c.IsCoherent f)
    (q : K) :
    (c.getCachedResult q).2.IsCoherent f ∧
      ∀ v, (c.getCachedResult q).1 = some v → v = f q := by
  cases h : c.lookup q with
  | none =>
    rw [getCachedResult_of_none h]
    exact ⟨hc, fun _ hv ↦ by cases hv⟩
  | some v =>
    have hv_eq : v = f q := hc q v (list_mem_of_lookup_eq_some h)
    have hget := getCachedResult_of_some h
    refine ⟨fun q' v' hmem ↦ ?_, fun v' hv' ↦ ?_⟩
    · rw [hget.2] at hmem
      rcases List.mem_cons.mp hmem with heq | hfilt
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hv_eq
      · exact hc q' v' (List.mem_of_mem_filter hfilt)
    · rw [hget.1] at hv'
      cases hv'
      exact hv_eq

theorem isCoherent_cacheResult {f : K → V} {c : SearchCache K V cap} (hc : c.IsCoherent f)
    (q : K) : (c.cacheResult q (f q)).IsCoherent f := by
  intro q' v' hmem
  have hmem' := List.mem_of_mem_take hmem
  rcases List.mem_cons.mp hmem' with heq | hfilt
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rfl
  · exact hc q' v' (List.mem_of_mem_filter hfilt)

/-- On any coherent cache, `c.access f q` returns the exact value `f q` and preserves coherence. -/
theorem access_coherent {f : K → V} {c : SearchCache K V cap} (hc : c.IsCoherent f) (q : K) :
    (c.access f q).1 = f q ∧ (c.access f q).2.1.IsCoherent f := by
  have hget := isCoherent_getCachedResult hc q
  unfold access
  cases h : c.getCachedResult q with
  | mk res c' =>
    cases res with
    | none => exact ⟨rfl, isCoherent_cacheResult hc q⟩
    | some v =>
      rw [h] at hget
      exact ⟨hget.2 v rfl, hget.1⟩

/-- **Temporal locality** (`paper.md:240`): with capacity `cap > 0`, immediately repeating a query
`q` after `c.access f q` is guaranteed to hit the cache. -/
theorem access_repeat_hit {cap : ℕ} (hcap : 0 < cap) (c : SearchCache K V cap) (f : K → V)
    (q : K) : ((c.access f q).2.1.access f q).2.2 = true := by
  rw [access_hit_iff, access_keys_eq_lruNext]
  exact mem_lruNext hcap c.keys q

/-- Run a sequence of queries through a `SearchCache`, returning the final cache and total cache
misses. -/
@[expose] def runQueries (c : SearchCache K V cap) (f : K → V) :
    List K → SearchCache K V cap × ℕ
  | [] => (c, 0)
  | q :: qs =>
    let (_, c', hit) := c.access f q
    let (c'', misses) := c'.runQueries f qs
    (c'', (if hit then 0 else 1) + misses)

/-- Running `runQueries` tracks `Cslib.DataStructure.Paging.lruRun` on keys and `lruFaults` on
cache misses exactly. -/
theorem runQueries_eq_lru (c : SearchCache K V cap) (f : K → V) (qs : List K) :
    (c.runQueries f qs).1.keys = lruRun cap c.keys qs ∧
      (c.runQueries f qs).2 = lruFaults cap c.keys qs := by
  induction qs generalizing c with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    unfold runQueries
    have hkeys := c.access_keys_eq_lruNext f q
    have hhit := c.access_hit_iff f q
    have hih := ih (c.access f q).2.1
    rw [hkeys] at hih
    refine ⟨hih.1, ?_⟩
    simp only [lruFaults_cons, hih.2]
    congr 1
    by_cases hmem : q ∈ c.keys
    · have ht : (c.access f q).2.2 = true := hhit.mpr hmem
      simp [hmem, ht]
    · have hf : (c.access f q).2.2 = false := by
        cases hb : (c.access f q).2.2
        · rfl
        · exact False.elim (hmem (hhit.mp hb))
      simp [hmem, hf]

end Decidable

end SearchCache

/-! ### Dynamic Search Algorithm (`paper.md:140-237, 275-298`) -/

/-- Section 3 example algorithm-selection predicate (`paper.md:152-158`): selects interpolation
search when `arr.size > 10` and binary search otherwise. -/
@[expose] def shouldUseInterpolationDefault (arr : Array ℤ) (_target : ℤ) : Bool :=
  decide (10 < arr.size)

/-- Step-instrumented dynamic search (`paper.md:210-218`) parameterized by an arbitrary selection
predicate `useInterp : Array ℤ → ℤ → Bool`. -/
@[expose] def dynamicSearchWithSteps (useInterp : Array ℤ → ℤ → Bool) (arr : Array ℤ)
    (target : ℤ) : Option ℕ × ℕ :=
  if useInterp arr target then interpolationSearchWithSteps arr target
  else binarySearchWithSteps arr target

/-- Result index returned by dynamic search (`none` encodes Java `-1`). -/
@[expose] def dynamicSearch (useInterp : Array ℤ → ℤ → Bool) (arr : Array ℤ) (target : ℤ) :
    Option ℕ :=
  (dynamicSearchWithSteps useInterp arr target).1

/-- Number of array probes performed by dynamic search. -/
@[expose] def dynamicSearchSteps (useInterp : Array ℤ → ℤ → Bool) (arr : Array ℤ) (target : ℤ) :
    ℕ :=
  (dynamicSearchWithSteps useInterp arr target).2

/-- Total correctness (positive): whenever `dynamicSearch` returns `some idx`, `idx` is in bounds
and `arr[idx] = target`. -/
theorem dynamicSearch_some_spec (useInterp : Array ℤ → ℤ → Bool) {arr : Array ℤ} {target : ℤ}
    {idx : ℕ} (h : dynamicSearch useInterp arr target = some idx) :
    ∃ hlt : idx < arr.size, arr[idx]'hlt = target := by
  unfold dynamicSearch dynamicSearchWithSteps at h
  split_ifs at h
  · exact interpolationSearch_some_spec arr target h
  · exact binarySearch_some_spec arr target h

/-- Total correctness (negative): on any sorted array, `dynamicSearch` returns `none` iff `target`
is absent from `arr`. -/
theorem dynamicSearch_none_iff (useInterp : Array ℤ → ℤ → Bool) {arr : Array ℤ}
    (hsorted : IsSorted arr) (target : ℤ) :
    dynamicSearch useInterp arr target = none ↔
      ∀ (i : ℕ) (hi : i < arr.size), arr[i]'hi ≠ target := by
  unfold dynamicSearch dynamicSearchWithSteps
  split_ifs
  · exact interpolationSearch_none_iff arr hsorted target
  · exact binarySearch_none_iff arr hsorted target

/-- Total correctness (existence): on any sorted array, `dynamicSearch` succeeds iff `target`
occurs in `arr`. -/
theorem dynamicSearch_isSome_iff (useInterp : Array ℤ → ℤ → Bool) {arr : Array ℤ}
    (hsorted : IsSorted arr) (target : ℤ) :
    (dynamicSearch useInterp arr target).isSome ↔
      ∃ (i : ℕ) (hi : i < arr.size), arr[i]'hi = target := by
  unfold dynamicSearch dynamicSearchWithSteps
  split_ifs
  · exact interpolationSearch_isSome_iff arr hsorted target
  · exact binarySearch_isSome_iff arr hsorted target

/-- **Section 4, Item 2 (Non-uniform data branch)**: whenever `useInterp` routes a query to binary
search (`useInterp arr target = false`), dynamic search performs at most `Nat.log 2 arr.size + 1`
probes. -/
theorem dynamicSearchSteps_nonUniform_le {useInterp : Array ℤ → ℤ → Bool} {arr : Array ℤ}
    {target : ℤ} (h : useInterp arr target = false) :
    dynamicSearchSteps useInterp arr target ≤ Nat.log 2 arr.size + 1 := by
  unfold dynamicSearchSteps dynamicSearchWithSteps
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  exact binarySearchSteps_le arr target

/-- **Section 4, Item 2 (`T(n) = O(log n)` on non-uniform workloads)**: on any family of arrays and
targets routed to binary search, `dynamicSearchSteps` is `O(log n)`. -/
theorem dynamicSearchSteps_nonUniform_isBigO (useInterp : Array ℤ → ℤ → Bool)
    (arrs : ℕ → Array ℤ) (targets : ℕ → ℤ)
    (hsize : ∀ n, (arrs n).size = n)
    (hroute : ∀ n, useInterp (arrs n) (targets n) = false) :
    (fun n : ℕ ↦ (dynamicSearchSteps useInterp (arrs n) (targets n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have heq : (fun n : ℕ ↦ (dynamicSearchSteps useInterp (arrs n) (targets n) : ℝ)) =
      (fun n : ℕ ↦ (binarySearchSteps (arrs n) (targets n) : ℝ)) := by
    funext n
    unfold dynamicSearchSteps dynamicSearchWithSteps
    rw [ite_eq_right (by simp [hroute n])]
    rfl
  rw [heq]
  exact binarySearchSteps_isBigO arrs hsize targets

/-- **Section 4, Item 1 (Uniform data branch)**: whenever `useInterp` selects interpolation search
on all `n`-element uniform subsets of `{1, ..., M}`, the expected probe count of `dynamicSearch`
satisfies `≤ 4 * Real.log (Real.log (n + 8)) + 501`. -/
theorem dynamicSearchSteps_uniform_expected_le {useInterp : Array ℤ → ℤ → Bool} {n M x : ℕ}
    (hnM : n ≤ M)
    (hroute : ∀ S ∈ uniformSubsets n M, useInterp (toSortedArray S) (x : ℤ) = true) :
    (∑ S ∈ uniformSubsets n M,
      (dynamicSearchSteps useInterp (toSortedArray S) (x : ℤ) : ℝ)) / (M.choose n : ℝ) ≤
      4 * Real.log (Real.log ((n : ℝ) + 8)) + 501 := by
  rw [expectedUniformSteps_eq_of_eq fun S hS ↦ by
    unfold dynamicSearchSteps dynamicSearchWithSteps
    rw [ite_eq_left (hroute S hS)]
    rfl]
  exact expectedUniformSteps_le hnM

/-- **Section 4, Item 1 (`T(n) = O(log log n)` on uniform workloads)**: for any universe-size
schedule `M n ≥ n` and target schedule `x n` on which `useInterp` selects interpolation search, the
expected probe count of `dynamicSearch` is `O(log log n)`. -/
theorem dynamicSearchSteps_uniform_expected_isBigO (useInterp : Array ℤ → ℤ → Bool)
    (M x : ℕ → ℕ) (hM : ∀ n, n ≤ M n)
    (hroute : ∀ n, ∀ S ∈ uniformSubsets n (M n), useInterp (toSortedArray S) (x n : ℤ) = true) :
    (fun n : ℕ ↦ (∑ S ∈ uniformSubsets n (M n),
        (dynamicSearchSteps useInterp (toSortedArray S) (x n : ℤ) : ℝ)) /
        ((M n).choose n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
  have heq : (fun n : ℕ ↦ (∑ S ∈ uniformSubsets n (M n),
        (dynamicSearchSteps useInterp (toSortedArray S) (x n : ℤ) : ℝ)) /
        ((M n).choose n : ℝ)) =
      (fun n : ℕ ↦ expectedUniformSteps n (M n) (x n)) := by
    funext n
    exact expectedUniformSteps_eq_of_eq fun S hS ↦ by
      unfold dynamicSearchSteps dynamicSearchWithSteps
      rw [ite_eq_left (hroute n S hS)]
      rfl
  rw [heq]
  exact expectedUniformSteps_isBigO M x hM

/-- Arithmetic progression optimality for dynamic search when routed to interpolation search. -/
theorem dynamicSearchSteps_arithmetic_le_one {useInterp : Array ℤ → ℤ → Bool} {arr : Array ℤ}
    {a d : ℤ} (hd : 0 < d) (harith : ∀ (i : ℕ) (hi : i < arr.size), arr[i]'hi = a + d * (i : ℤ))
    {target : ℤ} (hroute : useInterp arr target = true) :
    dynamicSearchSteps useInterp arr target ≤ 1 := by
  unfold dynamicSearchSteps dynamicSearchWithSteps
  simp only [hroute, ↓reduceIte]
  exact interpolationSearchSteps_arithmetic_le_one arr hd harith target

/-! ### Cached Dynamic Search (`DynamicSearchWithCache`, `paper.md:148-272`) -/

/-- Dynamic search integrated with an LRU `SearchCache` of capacity `cap`, returning
`(result, updatedCache, searchProbes)` where a cache hit performs `0` search probes. -/
@[expose] def cachedDynamicSearch {cap : ℕ} (useInterp : Array ℤ → ℤ → Bool)
    (c : SearchCache (Array ℤ × ℤ) (Option ℕ) cap) (arr : Array ℤ) (target : ℤ) :
    Option ℕ × SearchCache (Array ℤ × ℤ) (Option ℕ) cap × ℕ :=
  match c.getCachedResult (arr, target) with
  | (some res, c') => (res, c', 0)
  | (none, _) =>
    let (res, steps) := dynamicSearchWithSteps useInterp arr target
    (res, c.cacheResult (arr, target) res, steps)

/-- Cached dynamic search agrees with `SearchCache.access` on result and updated cache. -/
theorem cachedDynamicSearch_eq_access {cap : ℕ} (useInterp : Array ℤ → ℤ → Bool)
    (c : SearchCache (Array ℤ × ℤ) (Option ℕ) cap) (arr : Array ℤ) (target : ℤ) :
    (cachedDynamicSearch useInterp c arr target).1 =
        (c.access (fun p ↦ dynamicSearch useInterp p.1 p.2) (arr, target)).1 ∧
      (cachedDynamicSearch useInterp c arr target).2.1 =
        (c.access (fun p ↦ dynamicSearch useInterp p.1 p.2) (arr, target)).2.1 := by
  unfold cachedDynamicSearch SearchCache.access dynamicSearch
  cases c.getCachedResult (arr, target) with
  | mk res c' =>
    cases res with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact ⟨rfl, rfl⟩

/-- Cached dynamic search returns the exact `dynamicSearch` result and preserves cache coherence. -/
theorem cachedDynamicSearch_coherent {cap : ℕ} (useInterp : Array ℤ → ℤ → Bool)
    {c : SearchCache (Array ℤ × ℤ) (Option ℕ) cap}
    (hc : c.IsCoherent (fun p ↦ dynamicSearch useInterp p.1 p.2))
    (arr : Array ℤ) (target : ℤ) :
    (cachedDynamicSearch useInterp c arr target).1 = dynamicSearch useInterp arr target ∧
      (cachedDynamicSearch useInterp c arr target).2.1.IsCoherent
        (fun p ↦ dynamicSearch useInterp p.1 p.2) := by
  have heq := cachedDynamicSearch_eq_access useInterp c arr target
  rw [heq.1, heq.2]
  exact c.access_coherent hc (arr, target)

/-- On a cache hit, `cachedDynamicSearch` performs `0` search probes. -/
theorem cachedDynamicSearch_hit_zero_probes {cap : ℕ} (useInterp : Array ℤ → ℤ → Bool)
    {c : SearchCache (Array ℤ × ℤ) (Option ℕ) cap} {arr : Array ℤ} {target : ℤ}
    (hmem : (arr, target) ∈ c.keys) :
    (cachedDynamicSearch useInterp c arr target).2.2 = 0 := by
  have hsome := (c.lookup_isSome_iff_mem_keys (arr, target)).mpr hmem
  rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
  have hget := (SearchCache.getCachedResult_of_some hv).1
  unfold cachedDynamicSearch
  cases hg : c.getCachedResult (arr, target) with
  | mk res c' =>
    rw [hg] at hget
    dsimp only at hget
    subst hget
    rfl

/-- **Temporal locality for cached dynamic search** (`paper.md:240`): with `cap > 0`, querying
`(arr, target)` immediately after an earlier call to `cachedDynamicSearch` returns the exact result
with `0` underlying search probes. -/
theorem cachedDynamicSearch_repeat_zero_probes {cap : ℕ} (hcap : 0 < cap)
    (useInterp : Array ℤ → ℤ → Bool) {c : SearchCache (Array ℤ × ℤ) (Option ℕ) cap}
    (hc : c.IsCoherent (fun p ↦ dynamicSearch useInterp p.1 p.2))
    (arr : Array ℤ) (target : ℤ) :
    let c₁ := (cachedDynamicSearch useInterp c arr target).2.1
    (cachedDynamicSearch useInterp c₁ arr target).1 = dynamicSearch useInterp arr target ∧
      (cachedDynamicSearch useInterp c₁ arr target).2.2 = 0 := by
  intro c₁
  have hc₁ := (cachedDynamicSearch_coherent useInterp hc arr target).2
  have hmem : (arr, target) ∈ c₁.keys := by
    have heq := (cachedDynamicSearch_eq_access useInterp c arr target).2
    change (arr, target) ∈ (cachedDynamicSearch useInterp c arr target).2.1.keys
    rw [heq, SearchCache.access_keys_eq_lruNext]
    exact mem_lruNext hcap c.keys (arr, target)
  exact ⟨(cachedDynamicSearch_coherent useInterp hc₁ arr target).1,
    cachedDynamicSearch_hit_zero_probes useInterp hmem⟩

/-- On a cache miss in the non-uniform branch (`useInterp arr target = false`),
`cachedDynamicSearch` performs at most `Nat.log 2 arr.size + 1` probes. -/
theorem cachedDynamicSearch_probes_le_nonUniform {cap : ℕ} {useInterp : Array ℤ → ℤ → Bool}
    (c : SearchCache (Array ℤ × ℤ) (Option ℕ) cap) {arr : Array ℤ} {target : ℤ}
    (hroute : useInterp arr target = false) :
    (cachedDynamicSearch useInterp c arr target).2.2 ≤ Nat.log 2 arr.size + 1 := by
  unfold cachedDynamicSearch
  cases c.getCachedResult (arr, target) with
  | mk res c' =>
    cases res with
    | none => exact dynamicSearchSteps_nonUniform_le hroute
    | some _ => exact Nat.zero_le _

/-- Section 3 `main` worked example (`paper.md:219-229`): on
`#[1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]` with target `13`, `shouldUseInterpolationDefault`
returns `true` (`11 > 10`), dynamic search finds index `6` in `1` probe, and an immediate repeat
cached query finds index `6` in `0` probes. -/
theorem section3_dynamicSearch_example :
    let arr : Array ℤ := #[1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]
    shouldUseInterpolationDefault arr 13 = true ∧
      dynamicSearchWithSteps shouldUseInterpolationDefault arr 13 = (some 6, 1) ∧
      let c₀ := SearchCache.empty (K := Array ℤ × ℤ) (V := Option ℕ) 4
      let r₁ := cachedDynamicSearch shouldUseInterpolationDefault c₀ arr 13
      let r₂ := cachedDynamicSearch shouldUseInterpolationDefault r₁.2.1 arr 13
      r₁.1 = some 6 ∧ r₁.2.2 = 1 ∧ r₂.1 = some 6 ∧ r₂.2.2 = 0 := by
  intro arr
  have hsel : shouldUseInterpolationDefault arr 13 = true := by decide
  have hdyn : dynamicSearchWithSteps shouldUseInterpolationDefault arr 13 = (some 6, 1) := by
    unfold dynamicSearchWithSteps
    simp only [hsel, ↓reduceIte]
    exact section3_interpolationSearch_example.2
  refine ⟨hsel, hdyn, ?_⟩
  intro c₀ r₁ r₂
  have h1 : r₁ = (some 6, c₀.cacheResult (arr, 13) (some 6), 1) := by
    change cachedDynamicSearch shouldUseInterpolationDefault c₀ arr 13 = _
    unfold cachedDynamicSearch SearchCache.getCachedResult
    simp [c₀, SearchCache.empty, hdyn]
  have h2 : r₂.1 = some 6 ∧ r₂.2.2 = 0 := by
    have hrep := cachedDynamicSearch_repeat_zero_probes (cap := 4) (by decide)
      shouldUseInterpolationDefault
      (SearchCache.isCoherent_empty _ 4) arr 13
    simpa [r₁, r₂, dynamicSearch, hdyn] using hrep
  exact ⟨by simp [h1], by simp [h1], h2.1, h2.2⟩

/-! ### Formalization Notes Witnesses (`paper.md:152-158, 260-266`) -/

/-- **Formalization Note 3 witness** (`paper.md:152-158`): Section 3's example Java condition
`shouldUseInterpolation(arr, target) := arr.length > 10` ignores data distribution; for every
`n > 10`, it routes the non-uniform sorted array `irregularArray n` to interpolation search,
incurring `n - 1` probes (`Ω(n)`) rather than `O(log n)` binary-search probes. -/
theorem shouldUseInterpolationDefault_irregular_linear {n : ℕ} (hn : 10 < n) :
    shouldUseInterpolationDefault (irregularArray n) ((n - 2 : ℕ) : ℤ) = true ∧
      dynamicSearchSteps shouldUseInterpolationDefault (irregularArray n) ((n - 2 : ℕ) : ℤ) =
        n - 1 := by
  have hsel : shouldUseInterpolationDefault (irregularArray n) ((n - 2 : ℕ) : ℤ) = true := by
    unfold shouldUseInterpolationDefault
    rw [irregularArray_size]
    exact decide_eq_true hn
  refine ⟨hsel, ?_⟩
  unfold dynamicSearchSteps dynamicSearchWithSteps
  simp only [hsel, ↓reduceIte]
  exact congrArg Prod.snd (interpolationSearchSteps_irregularArray (by omega))

/-- State of the literal Java `Cache` class (`paper.md:244-271`), holding a key-value map
(`entries` with distinct keys, modeling `HashMap<Integer, Integer>`) and a separate FIFO/recency
queue (`queryHistory`, modeling `LinkedList<Integer>`). -/
@[ext]
structure JavaCacheState where
  /-- Key-value pairs in the `HashMap`. -/
  entries : List (ℤ × ℤ)
  /-- Query history in the `LinkedList` (oldest at head, newest at tail). -/
  queryHistory : List ℤ

/-- Literal translation of Java `Cache.cacheResult` (`paper.md:260-266`): if
`entries.length ≥ cap`, evicts the head of `queryHistory` from both `queryHistory` and `entries`;
then puts `(q, v)` into `entries` (replacing any prior value for `q`) and appends `q` to the tail
of `queryHistory` without removing an existing occurrence of `q`. -/
@[expose] def javaCacheResult (cap : ℕ) (st : JavaCacheState) (q v : ℤ) : JavaCacheState :=
  let (e₁, h₁) :=
    if cap ≤ st.entries.length then
      match st.queryHistory with
      | [] => (st.entries, [])
      | lru :: rest => (st.entries.filter (fun p ↦ decide (p.1 ≠ lru)), rest)
    else
      (st.entries, st.queryHistory)
  {
    entries := (q, v) :: e₁.filter (fun p ↦ decide (p.1 ≠ q))
    queryHistory := h₁ ++ [q]
  }

/-- **Formalization Note 4 witness** (`paper.md:260-266`): with `CACHE_SIZE = 2`, inserting keys
`1` and `2`, updating the already-cached key `2`, and inserting key `3` causes the literal Java
`Cache.cacheResult` to (a) unnecessarily evict live key `1` during the in-place update of key `2`,
(b) create duplicate entries `[2, 2]` in `queryHistory`, and (c) let `queryHistory.length = 3`
exceed both `cache.size = 2` and `CACHE_SIZE = 2`. -/
theorem javaCacheResult_duplicate_bug_witness :
    let s₀ : JavaCacheState := ⟨[], []⟩
    let s₁ := javaCacheResult 2 s₀ 1 10
    let s₂ := javaCacheResult 2 s₁ 2 20
    let s₃ := javaCacheResult 2 s₂ 2 21
    let s₄ := javaCacheResult 2 s₃ 3 30
    s₃.entries = [(2, 21)] ∧
      s₃.queryHistory = [2, 2] ∧
      ¬ s₃.queryHistory.Nodup ∧
      s₄.entries.length = 2 ∧
      s₄.queryHistory.length = 3 := by
  decide

end Papers.arxiv_2311_07826
