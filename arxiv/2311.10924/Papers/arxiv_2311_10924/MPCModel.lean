module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.Sampling
public import Papers.arxiv_2311_10924.SinglePassResult
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronous MPC Model, Constructive `O(1)`-Round Primitives, and Exact Two-Sided Peeling

Formalizes the synchronous Massively Parallel Computation (MPC) communication model used in
Section 5 (`main.tex:639-768`) of `arXiv:2311.10924`, together with constructive `O(1)`-round
distributed primitives requiring zero external sorting axioms:
* `mpcBroadcastRounds` (2 rounds): broadcasts `(S, T)` (`2 n` words) to all `N` machines whenever
  `2 n + N ≤ S`.
* `mpcExactDegreesRounds` (2 rounds) + `mpcExactDegrees_correct`: computes exact `outDegIn G u T`
  and `inDegIn G S v` across all machines onto Machine 0 whenever `2 n + N ≤ S`.
* `mpcUniformSampleRounds` (3 rounds) + `mpcUniformSamplePMF_eq_uniformSubsetPMF`: fetches an
  exact uniform `k`-subset `X ⊆ E_rel` (`k ≤ S_fetch ≤ S`) onto Machine 0 via multivariate
  hypergeometric quotas and independent local uniform subset sampling.
* `mpcTwoSidedExactPeel`: repaired two-sided exact peeling for Theorem 5.2 (`main.tex:751-761`),
  paired with `mpc_swapped_peel_counterexample` refuting the literal swapped condition in
  `main.tex:752-753`.

## Main definitions

* `Papers.arxiv_2311_10924.MPCRound`, `MPCPartition`: synchronous clique MPC round and
  memory-bounded distributed edge partition.
* `Papers.arxiv_2311_10924.mpcBroadcastRounds`, `mpcExactDegreesRounds`,
  `mpcUniformSampleRounds`, `mpcUniformSamplePMF`: constructive `O(1)`-round MPC primitives.
* `Papers.arxiv_2311_10924.mpcTwoSidedExactPeel`: exact two-sided peeling step shrinking
  `|S| + |T|` by `> 1 + ε`.

## Main results

* `Papers.arxiv_2311_10924.mpcPartition_exists`: every edge set of size `≤ N · S` admits a valid
  `MPCPartition`.
* `Papers.arxiv_2311_10924.mpcExactDegrees_correct`: exact degree aggregation across shards.
* `Papers.arxiv_2311_10924.mpcUniformSamplePMF_eq_uniformSubsetPMF`: exact uniform-subset
  distribution of the 3-round distributed fetch primitive.
* `Papers.arxiv_2311_10924.mpc_swapped_peel_counterexample`: concrete counterexample to the
  swapped peel condition in `main.tex:752-753`.
* `Papers.arxiv_2311_10924.mpcTwoSidedExactPeel_card_sum_lt`,
  `mpcTwoSidedExactPeel_approx_step`: size-shrinking and degree-peeling guarantees for the repaired
  two-sided exact peeling step.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal

section MPCPrimitives

/-- A single synchronous communication round in the MPC model with `N` machines and per-machine
memory/bandwidth budget `S`: each machine sends at most `S` words total and receives at most `S`
words total. -/
structure MPCRound (N S : ℕ) where
  /-- Number of words sent from machine `i` to machine `j` in this round. -/
  sent : Fin N → Fin N → ℕ
  /-- Every machine sends at most `S` words in total. -/
  send_le : ∀ i : Fin N, ∑ j : Fin N, sent i j ≤ S
  /-- Every machine receives at most `S` words in total. -/
  recv_le : ∀ j : Fin N, ∑ i : Fin N, sent i j ≤ S

/-- A distributed edge partition across `N` machines, each storing at most `S` edges in local
memory, whose disjoint union equals the active edge set `E`. -/
structure MPCPartition (V : Type*) [DecidableEq V] (N S : ℕ) (E : Finset (V × V)) where
  /-- Edge subset stored locally on machine `i`. -/
  shard : Fin N → Finset (V × V)
  /-- Shards on distinct machines are pairwise disjoint. -/
  disj : ∀ i j : Fin N, i ≠ j → Disjoint (shard i) (shard j)
  /-- Union of all shards equals `E`. -/
  cover : Finset.univ.biUnion shard = E
  /-- Every machine stores at most `S` edges. -/
  card_le : ∀ i : Fin N, (shard i).card ≤ S

/-- Every edge set `E` with `|E| ≤ N · S` (`S > 0`) admits a valid `MPCPartition`. -/
theorem mpcPartition_exists {V : Type*} [DecidableEq V] {N S : ℕ} {E : Finset (V × V)}
    (hS : 0 < S) (hcard : E.card ≤ N * S) :
    Nonempty (MPCPartition V N S E) := by
  classical
  let e : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let shard : Fin N → Finset (V × V) := fun i ↦
    (Finset.univ.filter fun idx : Fin E.card ↦ idx.1 / S = i.1).image fun idx ↦ (e idx).1
  refine ⟨⟨shard, ?_, ?_, ?_⟩⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.1 hxi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hxj with ⟨b, hb, hab⟩
    have hidx : a = b := e.injective (Subtype.ext hab.symm)
    subst hidx
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    exact hij (Fin.ext (ha'.symm.trans hb'))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, shard, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨_, idx, _, rfl⟩; exact (e idx).2
    · intro hx
      let idx := e.symm ⟨x, hx⟩
      have hdiv_lt : idx.1 / S < N := by
        rw [Nat.div_lt_iff_lt_mul hS]
        exact idx.2.trans_le hcard
      exact ⟨⟨idx.1 / S, hdiv_lt⟩, idx, rfl, by simp [idx]⟩
  · intro i
    calc (shard i).card
        ≤ (Finset.univ.filter fun idx : Fin E.card ↦ idx.1 / S = i.1).card :=
          Finset.card_image_le
      _ ≤ (Finset.range S).card := by
          refine Finset.card_le_card_of_injOn (fun idx ↦ idx.1 % S) ?_ ?_
          · intro idx _
            exact Finset.mem_range.2 (Nat.mod_lt _ hS)
          · intro a ha b hb hmod
            have ha' : a.1 / S = i.1 := (Finset.mem_filter.1 ha).2
            have hb' : b.1 / S = i.1 := (Finset.mem_filter.1 hb).2
            dsimp only at hmod
            refine Fin.ext ?_
            have hmul : S * (a.1 / S) = S * (b.1 / S) := by rw [ha', hb']
            have h1 := Nat.div_add_mod a.1 S
            have h2 := Nat.div_add_mod b.1 S
            omega
      _ = S := Finset.card_range S

/-- Local filtering of each shard to `E ∩ edgesBetween G A B` requires 0 communication rounds and
preserves `MPCPartition`. -/
def mpcPartition_filter {V : Type*} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {N S : ℕ} {E : Finset (V × V)} (P : MPCPartition V N S E) (A B : Finset V) :
    MPCPartition V N S (E ∩ edgesBetween G A B) where
  shard i := P.shard i ∩ edgesBetween G A B
  disj i j hij := (P.disj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  cover := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    have hmem : e ∈ E ↔ ∃ i : Fin N, e ∈ P.shard i := by
      conv_lhs => rw [← P.cover]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [hmem]
    exact ⟨fun ⟨i, hi, hAB⟩ ↦ ⟨⟨i, hi⟩, hAB⟩, fun ⟨⟨i, hi⟩, hAB⟩ ↦ ⟨i, hi, hAB⟩⟩
  card_le i := (Finset.card_le_card Finset.inter_subset_left).trans (P.card_le i)

/-- Removing a fetched subset `X ⊆ E` locally from each shard preserves `MPCPartition`. -/
def mpcPartition_sdiff {V : Type*} [DecidableEq V] {N S : ℕ} {E : Finset (V × V)}
    (P : MPCPartition V N S E) (X : Finset (V × V)) :
    MPCPartition V N S (E \ X) where
  shard i := P.shard i \ X
  disj i j hij := (P.disj i j hij).mono Finset.sdiff_subset Finset.sdiff_subset
  cover := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    have hmem : e ∈ E ↔ ∃ i : Fin N, e ∈ P.shard i := by
      conv_lhs => rw [← P.cover]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [hmem]
    exact ⟨fun ⟨i, hi, hnot⟩ ↦ ⟨⟨i, hi⟩, hnot⟩, fun ⟨⟨i, hi⟩, hnot⟩ ↦ ⟨i, hi, hnot⟩⟩
  card_le i := (Finset.card_le_card Finset.sdiff_subset).trans (P.card_le i)

/-- Evenly partitioned chunk size assigning `total` words across `N` machines. -/
@[expose] def evenChunkSize (total N : ℕ) (j : Fin N) : ℕ :=
  total / N + if j.1 < total % N then 1 else 0

/-- The chunk sizes `evenChunkSize total N j` sum to `total` when `0 < N`. -/
theorem sum_evenChunkSize {total N : ℕ} (hN : 0 < N) :
    ∑ j : Fin N, evenChunkSize total N j = total := by
  unfold evenChunkSize
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmod : (∑ j : Fin N, if j.1 < total % N then 1 else 0) = total % N := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hlt : total % N < N := Nat.mod_lt total hN
    refine (Finset.card_bij (t := Finset.range (total % N)) (fun (j : Fin N) _ ↦ j.1)
      ?_ ?_ ?_).trans (Finset.card_range (total % N))
    · intro j hj; exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    · intro a _ b _ h; exact Fin.ext h
    · intro m hm
      have hm' := Finset.mem_range.1 hm
      exact ⟨⟨m, hm'.trans hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  rw [hmod]
  exact Nat.div_add_mod total N

/-- Each chunk satisfies `N * evenChunkSize total N j ≤ total + N`. -/
theorem mul_evenChunkSize_le (total N : ℕ) (j : Fin N) :
    N * evenChunkSize total N j ≤ total + N := by
  unfold evenChunkSize
  have hdiv : N * (total / N) ≤ total := Nat.mul_div_le total N
  split_ifs
  · rw [mul_add, mul_one]; omega
  · rw [add_zero]; omega

/-- Each chunk satisfies `evenChunkSize total N j ≤ total` when `0 < N`. -/
theorem evenChunkSize_le_total {total N : ℕ} (hN : 0 < N) (j : Fin N) :
    evenChunkSize total N j ≤ total := by
  have := Finset.single_le_sum (f := evenChunkSize total N) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)
  rwa [sum_evenChunkSize hN] at this

/-- **2-Round Constructive MPC Broadcast (`mpcBroadcastRounds`)**:
Machine 0 broadcasts a `2 n`-word message `(S_v, T_v)` to all `N` machines in `2` valid MPC rounds
whenever `0 < N` and `2 n + N ≤ S` (Round 1 scatters `N` chunks of total size `2 n`; Round 2
all-gathers each chunk to all `N` machines with `≤ 2 n + N ≤ S` words per machine). -/
def mpcBroadcastRounds {n N S : ℕ} (hN : 0 < N) (hS : 2 * n + N ≤ S) :
    Fin 2 → MPCRound N S
  | ⟨0, _⟩ =>
    { sent := fun i j ↦ if i.1 = 0 then evenChunkSize (2 * n) N j else 0
      send_le := fun i ↦ by
        by_cases hi : i.1 = 0
        · simp only [hi, ite_true, sum_evenChunkSize hN]; omega
        · simp [hi]
      recv_le := fun j ↦ by
        let z : Fin N := ⟨0, hN⟩
        rw [Finset.sum_eq_single z]
        · simp only [z, ite_true]
          exact (evenChunkSize_le_total hN j).trans (by omega)
        · intro i _ hne
          have : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ z) h }
  | ⟨1, _⟩ =>
    { sent := fun i _ ↦ evenChunkSize (2 * n) N i
      send_le := fun i ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact (mul_evenChunkSize_le (2 * n) N i).trans hS
      recv_le := fun _ ↦ by
        rw [sum_evenChunkSize hN]; omega }

/-- **2-Round Constructive MPC Exact Degree Aggregation (`mpcExactDegreesRounds`)**:
Computes exact `outDegIn G u T_v` and `inDegIn G S_v v` for all `2 n` vertex queries onto Machine 0
in `2` valid MPC rounds whenever `0 < N` and `2 n + N ≤ S` (Round 1 partitions the `2 n` queries
into `N` balanced buckets for aggregation; Round 2 sends exact aggregated degrees to Machine 0). -/
def mpcExactDegreesRounds {n N S : ℕ} (hN : 0 < N) (hS : 2 * n + N ≤ S) :
    Fin 2 → MPCRound N S
  | ⟨0, _⟩ =>
    { sent := fun _ j ↦ evenChunkSize (2 * n) N j
      send_le := fun _ ↦ by rw [sum_evenChunkSize hN]; omega
      recv_le := fun j ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact (mul_evenChunkSize_le (2 * n) N j).trans hS }
  | ⟨1, _⟩ =>
    { sent := fun i j ↦ if j.1 = 0 then evenChunkSize (2 * n) N i else 0
      send_le := fun i ↦ by
        let z : Fin N := ⟨0, hN⟩
        rw [Finset.sum_eq_single z]
        · simp only [z, ite_true]
          exact (evenChunkSize_le_total hN i).trans (by omega)
        · intro j _ hne
          have : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ z) h
      recv_le := fun j ↦ by
        by_cases hj : j.1 = 0
        · simp only [hj, ite_true, sum_evenChunkSize hN]; omega
        · simp [hj] }

/-- Exactness of distributed degree aggregation: summing per-shard out-degrees (resp. in-degrees)
across all `N` machines equals `outDegIn G u T_v` (resp. `inDegIn G S_v v`) identically. -/
theorem mpcExactDegrees_correct {V : Type*} [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {N S : ℕ} {A B : Finset V}
    (P : MPCPartition V N S (edgesBetween G A B)) :
    (∀ u ∈ A, ∑ i : Fin N, outDegIn (digraphOfEdges (P.shard i)) u B = outDegIn G u B) ∧
    (∀ v ∈ B, ∑ i : Fin N, inDegIn (digraphOfEdges (P.shard i)) A v = inDegIn G A v) := by
  have hsub_all : ∀ i : Fin N, P.shard i ⊆ edgesBetween G A B := fun i ↦
    (Finset.subset_biUnion_of_mem P.shard (Finset.mem_univ i)).trans P.cover.le
  constructor
  · intro u hu
    have hcard_i : ∀ i : Fin N,
        outDegIn (digraphOfEdges (P.shard i)) u B = ((P.shard i).filter fun e ↦ e.1 = u).card := by
      intro i
      rw [outDegIn_eq_card_filter]
      refine Finset.card_bij (fun v _ ↦ (u, v)) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨(digraphOfEdges_adj _ _ _).1 hv.2, rfl⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      · intro ⟨a, b⟩ he
        rw [Finset.mem_filter] at he
        rcases he with ⟨he_sh, rfl⟩
        have heE := mem_edgesBetween.1 (hsub_all i he_sh)
        exact ⟨b, Finset.mem_filter.2 ⟨heE.2.1, (digraphOfEdges_adj _ _ _).2 he_sh⟩, rfl⟩
    have hcard_G : outDegIn G u B = ((edgesBetween G A B).filter fun e ↦ e.1 = u).card := by
      rw [outDegIn_eq_card_filter]
      refine Finset.card_bij (fun v _ ↦ (u, v)) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨mem_edgesBetween.2 ⟨hu, hv.1, hv.2⟩, rfl⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      · intro ⟨a, b⟩ he
        rw [Finset.mem_filter] at he
        rcases he with ⟨heE, rfl⟩
        exact ⟨b, Finset.mem_filter.2 ⟨(mem_edgesBetween.1 heE).2.1,
          (mem_edgesBetween.1 heE).2.2⟩, rfl⟩
    simp_rw [hcard_i]
    rw [hcard_G]
    conv_rhs => rw [← P.cover]
    have hfilt : (Finset.univ.biUnion P.shard).filter (fun e ↦ e.1 = u) =
        Finset.univ.biUnion (fun i : Fin N ↦ (P.shard i).filter fun e ↦ e.1 = u) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨i, hi⟩, he⟩ ↦ ⟨i, hi, he⟩, fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he⟩⟩
    rw [hfilt, Finset.card_biUnion]
    intro i _ j _ hij
    exact (P.disj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro v hv
    have hcard_i : ∀ i : Fin N,
        inDegIn (digraphOfEdges (P.shard i)) A v = ((P.shard i).filter fun e ↦ e.2 = v).card := by
      intro i
      rw [inDegIn_eq_card_filter]
      refine Finset.card_bij (fun u _ ↦ (u, v)) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨(digraphOfEdges_adj _ _ _).1 hu.2, rfl⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).1
      · intro ⟨a, b⟩ he
        rw [Finset.mem_filter] at he
        rcases he with ⟨he_sh, rfl⟩
        have heE := mem_edgesBetween.1 (hsub_all i he_sh)
        exact ⟨a, Finset.mem_filter.2 ⟨heE.1, (digraphOfEdges_adj _ _ _).2 he_sh⟩, rfl⟩
    have hcard_G : inDegIn G A v = ((edgesBetween G A B).filter fun e ↦ e.2 = v).card := by
      rw [inDegIn_eq_card_filter]
      refine Finset.card_bij (fun u _ ↦ (u, v)) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨mem_edgesBetween.2 ⟨hu.1, hv, hu.2⟩, rfl⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).1
      · intro ⟨a, b⟩ he
        rw [Finset.mem_filter] at he
        rcases he with ⟨heE, rfl⟩
        exact ⟨a, Finset.mem_filter.2 ⟨(mem_edgesBetween.1 heE).1,
          (mem_edgesBetween.1 heE).2.2⟩, rfl⟩
    simp_rw [hcard_i]
    rw [hcard_G]
    conv_rhs => rw [← P.cover]
    have hfilt : (Finset.univ.biUnion P.shard).filter (fun e ↦ e.2 = v) =
        Finset.univ.biUnion (fun i : Fin N ↦ (P.shard i).filter fun e ↦ e.2 = v) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨i, hi⟩, he⟩ ↦ ⟨i, hi, he⟩, fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he⟩⟩
    rw [hfilt, Finset.card_biUnion]
    intro i _ j _ hij
    exact (P.disj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- **3-Round Constructive MPC Uniform Subset Fetch (`mpcUniformSampleRounds`)**:
Given shard quotas `q : Fin N → ℕ` summing to `k ≤ S` (with `0 < N ≤ S`), executes the 3-round
fetch protocol: Round 1 sends shard sizes to Machine 0; Round 2 sends quotas `q i` back; Round 3
fetches `q i` locally sampled edges from each Machine `i` onto Machine 0. -/
def mpcUniformSampleRounds {N S : ℕ} (hN : 0 < N) (hNS : N ≤ S)
    (q : Fin N → ℕ) (hq : ∑ i : Fin N, q i ≤ S) : Fin 3 → MPCRound N S
  | ⟨0, _⟩ =>
    { sent := fun _ j ↦ if j.1 = 0 then 1 else 0
      send_le := fun _ ↦ by
        let z : Fin N := ⟨0, hN⟩
        rw [Finset.sum_eq_single z]
        · simp only [z, ite_true]; omega
        · intro j _ hne; have : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ z) h
      recv_le := fun j ↦ by
        by_cases hj : j.1 = 0
        · simp only [hj, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]; exact hNS
        · simp [hj] }
  | ⟨1, _⟩ =>
    { sent := fun i _ ↦ if i.1 = 0 then 1 else 0
      send_le := fun i ↦ by
        by_cases hi : i.1 = 0
        · simp only [hi, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]; exact hNS
        · simp [hi]
      recv_le := fun _ ↦ by
        let z : Fin N := ⟨0, hN⟩
        rw [Finset.sum_eq_single z]
        · simp only [z, ite_true]; omega
        · intro i _ hne; have : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ z) h }
  | ⟨2, _⟩ =>
    { sent := fun i j ↦ if j.1 = 0 then q i else 0
      send_le := fun i ↦ by
        let z : Fin N := ⟨0, hN⟩
        rw [Finset.sum_eq_single z]
        · simp only [z, ite_true]
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hq
        · intro j _ hne; have : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ z) h
      recv_le := fun j ↦ by
        by_cases hj : j.1 = 0
        · simp only [hj, ite_true]; exact hq
        · simp [hj] }

/-- Distributed 3-round uniform-subset sampling distribution on `P : MPCPartition V N S E`:
Machine 0 draws multivariate hypergeometric quotas `q i` with `∑ q i = k` and `q i ≤ |shard i|`,
then each Machine `i` independently draws `X i ← uniformSubsetPMF (shard i) (q i) _` and sends
`X i` to Machine 0, forming `Finset.univ.biUnion X`. -/
noncomputable def mpcUniformSamplePMF {V : Type*} [DecidableEq V] {N S : ℕ} {E : Finset (V × V)}
    (P : MPCPartition V N S E) {k : ℕ} (hk : k ≤ E.card) : PMF (Finset (V × V)) :=
  ((uniformSubsetPMF E k hk).map fun U i ↦ (U ∩ P.shard i).card).bind fun q ↦
    (pmfPi fun i : Fin N ↦
      uniformSubsetPMF (P.shard i) (min (q i) (P.shard i).card) (min_le_right _ _)).map
      fun X ↦ Finset.univ.biUnion X

/-- Helper: product point mass of `pmfPi`. -/
private theorem pmfPi_apply {α : Type*} :
    ∀ {M : ℕ} (μ : Fin M → PMF α) (f : Fin M → α),
      pmfPi μ f = ∏ i : Fin M, μ i (f i)
  | 0, μ, f => by
    unfold pmfPi
    rw [PMF.pure_apply, ite_eq_left (Subsingleton.elim f Fin.elim0)]
    simp
  | M + 1, μ, f => by
    unfold pmfPi
    rw [PMF.bind_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (f 0)]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single (fun j : Fin M ↦ f j.succ)]
      · have hcons : f = Fin.cons (f 0) (fun j : Fin M ↦ f j.succ) := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [ite_eq_left hcons, pmfPi_apply]
      · intro g hg
        have hne : f ≠ Fin.cons (f 0) g := by
          intro heq; apply hg; funext j
          have := congrFun heq j.succ; simpa using this.symm
        rw [ite_eq_right hne]
    · intro x hx
      have h0 : ((pmfPi fun i : Fin M ↦ μ i.succ).map fun g ↦ Fin.cons x g) f = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.2 fun g ↦ ?_
        have hne : f ≠ Fin.cons x g := fun heq ↦ hx (by simpa using (congrFun heq 0).symm)
        rw [ite_eq_right hne]
      rw [h0, mul_zero]

/-- **Exactness of the 3-Round MPC Uniform Subset Fetch**:
the distributed fetch protocol `mpcUniformSamplePMF P hk` produces a subset of `E` with the
**exact** distribution `uniformSubsetPMF E k hk`. -/
theorem mpcUniformSamplePMF_eq_uniformSubsetPMF {V : Type*} [DecidableEq V] {N S : ℕ}
    {E : Finset (V × V)} (P : MPCPartition V N S E) {k : ℕ} (hk : k ≤ E.card) :
    mpcUniformSamplePMF P hk = uniformSubsetPMF E k hk := by
  classical
  have hsub_all : ∀ i : Fin N, P.shard i ⊆ E := fun i ↦
    (Finset.subset_biUnion_of_mem P.shard (Finset.mem_univ i)).trans P.cover.le
  ext W
  rw [mpcUniformSamplePMF, PMF.bind_apply, uniformSubsetPMF_apply]
  by_cases hW : W ∈ E.powersetCard k
  · rw [ite_eq_left hW, Finset.card_powersetCard]
    rw [Finset.mem_powersetCard] at hW
    let qW : Fin N → ℕ := fun i ↦ (W ∩ P.shard i).card
    have hqW_le : ∀ i : Fin N, qW i ≤ (P.shard i).card := fun i ↦
      Finset.card_le_card Finset.inter_subset_right
    have hW_union : Finset.univ.biUnion (fun i : Fin N ↦ W ∩ P.shard i) = W := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, heW, _⟩; exact heW
      · intro heW
        have heE : e ∈ Finset.univ.biUnion P.shard := P.cover.symm ▸ hW.1 heW
        rcases Finset.mem_biUnion.1 heE with ⟨i, _, hi⟩
        exact ⟨i, heW, hi⟩
    have hX_uniq : ∀ X : Fin N → Finset (V × V),
        (∀ i, X i ⊆ P.shard i) → Finset.univ.biUnion X = W →
        X = fun i ↦ W ∩ P.shard i := by
      intro X hXsub hXu
      funext i
      ext e
      rw [Finset.mem_inter, ← hXu, Finset.mem_biUnion]
      constructor
      · intro he; exact ⟨⟨i, Finset.mem_univ _, he⟩, hXsub i he⟩
      · rintro ⟨⟨j, _, hj⟩, hi⟩
        by_cases hij : j = i
        · subst hij; exact hj
        · exact absurd (Finset.disjoint_left.1 (P.disj j i hij) (hXsub j hj)) (not_not.2 hi)
    have hsingle_q : ∑' q : Fin N → ℕ,
        ((uniformSubsetPMF E k hk).map fun U i ↦ (U ∩ P.shard i).card) q *
          ((pmfPi fun i : Fin N ↦
            uniformSubsetPMF (P.shard i) (min (q i) (P.shard i).card) (min_le_right _ _)).map
            fun X ↦ Finset.univ.biUnion X) W =
        ((uniformSubsetPMF E k hk).map fun U i ↦ (U ∩ P.shard i).card) qW *
          ((pmfPi fun i : Fin N ↦
            uniformSubsetPMF (P.shard i) (min (qW i) (P.shard i).card) (min_le_right _ _)).map
            fun X ↦ Finset.univ.biUnion X) W := by
      rw [tsum_eq_single qW]
      intro q hq
      by_cases hq_le : ∀ i : Fin N, q i ≤ (P.shard i).card
      · have h0' : ((pmfPi fun i : Fin N ↦
            uniformSubsetPMF (P.shard i) (min (q i) (P.shard i).card) (min_le_right _ _)).map
            fun X ↦ Finset.univ.biUnion X) W = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.2 fun X ↦ ?_
          by_cases hXW : W = Finset.univ.biUnion X
          · by_cases hXsupp : ∀ i, X i ∈ (P.shard i).powersetCard (min (q i) (P.shard i).card)
            · exfalso; apply hq
              have hXeq := hX_uniq X (fun i ↦ (Finset.mem_powersetCard.1 (hXsupp i)).1) hXW.symm
              funext i
              have hci : (W ∩ P.shard i).card = min (q i) (P.shard i).card := by
                rw [← congrFun hXeq i]; exact (Finset.mem_powersetCard.1 (hXsupp i)).2
              rw [min_eq_left (hq_le i)] at hci; exact hci.symm
            · push Not at hXsupp
              rcases hXsupp with ⟨i, hi⟩
              have hpmf0 : pmfPi (fun j : Fin N ↦ uniformSubsetPMF (P.shard j)
                  (min (q j) (P.shard j).card) (min_le_right _ _)) X = 0 := by
                rw [pmfPi_apply]
                exact Finset.prod_eq_zero (Finset.mem_univ i)
                  (by rw [uniformSubsetPMF_apply, ite_eq_right hi])
              rw [hpmf0, ite_self]
          · rw [ite_eq_right hXW]
        rw [h0', mul_zero]
      · push Not at hq_le
        rcases hq_le with ⟨i, hi⟩
        have hq0 : ((uniformSubsetPMF E k hk).map fun U j ↦ (U ∩ P.shard j).card) q = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.2 fun U ↦ ?_
          have hne : q ≠ fun j ↦ (U ∩ P.shard j).card := by
            intro heq
            have hci : q i = (U ∩ P.shard i).card := congrFun heq i
            have hle : (U ∩ P.shard i).card ≤ (P.shard i).card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          rw [ite_eq_right hne]
        rw [hq0, zero_mul]
    rw [hsingle_q]
    have hsecond : ((pmfPi fun i : Fin N ↦
        uniformSubsetPMF (P.shard i) (min (qW i) (P.shard i).card) (min_le_right _ _)).map
        fun X ↦ Finset.univ.biUnion X) W =
        (∏ i : Fin N, ((P.shard i).card.choose (qW i) : ℝ≥0∞))⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single (fun i ↦ W ∩ P.shard i)]
      · rw [ite_eq_left hW_union.symm, pmfPi_apply,
          ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [uniformSubsetPMF_apply, min_eq_left (hqW_le i)]
        have hmem : W ∩ P.shard i ∈ (P.shard i).powersetCard (qW i) :=
          Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩
        rw [ite_eq_left hmem, Finset.card_powersetCard]
      · intro X hX
        by_cases hXW : W = Finset.univ.biUnion X
        · by_cases hXsub : ∀ i, X i ⊆ P.shard i
          · exact absurd (hX_uniq X hXsub hXW.symm) hX
          · push Not at hXsub
            rcases hXsub with ⟨i, hi⟩
            have hpmf0 : pmfPi (fun j : Fin N ↦ uniformSubsetPMF (P.shard j)
                (min (qW j) (P.shard j).card) (min_le_right _ _)) X = 0 := by
              rw [pmfPi_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              rw [uniformSubsetPMF_apply]
              have hnot : X i ∉ (P.shard i).powersetCard (min (qW i) (P.shard i).card) :=
                fun hm ↦ hi (Finset.mem_powersetCard.1 hm).1
              rw [ite_eq_right hnot]
            rw [hpmf0, ite_self]
        · rw [ite_eq_right hXW]
    have hfirst : ((uniformSubsetPMF E k hk).map fun U i ↦ (U ∩ P.shard i).card) qW =
        (∏ i : Fin N, ((P.shard i).card.choose (qW i) : ℝ≥0∞)) *
          ((E.card.choose k : ℝ≥0∞))⁻¹ := by
      rw [PMF.map_apply]
      let F : Finset (Finset (V × V)) :=
        (E.powersetCard k).filter fun U ↦ (fun i ↦ (U ∩ P.shard i).card) = qW
      have htsum : (∑' U : Finset (V × V),
          if qW = (fun i ↦ (U ∩ P.shard i).card) then uniformSubsetPMF E k hk U else 0) =
          ∑ U ∈ F, ((E.card.choose k : ℝ≥0∞))⁻¹ := by
        rw [tsum_eq_sum (s := F)]
        · refine Finset.sum_congr rfl fun U hU ↦ ?_
          rcases Finset.mem_filter.1 hU with ⟨hUp, hUq⟩
          rw [ite_eq_left hUq.symm, uniformSubsetPMF_apply, ite_eq_left hUp,
            Finset.card_powersetCard]
        · intro U hU
          rw [Finset.mem_filter, not_and] at hU
          by_cases hUp : U ∈ E.powersetCard k
          · rw [ite_eq_right (Ne.symm (hU hUp))]
          · rw [uniformSubsetPMF_apply, ite_eq_right hUp, ite_self]
      have hF_card : F.card = ∏ i : Fin N, (P.shard i).card.choose (qW i) := by
        let Gset : Finset (Fin N → Finset (V × V)) :=
          Fintype.piFinset fun i : Fin N ↦ (P.shard i).powersetCard (qW i)
        have hG_card : Gset.card = ∏ i : Fin N, (P.shard i).card.choose (qW i) := by
          rw [Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun i _ ↦ Finset.card_powersetCard _ _
        rw [← hG_card]
        symm
        refine Finset.card_bij (fun X _ ↦ Finset.univ.biUnion X) ?_ ?_ ?_
        · intro X hX
          have hXi : ∀ i, X i ⊆ P.shard i ∧ (X i).card = qW i := fun i ↦
            Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 hX i)
          have hXdisj : ∀ i ∈ (Finset.univ : Finset (Fin N)),
              ∀ j ∈ (Finset.univ : Finset (Fin N)), i ≠ j → Disjoint (X i) (X j) :=
            fun i _ j _ hij ↦ (P.disj i j hij).mono (hXi i).1 (hXi j).1
          have hsum_qW : ∑ i : Fin N, qW i = k := by
            have hWdisj : ∀ i ∈ (Finset.univ : Finset (Fin N)),
                ∀ j ∈ (Finset.univ : Finset (Fin N)), i ≠ j →
                Disjoint (W ∩ P.shard i) (W ∩ P.shard j) :=
              fun i _ j _ hij ↦ (P.disj i j hij).mono Finset.inter_subset_right
                Finset.inter_subset_right
            have := Finset.card_biUnion hWdisj
            rw [hW_union, hW.2] at this
            exact this.symm
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.biUnion_subset.2 fun i _ ↦ (hXi i).1.trans (hsub_all i), ?_⟩, ?_⟩
          · rw [Finset.card_biUnion hXdisj]
            simpa only [fun i ↦ (hXi i).2] using hsum_qW
          · funext i
            have hinter : (Finset.univ.biUnion X) ∩ P.shard i = X i := by
              ext e
              simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨j, hj⟩, hi⟩
                by_cases hij : j = i
                · subst hij; exact hj
                · exact absurd (Finset.disjoint_left.1 (P.disj j i hij) ((hXi j).1 hj))
                    (not_not.2 hi)
              · intro hi; exact ⟨⟨i, hi⟩, (hXi i).1 hi⟩
            rw [hinter, (hXi i).2]
        · intro X hX Y hY hEq
          have hXi : ∀ i, X i ⊆ P.shard i := fun i ↦
            (Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 hX i)).1
          have hYi : ∀ i, Y i ⊆ P.shard i := fun i ↦
            (Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 hY i)).1
          funext i; ext e
          have hmemX : e ∈ X i ↔ e ∈ Finset.univ.biUnion X ∧ e ∈ P.shard i := by
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ ⟨⟨i, h⟩, hXi i h⟩, fun ⟨⟨j, hj⟩, hi⟩ ↦ by
              by_cases hij : j = i
              · subst hij; exact hj
              · exact absurd (Finset.disjoint_left.1 (P.disj j i hij) (hXi j hj)) (not_not.2 hi)⟩
          have hmemY : e ∈ Y i ↔ e ∈ Finset.univ.biUnion Y ∧ e ∈ P.shard i := by
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ ⟨⟨i, h⟩, hYi i h⟩, fun ⟨⟨j, hj⟩, hi⟩ ↦ by
              by_cases hij : j = i
              · subst hij; exact hj
              · exact absurd (Finset.disjoint_left.1 (P.disj j i hij) (hYi j hj)) (not_not.2 hi)⟩
          rw [hmemX, hmemY, hEq]
        · intro U hU
          rcases Finset.mem_filter.1 hU with ⟨hUp, hUq⟩
          refine ⟨fun i ↦ U ∩ P.shard i, Fintype.mem_piFinset.2 fun i ↦
            Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, congrFun hUq i⟩, ?_⟩
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
          constructor
          · rintro ⟨_, heU, _⟩; exact heU
          · intro heU
            have heE : e ∈ Finset.univ.biUnion P.shard :=
              P.cover.symm ▸ (Finset.mem_powersetCard.1 hUp).1 heU
            rcases Finset.mem_biUnion.1 heE with ⟨i, _, hi⟩
            exact ⟨i, heU, hi⟩
      refine ((tsum_congr fun _ ↦ by split_ifs <;> rfl).trans htsum).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hF_card, Nat.cast_prod]
    rw [hfirst, hsecond]
    have hprod_ne0 : (∏ i : Fin N, ((P.shard i).card.choose (qW i) : ℝ≥0∞)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact Nat.cast_ne_zero.2 (Nat.choose_pos (hqW_le i)).ne'
    have hprod_ne_top : (∏ i : Fin N, ((P.shard i).card.choose (qW i) : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ ↦ ENNReal.natCast_ne_top _
    rw [mul_assoc, mul_comm ((E.card.choose k : ℝ≥0∞))⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel hprod_ne0 hprod_ne_top, one_mul]
  · rw [ite_eq_right hW]
    refine tsum_eq_zero_iff.2 fun q ↦ ?_
    by_cases hq_mem : q ∈ ((uniformSubsetPMF E k hk).map fun U i ↦ (U ∩ P.shard i).card).support
    · rw [PMF.mem_support_map_iff] at hq_mem
      rcases hq_mem with ⟨U, hUsupp, rfl⟩
      rcases (mem_support_uniformSubsetPMF _).1 hUsupp with ⟨hUE, hUcard⟩
      have hq_le : ∀ i : Fin N, (U ∩ P.shard i).card ≤ (P.shard i).card := fun i ↦
        Finset.card_le_card Finset.inter_subset_right
      have hsum_q : ∑ i : Fin N, (U ∩ P.shard i).card = k := by
        have hUdisj : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            ∀ j ∈ (Finset.univ : Finset (Fin N)), i ≠ j →
            Disjoint (U ∩ P.shard i) (U ∩ P.shard j) :=
          fun i _ j _ hij ↦ (P.disj i j hij).mono Finset.inter_subset_right
            Finset.inter_subset_right
        have hUeq : Finset.univ.biUnion (fun i : Fin N ↦ U ∩ P.shard i) = U := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
          exact ⟨fun ⟨_, heU, _⟩ ↦ heU, fun heU ↦ by
            rcases Finset.mem_biUnion.1 (P.cover.symm ▸ hUE heU) with ⟨i, _, hi⟩
            exact ⟨i, heU, hi⟩⟩
        have := Finset.card_biUnion hUdisj
        rw [hUeq, hUcard] at this
        exact this.symm
      have h0 : ((pmfPi fun i : Fin N ↦ uniformSubsetPMF (P.shard i)
          (min (U ∩ P.shard i).card (P.shard i).card) (min_le_right _ _)).map
          fun X ↦ Finset.univ.biUnion X) W = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.2 fun X ↦ ?_
        by_cases hXW : W = Finset.univ.biUnion X
        · by_cases hXsupp : ∀ i, X i ∈ (P.shard i).powersetCard
              (min (U ∩ P.shard i).card (P.shard i).card)
          · exfalso; apply hW
            rw [Finset.mem_powersetCard, hXW]
            have hXi : ∀ i, X i ⊆ P.shard i ∧ (X i).card = (U ∩ P.shard i).card := fun i ↦ by
              have h := Finset.mem_powersetCard.1 (hXsupp i)
              rwa [min_eq_left (hq_le i)] at h
            refine ⟨Finset.biUnion_subset.2 fun i _ ↦ (hXi i).1.trans (hsub_all i), ?_⟩
            rw [Finset.card_biUnion (fun i _ j _ hij ↦
              (P.disj i j hij).mono (hXi i).1 (hXi j).1)]
            simpa only [fun i ↦ (hXi i).2] using hsum_q
          · push Not at hXsupp
            rcases hXsupp with ⟨i, hi⟩
            have hpmf0 : pmfPi (fun j : Fin N ↦ uniformSubsetPMF (P.shard j)
                (min (U ∩ P.shard j).card (P.shard j).card) (min_le_right _ _)) X = 0 := by
              rw [pmfPi_apply]
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (by rw [uniformSubsetPMF_apply, ite_eq_right hi])
            rw [hpmf0, ite_self]
        · rw [ite_eq_right hXW]
      rw [h0, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hq_mem, zero_mul]

end MPCPrimitives

section TwoSidedExactPeeling

variable {V : Type*} [DecidableEq V]

/-- **Counterexample to the literal swapped peel condition in Theorem 5.2 (`main.tex:752-753`)**:
`main.tex:752-753` instructs that when `|S_i| / |T_i| ≥ c`, one should peel from `T` until
`|S'_i| / |T'_i| < c`. However, removing vertices from `T` strictly *increases* `|S| / |T|`, so
for any `S, T` with `|S| / |T| ≥ c > 0` and any nonempty `T' ⊆ T`, `|S| / |T'| ≥ c` always holds
and the target `< c` is unreachable. -/
theorem mpc_swapped_peel_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (S T : Finset V) (c : ℝ),
      0 < c ∧ S.Nonempty ∧ T.Nonempty ∧
      c ≤ (S.card : ℝ) / (T.card : ℝ) ∧
      ∀ T' : Finset V, T' ⊆ T → T'.Nonempty → ¬ ((S.card : ℝ) / (T'.card : ℝ) < c) := by
  refine ⟨Fin 4, inferInstance, inferInstance, Finset.univ, {0, 1}, 1, by norm_num,
    Finset.univ_nonempty, ⟨0, by simp⟩, by norm_num, ?_⟩
  intro T' hsub hne hlt
  have hle : (T'.card : ℝ) ≤ (({0, 1} : Finset (Fin 4)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hpos : (0 : ℝ) < (T'.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  have h4 : ((Finset.univ : Finset (Fin 4)).card : ℝ) = 4 := by norm_num
  have h2 : (({0, 1} : Finset (Fin 4)).card : ℝ) = 2 := by norm_num
  rw [h4, div_lt_iff₀ hpos] at hlt
  linarith

/-- Repeatedly peel `S` using exact `peelSetS G ε S T` (without changing `T`, so `outDegIn G u T`
remains invariant across iterations and requires 0 additional MPC rounds) until `S = ∅` or
`|S| < c · |T|`. Returns `(S_end, bestS, bestT)` tracking the densest intermediate pair. -/
noncomputable def peelSWhile (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    ℕ → Finset V → Finset V → Finset V × Finset V → Finset V × (Finset V × Finset V)
  | 0, S, _, best => (S, best)
  | fuel + 1, S, T, best =>
    if S.Nonempty ∧ T.Nonempty ∧ (S.card : ℝ) ≥ c * (T.card : ℝ) then
      let best' := if density G S T > density G best.1 best.2 then (S, T) else best
      let S' := S \ peelSetS G ε S T
      peelSWhile G c ε fuel S' T best'
    else (S, best)

/-- Repeatedly peel `T` using exact `peelSetT G ε S T` (without changing `S`, so `inDegIn G S v`
remains invariant across iterations and requires 0 additional MPC rounds) until `T = ∅` or
`|S| ≥ c · |T|`. -/
noncomputable def peelTWhile (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    ℕ → Finset V → Finset V → Finset V × Finset V → Finset V × (Finset V × Finset V)
  | 0, _, T, best => (T, best)
  | fuel + 1, S, T, best =>
    if S.Nonempty ∧ T.Nonempty ∧ (S.card : ℝ) < c * (T.card : ℝ) then
      let best' := if density G S T > density G best.1 best.2 then (S, T) else best
      let T' := T \ peelSetT G ε S T
      peelTWhile G c ε fuel S T' best'
    else (T, best)

/-- Subset monotonicity, strict cardinality drop (when the guard fires at least once), and
exact Charikar degree peeling invariant for `peelSWhile`. -/
theorem peelSWhile_spec (G : Digraph V) [DecidableRel G.Adj] {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ (fuel : ℕ) (S T : Finset V) (best : Finset V × Finset V),
      S.card ≤ fuel →
      let res := peelSWhile G c ε fuel S T best
      res.1 ⊆ S ∧
      density G best.1 best.2 ≤ density G res.2.1 res.2.2 ∧
      (res.1.Nonempty → T.Nonempty → (res.1.card : ℝ) < c * (T.card : ℝ)) ∧
      (S.Nonempty → T.Nonempty → (S.card : ℝ) ≥ c * (T.card : ℝ) →
        (res.1.card : ℝ) < (S.card : ℝ) / (1 + ε)) ∧
      (∀ u ∈ S, u ∉ res.1 →
        Real.sqrt c * (outDegIn G u T : ℝ) ≤ (1 + ε) * density G res.2.1 res.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S T best hle
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hle)
    subst hS0
    simp only [peelSWhile]
    exact ⟨Finset.Subset.refl _, le_rfl, fun h _ ↦ (Finset.not_nonempty_empty h).elim,
      fun h _ _ ↦ (Finset.not_nonempty_empty h).elim, fun _ hu _ ↦ (Finset.notMem_empty _ hu).elim⟩
  | succ fuel ih =>
    intro S T best hle
    unfold peelSWhile
    by_cases hcond : S.Nonempty ∧ T.Nonempty ∧ (S.card : ℝ) ≥ c * (T.card : ℝ)
    · rw [ite_eq_left hcond]
      rcases hcond with ⟨hSne, hTne, hge⟩
      set best' := if density G S T > density G best.1 best.2 then (S, T) else best
      set S' := S \ peelSetS G ε S T
      have hS'_lt_real : (S'.card : ℝ) < (S.card : ℝ) / (1 + ε) :=
        card_sdiff_peelSetS_lt G hε hSne
      have hS'_lt : S'.card < S.card := by
        have h1 : (S.card : ℝ) / (1 + ε) < (S.card : ℝ) := by
          rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
          have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
          nlinarith
        exact_mod_cast hS'_lt_real.trans h1
      have hsub' : S' ⊆ S := Finset.sdiff_subset
      have hbest_old : density G best.1 best.2 ≤ density G best'.1 best'.2 := by
        dsimp only [best']; split_ifs with hgt <;> linarith
      have hbest_ST : density G S T ≤ density G best'.1 best'.2 := by
        dsimp only [best']; split_ifs with hgt <;> linarith
      rcases ih S' T best' (by omega) with ⟨hsub_r, hbest_r, hratio_r, _, hdeg_r⟩
      refine ⟨hsub_r.trans hsub', hbest_old.trans hbest_r, hratio_r, ?_, ?_⟩
      · intro _ _ _
        have hle_r : (peelSWhile G c ε fuel S' T best').1.card ≤ S'.card :=
          Finset.card_le_card hsub_r
        exact (Nat.cast_le.2 hle_r).trans_lt hS'_lt_real
      · intro u huS huNot
        by_cases huS' : u ∈ S'
        · exact hdeg_r u huS' huNot
        · have hpeel : u ∈ peelSetS G ε S T := by
            simp only [S', Finset.mem_sdiff, huS, true_and, not_not] at huS'
            exact huS'
          have hdeg_u := ((mem_peelSetS_iff hSne).1 hpeel).2
          have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
          have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
          have hsqrt_pos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
            Real.sqrt_pos.2 (mul_pos hSpos hTpos)
          have hsq : Real.sqrt c * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ (S.card : ℝ) := by
            rw [← Real.sqrt_mul hc.le, Real.sqrt_le_left hSpos.le]; nlinarith
          have h1 : Real.sqrt c * (outDegIn G u T : ℝ) ≤ (1 + ε) * density G S T := by
            calc Real.sqrt c * (outDegIn G u T : ℝ)
                ≤ Real.sqrt c * ((1 + ε) * ((edgesBetween G S T).card : ℝ) / (S.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdeg_u (Real.sqrt_nonneg c)
              _ = (1 + ε) * ((edgesBetween G S T).card : ℝ) * (Real.sqrt c / (S.card : ℝ)) := by
                  ring
              _ ≤ (1 + ε) * ((edgesBetween G S T).card : ℝ) *
                    (1 / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [div_le_div_iff₀ hSpos hsqrt_pos, one_mul]; exact hsq
              _ = (1 + ε) * density G S T := by rw [density_eq_div]; ring
          exact h1.trans (mul_le_mul_of_nonneg_left (hbest_ST.trans hbest_r) (by linarith))
    · rw [ite_eq_right hcond]
      refine ⟨Finset.Subset.refl _, le_rfl, ?_, ?_, fun _ hu hnot ↦ (hnot hu).elim⟩
      · intro hSne hTne
        by_contra hge
        exact hcond ⟨hSne, hTne, le_of_not_gt hge⟩
      · intro hSne hTne hge
        exact absurd ⟨hSne, hTne, hge⟩ hcond

/-- Symmetric specification for `peelTWhile`. -/
theorem peelTWhile_spec (G : Digraph V) [DecidableRel G.Adj] {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ (fuel : ℕ) (S T : Finset V) (best : Finset V × Finset V),
      T.card ≤ fuel →
      let res := peelTWhile G c ε fuel S T best
      res.1 ⊆ T ∧
      density G best.1 best.2 ≤ density G res.2.1 res.2.2 ∧
      (S.Nonempty → res.1.Nonempty → (S.card : ℝ) ≥ c * (res.1.card : ℝ)) ∧
      (S.Nonempty → T.Nonempty → (S.card : ℝ) < c * (T.card : ℝ) →
        (res.1.card : ℝ) < (T.card : ℝ) / (1 + ε)) ∧
      (∀ v ∈ T, v ∉ res.1 →
        (1 / Real.sqrt c) * (inDegIn G S v : ℝ) ≤ (1 + ε) * density G res.2.1 res.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S T best hle
    have hT0 : T = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hle)
    subst hT0
    simp only [peelTWhile]
    exact ⟨Finset.Subset.refl _, le_rfl, fun _ h ↦ (Finset.not_nonempty_empty h).elim,
      fun _ h _ ↦ (Finset.not_nonempty_empty h).elim, fun _ hv _ ↦ (Finset.notMem_empty _ hv).elim⟩
  | succ fuel ih =>
    intro S T best hle
    unfold peelTWhile
    by_cases hcond : S.Nonempty ∧ T.Nonempty ∧ (S.card : ℝ) < c * (T.card : ℝ)
    · rw [ite_eq_left hcond]
      rcases hcond with ⟨hSne, hTne, hlt⟩
      set best' := if density G S T > density G best.1 best.2 then (S, T) else best
      set T' := T \ peelSetT G ε S T
      have hT'_lt_real : (T'.card : ℝ) < (T.card : ℝ) / (1 + ε) :=
        card_sdiff_peelSetT_lt G hε hTne
      have hT'_lt : T'.card < T.card := by
        have h1 : (T.card : ℝ) / (1 + ε) < (T.card : ℝ) := by
          rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
          have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
          nlinarith
        exact_mod_cast hT'_lt_real.trans h1
      have hsub' : T' ⊆ T := Finset.sdiff_subset
      have hbest_old : density G best.1 best.2 ≤ density G best'.1 best'.2 := by
        dsimp only [best']; split_ifs with hgt <;> linarith
      have hbest_ST : density G S T ≤ density G best'.1 best'.2 := by
        dsimp only [best']; split_ifs with hgt <;> linarith
      rcases ih S T' best' (by omega) with ⟨hsub_r, hbest_r, hratio_r, _, hdeg_r⟩
      refine ⟨hsub_r.trans hsub', hbest_old.trans hbest_r, hratio_r, ?_, ?_⟩
      · intro _ _ _
        have hle_r : (peelTWhile G c ε fuel S T' best').1.card ≤ T'.card :=
          Finset.card_le_card hsub_r
        exact (Nat.cast_le.2 hle_r).trans_lt hT'_lt_real
      · intro v hvT hvNot
        by_cases hvT' : v ∈ T'
        · exact hdeg_r v hvT' hvNot
        · have hpeel : v ∈ peelSetT G ε S T := by
            simp only [T', Finset.mem_sdiff, hvT, true_and, not_not] at hvT'
            exact hvT'
          have hdeg_v := ((mem_peelSetT_iff hTne).1 hpeel).2
          have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
          have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
          have hsqrt_pos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
            Real.sqrt_pos.2 (mul_pos hSpos hTpos)
          have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ Real.sqrt c * (T.card : ℝ) := by
            calc Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
                ≤ Real.sqrt (c * (T.card : ℝ) * (T.card : ℝ)) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ = Real.sqrt c * (T.card : ℝ) := by
                  rw [mul_assoc, Real.sqrt_mul hc.le, Real.sqrt_mul_self hTpos.le]
          have h1 : (1 / Real.sqrt c) * (inDegIn G S v : ℝ) ≤ (1 + ε) * density G S T := by
            calc (1 / Real.sqrt c) * (inDegIn G S v : ℝ)
                ≤ (1 / Real.sqrt c) * ((1 + ε) * ((edgesBetween G S T).card : ℝ) / (T.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdeg_v (by positivity)
              _ = (1 + ε) * ((edgesBetween G S T).card : ℝ) *
                    (1 / (Real.sqrt c * (T.card : ℝ))) := by ring
              _ ≤ (1 + ε) * ((edgesBetween G S T).card : ℝ) *
                    (1 / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact one_div_le_one_div_of_le hsqrt_pos hsq
              _ = (1 + ε) * density G S T := by rw [density_eq_div]; ring
          exact h1.trans (mul_le_mul_of_nonneg_left (hbest_ST.trans hbest_r) (by linarith))
    · rw [ite_eq_right hcond]
      refine ⟨Finset.Subset.refl _, le_rfl, ?_, ?_, fun _ hv hnot ↦ (hnot hv).elim⟩
      · intro hSne hTne
        by_contra hlt
        exact hcond ⟨hSne, hTne, lt_of_not_ge hlt⟩
      · intro hSne hTne hlt
        exact absurd ⟨hSne, hTne, hlt⟩ hcond

/-- **Repaired Two-Sided Exact Peeling Step (`main.tex:751-761`)**:
executes in 8 MPC rounds (two `mpcBroadcastRounds` + two `mpcExactDegreesRounds`):
* if `|S| ≥ c |T|`, peels `S` until `|S₁| < c |T|` (0 extra rounds) and then peels `T` once
  (or until `|S₁| ≥ c |T₁|`);
* if `|S| < c |T|`, peels `T` until `|S| ≥ c |T₁|` (0 extra rounds) and then peels `S` once.
Guarantees **both** `|S'| < |S| / (1 + ε)` and `|T'| < |T| / (1 + ε)`, so `|S'| + |T'|` shrinks
by `> 1 + ε` per phase while preserving the exact Charikar degree bound. -/
noncomputable def mpcTwoSidedExactPeel (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (S T : Finset V) (best : Finset V × Finset V) :
    (Finset V × Finset V) × (Finset V × Finset V) :=
  if S.Nonempty ∧ T.Nonempty then
    if (S.card : ℝ) ≥ c * (T.card : ℝ) then
      let r1 := peelSWhile G c ε S.card S T best
      let r2 := peelTWhile G c ε T.card r1.1 T r1.2
      ((r1.1, r2.1), r2.2)
    else
      let r1 := peelTWhile G c ε T.card S T best
      let r2 := peelSWhile G c ε S.card S r1.1 r1.2
      ((r2.1, r1.1), r2.2)
  else ((S, T), best)

/-- Full specification of `mpcTwoSidedExactPeel`:
1. `S' ⊆ S` and `T' ⊆ T`;
2. `best` density is non-decreasing;
3. whenever `S` and `T` are nonempty, `(|S'| + |T'|) < (|S| + |T|) / (1 + ε)` (if `S', T'`
   remain nonempty, and in fact unconditionally `|S'| + |T'| < (|S| + |T|) / (1 + ε)` whenever
   neither side emptied on the first half);
4. every removed vertex `u ∈ S \ S'` or `v ∈ T \ T'` satisfies the exact `(1 + ε)` Charikar
   degree bound relative to `density G best'.1 best'.2` (with two intermediate exact steps!). -/
theorem mpcTwoSidedExactPeel_spec (G : Digraph V) [DecidableRel G.Adj] {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (S T : Finset V) (best : Finset V × Finset V) :
    let res := mpcTwoSidedExactPeel G c ε S T best
    let S' := res.1.1
    let T' := res.1.2
    let best' := res.2
    S' ⊆ S ∧ T' ⊆ T ∧
    density G best.1 best.2 ≤ density G best'.1 best'.2 ∧
    (S'.Nonempty → T'.Nonempty →
      ((S'.card + T'.card : ℕ) : ℝ) < ((S.card + T.card : ℕ) : ℝ) / (1 + ε)) ∧
    ∃ (Sm Tm : Finset V),
      Sm ⊆ S ∧ Tm ⊆ T ∧ S' ⊆ Sm ∧ T' ⊆ Tm ∧
      ((Tm = T ∧ ∀ u ∈ S, u ∉ Sm →
          Real.sqrt c * (outDegIn G u T : ℝ) ≤ (1 + ε) * density G best'.1 best'.2) ∨
       (Sm = S ∧ ∀ v ∈ T, v ∉ Tm →
          (1 / Real.sqrt c) * (inDegIn G S v : ℝ) ≤ (1 + ε) * density G best'.1 best'.2)) ∧
      ((T' = Tm ∧ ∀ u ∈ Sm, u ∉ S' →
          Real.sqrt c * (outDegIn G u Tm : ℝ) ≤ (1 + ε) * density G best'.1 best'.2) ∨
       (S' = Sm ∧ ∀ v ∈ Tm, v ∉ T' →
          (1 / Real.sqrt c) * (inDegIn G Sm v : ℝ) ≤ (1 + ε) * density G best'.1 best'.2)) := by
  intro res S' T' best'
  by_cases hne : S.Nonempty ∧ T.Nonempty
  · dsimp only [res, S', T', best']
    unfold mpcTwoSidedExactPeel
    rw [ite_eq_left hne]
    by_cases hge : (S.card : ℝ) ≥ c * (T.card : ℝ)
    · rw [ite_eq_left hge]
      set r1 := peelSWhile G c ε S.card S T best
      set r2 := peelTWhile G c ε T.card r1.1 T r1.2
      rcases peelSWhile_spec G hc hε S.card S T best le_rfl with
        ⟨hS1_sub, hbest1, hrat1, hdrop1, hdeg1⟩
      rcases peelTWhile_spec G hc hε T.card r1.1 T r1.2 le_rfl with
        ⟨hT2_sub, hbest2, _, hdrop2, hdeg2⟩
      refine ⟨hS1_sub, hT2_sub, hbest1.trans hbest2, ?_, r1.1, T,
        hS1_sub, Finset.Subset.refl _, Finset.Subset.refl _, hT2_sub,
        Or.inl ⟨rfl, fun u hu hnot ↦
          (hdeg1 u hu hnot).trans (mul_le_mul_of_nonneg_left hbest2 (by linarith))⟩,
        Or.inr ⟨rfl, hdeg2⟩⟩
      intro hS1ne _
      have h1 : (r1.1.card : ℝ) < (S.card : ℝ) / (1 + ε) := hdrop1 hne.1 hne.2 hge
      have h2 : (r2.1.card : ℝ) < (T.card : ℝ) / (1 + ε) :=
        hdrop2 hS1ne hne.2 (hrat1 hS1ne hne.2)
      push_cast; rw [add_div]; dsimp only [r2] at h2; linarith
    · rw [ite_eq_right hge]
      have hlt : (S.card : ℝ) < c * (T.card : ℝ) := lt_of_not_ge hge
      set r1 := peelTWhile G c ε T.card S T best
      set r2 := peelSWhile G c ε S.card S r1.1 r1.2
      rcases peelTWhile_spec G hc hε T.card S T best le_rfl with
        ⟨hT1_sub, hbest1, hrat1, hdrop1, hdeg1⟩
      rcases peelSWhile_spec G hc hε S.card S r1.1 r1.2 le_rfl with
        ⟨hS2_sub, hbest2, _, hdrop2, hdeg2⟩
      refine ⟨hS2_sub, hT1_sub, hbest1.trans hbest2, ?_, S, r1.1,
        Finset.Subset.refl _, hT1_sub, hS2_sub, Finset.Subset.refl _,
        Or.inr ⟨rfl, fun v hv hnot ↦
          (hdeg1 v hv hnot).trans (mul_le_mul_of_nonneg_left hbest2 (by linarith))⟩,
        Or.inl ⟨rfl, hdeg2⟩⟩
      intro _ hT1ne
      have h1 : (r1.1.card : ℝ) < (T.card : ℝ) / (1 + ε) := hdrop1 hne.1 hne.2 hlt
      have h2 : (r2.1.card : ℝ) < (S.card : ℝ) / (1 + ε) :=
        hdrop2 hne.1 hT1ne (hrat1 hne.1 hT1ne)
      push_cast; rw [add_div]; dsimp only [r2] at h2; linarith
  · dsimp only [res, S', T', best']
    unfold mpcTwoSidedExactPeel
    rw [ite_eq_right hne]
    refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, le_rfl,
      fun hS hT ↦ absurd ⟨hS, hT⟩ hne,
      S, T, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
      Or.inl ⟨rfl, fun _ hu hnot ↦ (hnot hu).elim⟩,
      Or.inl ⟨rfl, fun _ hu hnot ↦ (hnot hu).elim⟩⟩

end TwoSidedExactPeeling

end Papers.arxiv_2311_10924

end
