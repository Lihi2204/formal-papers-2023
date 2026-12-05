module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12119.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(n²)` Distortion Upper Bound (`RepMatch`)

Formalizes Section 3 (`sec:UBs`, `main.tex:271-321`) of Nima Anari, Moses Charikar, and
Prasanna Ramakrishnan, *Distortion in metric matching with ordinal preferences*
(`arXiv:2305.12119`).

## Main definitions

- `RepCluster`: a cluster `(S_j, r_j, λ_j)` maintained by `RepMatch` (Algorithm 1, `def:alg1`).
- `repMatchClusters`: the final merged partition produced by `RepMatch`.
- `repMatch`: the deterministic `RepMatch` matching mechanism (`Profile n → Matching n`).

## Main results

- `repMatch_distortion_bound`: `RepMatch` guarantees distortion at most `2 n²`, i.e.
  `matchingCost d (repMatch P) ≤ 2 * (n : ℝ) ^ 2 * optCost d` for every consistent pseudometric.
- `exists_detMechanism_quad_distortion`: Theorem in Section 3 (`main.tex:273-275`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 3 (`sec:UBs`), Algorithm 1 (`def:alg1`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

/-- A cluster `(S_j, r_j, λ_j)` maintained by the `RepMatch` algorithm (`def:alg1`). -/
@[ext]
structure RepCluster (n : ℕ) where
  /-- Set of agents in the cluster. -/
  members : Finset (Fin n)
  /-- Designated representative agent of the cluster. -/
  rep : Fin n
  /-- Exponent parameter `λ_j` governing the distance invariant. -/
  level : ℕ

/-- The initial singleton clusters `{a_i}` with representative `a_i` and `λ_i = 0`. -/
def initClusters (n : ℕ) : List (RepCluster n) :=
  (List.finRange n).map fun a ↦ ⟨{a}, a, 0⟩

/-- Merge two clusters according to `RepMatch`: union of members, representative of the higher
level (breaking ties toward the first cluster), and level `max(λ₁, λ₂)` if `λ₁ ≠ λ₂` else
`λ₁ + 1`. -/
def mergeCluster {n : ℕ} (c₁ c₂ : RepCluster n) : RepCluster n where
  members := c₁.members ∪ c₂.members
  rep := if c₂.level ≤ c₁.level then c₁.rep else c₂.rep
  level := if c₁.level = c₂.level then c₁.level + 1 else max c₁.level c₂.level

/-- Top `|S|` items of cluster `c`'s representative under preference profile `P`. -/
def clusterTopChoices {n : ℕ} (P : Profile n) (c : RepCluster n) : Finset (Fin n) :=
  topChoices P c.rep c.members.card

/-- Structural partition invariant for the list of clusters during `RepMatch`. -/
def ValidClusterPartition {n : ℕ} (cs : List (RepCluster n)) : Prop :=
  (∀ i : Fin cs.length, cs[i.val].rep ∈ cs[i.val].members) ∧
  (∀ i j : Fin cs.length, i ≠ j → Disjoint cs[i.val].members cs[j.val].members) ∧
  (∀ a : Fin n, ∃ i : Fin cs.length, a ∈ cs[i.val].members) ∧
  (∀ i : Fin cs.length, 2 ^ cs[i.val].level ≤ cs[i.val].members.card)

/-- Distance invariant (`eq:inv1`) for a cluster `c` with respect to optimal matching `Mopt`. -/
def SatisfiesClusterInv {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (Mopt : Matching n)
    (c : RepCluster n) : Prop :=
  ∀ a ∈ c.members,
    @dist _ d.toDist (.inl a) (.inl c.rep) + abDist d a (Mopt a) ≤
      (2 : ℝ) ^ c.level * ∑ k ∈ c.members, abDist d k (Mopt k)

/-- Find a pair of distinct cluster indices whose representatives' top choices overlap, if one
exists. -/
noncomputable def findOverlapPair {n : ℕ} (P : Profile n) (cs : List (RepCluster n)) :
    Option (Fin cs.length × Fin cs.length) := by
  classical
  exact if h : ∃ i j : Fin cs.length, i ≠ j ∧
      ¬ Disjoint (clusterTopChoices P cs[i.val]) (clusterTopChoices P cs[j.val]) then
    some (h.choose, h.choose_spec.choose)
  else
    none

private theorem findOverlapPair_some_spec {n : ℕ} (P : Profile n) (cs : List (RepCluster n))
    {i j : Fin cs.length} (h : findOverlapPair P cs = some (i, j)) :
    i ≠ j ∧ ¬ Disjoint (clusterTopChoices P cs[i.val]) (clusterTopChoices P cs[j.val]) := by
  classical
  unfold findOverlapPair at h
  split_ifs at h with hex
  · cases h
    exact hex.choose_spec.choose_spec

private theorem findOverlapPair_none_spec {n : ℕ} (P : Profile n) (cs : List (RepCluster n))
    (h : findOverlapPair P cs = none) (i j : Fin cs.length) (hij : i ≠ j) :
    Disjoint (clusterTopChoices P cs[i.val]) (clusterTopChoices P cs[j.val]) := by
  classical
  unfold findOverlapPair at h
  split_ifs at h with hex
  push Not at hex
  exact hex i j hij

/-- Remove two distinct indices `i ≠ j` from `cs` and prepend their merged cluster. -/
def mergeAt {n : ℕ} (cs : List (RepCluster n)) (i j : Fin cs.length) : List (RepCluster n) :=
  mergeCluster cs[i.val] cs[j.val] ::
    ((List.finRange cs.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).map fun k ↦ cs[k.val]

private theorem length_mergeAt_lt {n : ℕ} (cs : List (RepCluster n))
    {i j : Fin cs.length} (hij : i ≠ j) :
    (mergeAt cs i j).length < cs.length := by
  unfold mergeAt
  simp only [List.length_cons, List.length_map]
  have hnodup : (List.finRange cs.length).Nodup := List.nodup_finRange cs.length
  have hsub : ((List.finRange cs.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).toFinset =
      Finset.univ \ ({i, j} : Finset (Fin cs.length)) := by
    ext k
    simp
  have hcard : ((List.finRange cs.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).length =
      (Finset.univ \ ({i, j} : Finset (Fin cs.length))).card := by
    rw [← hsub, List.toFinset_card_of_nodup (hnodup.filter _)]
  rw [hcard]
  have hpair : ({i, j} : Finset (Fin cs.length)) ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset hpair, Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  have h2 : 2 ≤ cs.length := by
    have hcard_le := Finset.card_le_card hpair
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard_le
    exact hcard_le
  omega

/-- Iterative merging loop of `RepMatch`, terminating when all representatives' top choices are
pairwise disjoint. -/
noncomputable def repMatchLoop {n : ℕ} (P : Profile n) (cs : List (RepCluster n)) :
    List (RepCluster n) :=
  match _h : findOverlapPair P cs with
  | none => cs
  | some (i, j) => repMatchLoop P (mergeAt cs i j)
termination_by cs.length
decreasing_by exact length_mergeAt_lt cs (findOverlapPair_some_spec P cs _h).1

/-- The final list of clusters produced by `RepMatch` starting from singletons. -/
noncomputable def repMatchClusters {n : ℕ} (P : Profile n) : List (RepCluster n) :=
  repMatchLoop P (initClusters n)

private theorem initClusters_length (n : ℕ) : (initClusters n).length = n := by
  simp [initClusters]

private theorem initClusters_getElem (n : ℕ) (k : ℕ) (hk : k < (initClusters n).length) :
    (initClusters n)[k] = ⟨{⟨k, by rwa [initClusters_length] at hk⟩},
      ⟨k, by rwa [initClusters_length] at hk⟩, 0⟩ := by
  simp [initClusters]

private theorem validClusterPartition_init (n : ℕ) :
    ValidClusterPartition (initClusters n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [initClusters_getElem n i.val i.isLt]
    simp
  · intro i j hij
    rw [initClusters_getElem n i.val i.isLt, initClusters_getElem n j.val j.isLt]
    dsimp only
    rw [Finset.disjoint_singleton]
    intro hval
    apply hij
    exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) hval)
  · intro a
    refine ⟨⟨a.val, by rw [initClusters_length]; exact a.isLt⟩, ?_⟩
    rw [initClusters_getElem]
    simp
  · intro i
    rw [initClusters_getElem n i.val i.isLt]
    simp

private theorem satisfiesClusterInv_init {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (Mopt : Matching n) (i : Fin (initClusters n).length) :
    SatisfiesClusterInv d Mopt (initClusters n)[i.val] := by
  rw [initClusters_getElem n i.val i.isLt]
  intro a ha
  simp only [Finset.mem_singleton] at ha
  subst ha
  simp

/-- Equation (2) (`eq:inv2`): under `SatisfiesClusterInv`, every item among `c.rep`'s top `|S|`
choices is within distance `2^λ * ∑_{k ∈ S} d_k` of `c.rep`. -/
theorem dist_rep_topChoice_le {n : ℕ} {P : Profile n}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hcon : ConsistentMetric P d)
    {Mopt : Matching n} {c : RepCluster n} (hinv : SatisfiesClusterInv d Mopt c)
    {b : Fin n} (hb : b ∈ clusterTopChoices P c) :
    abDist d c.rep b ≤ (2 : ℝ) ^ c.level * ∑ k ∈ c.members, abDist d k (Mopt k) := by
  classical
  let T : Finset (Fin n) := c.members.image Mopt
  have hTcard : c.members.card ≤ T.card := by
    rw [Finset.card_image_of_injective _ Mopt.injective]
  obtain ⟨b', hb'T, hrank⟩ := exists_rank_ge_of_card_le P c.rep hTcard hb
  rcases Finset.mem_image.1 hb'T with ⟨a, ha, rfl⟩
  have hle1 : abDist d c.rep b ≤ abDist d c.rep (Mopt a) :=
    hcon.dist_le_of_prefers ((prefers_iff P c.rep b (Mopt a)).2 hrank)
  have hle2 : abDist d c.rep (Mopt a) ≤
      @dist _ d.toDist (.inl a) (.inl c.rep) + abDist d a (Mopt a) := by
    rw [abDist_eq, abDist_eq, @dist_comm _ d (.inl a) (.inl c.rep)]
    exact @dist_triangle _ d (.inl c.rep) (.inl a) (.inr (Mopt a))
  exact le_trans hle1 (le_trans hle2 (hinv a ha))

private theorem pow_two_merge_le {n : ℕ} {c₁ c₂ : RepCluster n}
    (hdisj : Disjoint c₁.members c₂.members)
    (h1 : 2 ^ c₁.level ≤ c₁.members.card) (h2 : 2 ^ c₂.level ≤ c₂.members.card) :
    2 ^ (mergeCluster c₁ c₂).level ≤ (mergeCluster c₁ c₂).members.card := by
  simp only [mergeCluster]
  rw [Finset.card_union_of_disjoint hdisj]
  split_ifs with heq
  · rw [pow_succ, mul_two]
    rw [← heq] at h2
    omega
  · have hmax : 2 ^ max c₁.level c₂.level ≤ 2 ^ c₁.level + 2 ^ c₂.level := by
      rcases le_total c₁.level c₂.level with hle | hle
      · rw [max_eq_right hle]
        exact Nat.le_add_left _ _
      · rw [max_eq_left hle]
        exact Nat.le_add_right _ _
    omega

private theorem satisfiesClusterInv_merge_aux {n : ℕ} {P : Profile n}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hcon : ConsistentMetric P d)
    {Mopt : Matching n} {c₁ c₂ : RepCluster n}
    (hdisj : Disjoint c₁.members c₂.members)
    (hinv₁ : SatisfiesClusterInv d Mopt c₁) (hinv₂ : SatisfiesClusterInv d Mopt c₂)
    (hle : c₁.level ≤ c₂.level)
    {b : Fin n} (hb₁ : b ∈ clusterTopChoices P c₁) (hb₂ : b ∈ clusterTopChoices P c₂) :
    ∀ a ∈ c₁.members ∪ c₂.members,
      @dist _ d.toDist (.inl a) (.inl c₂.rep) + abDist d a (Mopt a) ≤
        (2 : ℝ) ^ (if c₁.level = c₂.level then c₁.level + 1 else max c₁.level c₂.level) *
          ∑ k ∈ c₁.members ∪ c₂.members, abDist d k (Mopt k) := by
  let S₁ : ℝ := ∑ k ∈ c₁.members, abDist d k (Mopt k)
  let S₂ : ℝ := ∑ k ∈ c₂.members, abDist d k (Mopt k)
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun k _ ↦ abDist_nonneg d k (Mopt k)
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun k _ ↦ abDist_nonneg d k (Mopt k)
  have hsum_union :
      ∑ k ∈ c₁.members ∪ c₂.members, abDist d k (Mopt k) = S₁ + S₂ :=
    Finset.sum_union hdisj
  let L : ℕ := if c₁.level = c₂.level then c₁.level + 1 else max c₁.level c₂.level
  have hL1 : c₁.level + 1 ≤ L := by
    dsimp only [L]
    split_ifs with heq
    · exact le_rfl
    · have hlt : c₁.level < c₂.level := lt_of_le_of_ne hle heq
      rw [max_eq_right hle]
      omega
  have hL2 : c₂.level ≤ L := by
    dsimp only [L]
    split_ifs with heq
    · omega
    · exact le_max_right _ _
  have hpow1 : (2 : ℝ) ^ (c₁.level + 1) ≤ (2 : ℝ) ^ L :=
    pow_le_pow_right₀ (by norm_num) hL1
  have hpow2 : (2 : ℝ) ^ c₂.level ≤ (2 : ℝ) ^ L :=
    pow_le_pow_right₀ (by norm_num) hL2
  intro a ha
  rw [hsum_union]
  rcases Finset.mem_union.1 ha with ha₁ | ha₂
  · have hstep1 : @dist _ d.toDist (.inl a) (.inl c₂.rep) ≤
        @dist _ d.toDist (.inl a) (.inl c₁.rep) +
          abDist d c₁.rep b + abDist d c₂.rep b := by
      rw [abDist_eq, abDist_eq]
      have t1 := @dist_triangle _ d (.inl a) (.inl c₁.rep) (.inl c₂.rep)
      have t2 := @dist_triangle _ d (.inl c₁.rep) (.inr b) (.inl c₂.rep)
      rw [@dist_comm _ d (.inr b) (.inl c₂.rep)] at t2
      linarith
    have ha_inv := hinv₁ a ha₁
    have htop₁ := dist_rep_topChoice_le hcon hinv₁ hb₁
    have htop₂ := dist_rep_topChoice_le hcon hinv₂ hb₂
    have htwo : (2 : ℝ) ^ c₁.level * S₁ + (2 : ℝ) ^ c₁.level * S₁ =
        (2 : ℝ) ^ (c₁.level + 1) * S₁ := by
      rw [pow_succ]; ring
    have hbound1 : (2 : ℝ) ^ (c₁.level + 1) * S₁ ≤ (2 : ℝ) ^ L * S₁ :=
      mul_le_mul_of_nonneg_right hpow1 hS₁
    have hbound2 : (2 : ℝ) ^ c₂.level * S₂ ≤ (2 : ℝ) ^ L * S₂ :=
      mul_le_mul_of_nonneg_right hpow2 hS₂
    linarith
  · have ha_inv := hinv₂ a ha₂
    have hbound2 : (2 : ℝ) ^ c₂.level * S₂ ≤ (2 : ℝ) ^ L * S₂ :=
      mul_le_mul_of_nonneg_right hpow2 hS₂
    have hbound1 : 0 ≤ (2 : ℝ) ^ L * S₁ := by positivity
    linarith

private theorem satisfiesClusterInv_merge {n : ℕ} {P : Profile n}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hcon : ConsistentMetric P d)
    {Mopt : Matching n} {c₁ c₂ : RepCluster n}
    (hdisj : Disjoint c₁.members c₂.members)
    (hinv₁ : SatisfiesClusterInv d Mopt c₁) (hinv₂ : SatisfiesClusterInv d Mopt c₂)
    (hoverlap : ¬ Disjoint (clusterTopChoices P c₁) (clusterTopChoices P c₂)) :
    SatisfiesClusterInv d Mopt (mergeCluster c₁ c₂) := by
  obtain ⟨b, hb₁, hb₂⟩ := Finset.not_disjoint_iff.1 hoverlap
  intro a ha
  change @dist _ d.toDist (.inl a) (.inl (if c₂.level ≤ c₁.level then c₁.rep else c₂.rep)) +
      abDist d a (Mopt a) ≤
    (2 : ℝ) ^ (if c₁.level = c₂.level then c₁.level + 1 else max c₁.level c₂.level) *
      ∑ k ∈ c₁.members ∪ c₂.members, abDist d k (Mopt k)
  change a ∈ c₁.members ∪ c₂.members at ha
  by_cases hge : c₂.level ≤ c₁.level
  · simp only [hge, ↓reduceIte]
    have haux := satisfiesClusterInv_merge_aux hcon hdisj.symm hinv₂ hinv₁ hge hb₂ hb₁ a
      (by rwa [Finset.union_comm])
    have heq_lvl :
        (if c₂.level = c₁.level then c₂.level + 1 else max c₂.level c₁.level) =
          (if c₁.level = c₂.level then c₁.level + 1 else max c₁.level c₂.level) := by
      by_cases h : c₁.level = c₂.level
      · simp [h]
      · have h' : c₂.level ≠ c₁.level := Ne.symm h
        simp [h, h', max_comm]
    rw [heq_lvl, Finset.union_comm] at haux
    exact haux
  · simp only [hge, ↓reduceIte]
    have hle : c₁.level ≤ c₂.level := le_of_not_ge hge
    exact satisfiesClusterInv_merge_aux hcon hdisj hinv₁ hinv₂ hle hb₁ hb₂ a ha

private theorem validClusterPartition_mergeAt {n : ℕ} {cs : List (RepCluster n)}
    (hval : ValidClusterPartition cs) {i j : Fin cs.length} (hij : i ≠ j) :
    ValidClusterPartition (mergeAt cs i j) := by
  rcases hval with ⟨hrep, hdisj, hcov, hpow⟩
  let rest : List (Fin cs.length) :=
    (List.finRange cs.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)
  have hlen : (mergeAt cs i j).length = rest.length + 1 := by
    simp [mergeAt, rest]
  have hmem_rest : ∀ (m : ℕ) (hm : m < rest.length), rest[m] ≠ i ∧ rest[m] ≠ j := by
    intro m hm
    have hmem : rest[m] ∈ rest := List.getElem_mem hm
    simp only [rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact hmem
  have hrest_inj : ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ < rest.length) (hm₂ : m₂ < rest.length),
      rest[m₁] = rest[m₂] → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ heq
    have hnd : rest.Nodup := (List.nodup_finRange cs.length).filter _
    exact (List.Nodup.getElem_inj_iff hnd).1 heq
  have hget_zero : (mergeAt cs i j)[0]'(by omega) = mergeCluster cs[i.val] cs[j.val] := rfl
  have hget_succ : ∀ (m : ℕ) (hm : m < rest.length),
      (mergeAt cs i j)[m + 1]'(by omega) = cs[rest[m].val] := by
    intro m hm
    simp [mergeAt, rest]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx
    rcases idx with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      rw [hget_zero]
      simp only [mergeCluster]
      split_ifs
      · exact Finset.mem_union_left _ (hrep i)
      · exact Finset.mem_union_right _ (hrep j)
    | succ m =>
      have hm : m < rest.length := by omega
      rw [hget_succ m hm]
      exact hrep rest[m]
  · intro idx₁ idx₂ hne
    rcases idx₁ with ⟨idx₁, hidx₁⟩
    rcases idx₂ with ⟨idx₂, hidx₂⟩
    cases idx₁ with
    | zero =>
      cases idx₂ with
      | zero => exact absurd rfl hne
      | succ m₂ =>
        have hm₂ : m₂ < rest.length := by omega
        rw [hget_zero, hget_succ m₂ hm₂]
        have ⟨hne_i, hne_j⟩ := hmem_rest m₂ hm₂
        exact Finset.disjoint_union_left.2
          ⟨hdisj i rest[m₂] hne_i.symm, hdisj j rest[m₂] hne_j.symm⟩
    | succ m₁ =>
      have hm₁ : m₁ < rest.length := by omega
      cases idx₂ with
      | zero =>
        rw [hget_zero, hget_succ m₁ hm₁]
        have ⟨hne_i, hne_j⟩ := hmem_rest m₁ hm₁
        exact Finset.disjoint_union_right.2
          ⟨hdisj rest[m₁] i hne_i, hdisj rest[m₁] j hne_j⟩
      | succ m₂ =>
        have hm₂ : m₂ < rest.length := by omega
        rw [hget_succ m₁ hm₁, hget_succ m₂ hm₂]
        apply hdisj
        intro heq
        apply hne
        have hm_eq := hrest_inj hm₁ hm₂ heq
        exact Fin.ext (congrArg (· + 1) hm_eq)
  · intro a
    obtain ⟨k, hk⟩ := hcov a
    by_cases hki : k = i
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [hget_zero]
      subst hki
      simp [mergeCluster, hk]
    · by_cases hkj : k = j
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hget_zero]
        subst hkj
        simp [mergeCluster, hk]
      · have hk_mem : k ∈ rest := by
          simp [rest, List.mem_filter, List.mem_finRange, hki, hkj]
        obtain ⟨m, hm, hmk⟩ := List.getElem_of_mem hk_mem
        refine ⟨⟨m + 1, by omega⟩, ?_⟩
        rw [hget_succ m hm]
        simpa only [hmk] using hk
  · intro idx
    rcases idx with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      rw [hget_zero]
      exact pow_two_merge_le (hdisj i j hij) (hpow i) (hpow j)
    | succ m =>
      have hm : m < rest.length := by omega
      rw [hget_succ m hm]
      exact hpow rest[m]

private theorem satisfiesClusterInv_mergeAt {n : ℕ} {P : Profile n}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hcon : ConsistentMetric P d)
    {Mopt : Matching n} {cs : List (RepCluster n)}
    (hval : ValidClusterPartition cs)
    (hinv : ∀ k : Fin cs.length, SatisfiesClusterInv d Mopt cs[k.val])
    {i j : Fin cs.length} (hij : i ≠ j)
    (hoverlap : ¬ Disjoint (clusterTopChoices P cs[i.val]) (clusterTopChoices P cs[j.val])) :
    ∀ k : Fin (mergeAt cs i j).length, SatisfiesClusterInv d Mopt (mergeAt cs i j)[k.val] := by
  let rest : List (Fin cs.length) :=
    (List.finRange cs.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)
  have hlen : (mergeAt cs i j).length = rest.length + 1 := by
    simp [mergeAt, rest]
  intro idx
  rcases idx with ⟨idx, hidx⟩
  cases idx with
  | zero =>
    exact satisfiesClusterInv_merge hcon (hval.2.1 i j hij) (hinv i) (hinv j) hoverlap
  | succ m =>
    have hm : m < rest.length := by omega
    have hget : (mergeAt cs i j)[m + 1]'hidx = cs[rest[m].val] := by
      simp [mergeAt, rest]
    rw [hget]
    exact hinv rest[m]

private theorem repMatchLoop_eq_none {n : ℕ} (P : Profile n) (cs : List (RepCluster n))
    (h : findOverlapPair P cs = none) :
    repMatchLoop P cs = cs := by
  conv_lhs => rw [repMatchLoop]
  split
  · rfl
  · rename_i hsome
    rw [h] at hsome
    cases hsome

private theorem repMatchLoop_eq_some {n : ℕ} (P : Profile n) (cs : List (RepCluster n))
    {i j : Fin cs.length} (h : findOverlapPair P cs = some (i, j)) :
    repMatchLoop P cs = repMatchLoop P (mergeAt cs i j) := by
  conv_lhs => rw [repMatchLoop]
  split
  · rename_i hnone
    rw [h] at hnone
    cases hnone
  · rename_i i' j' hsome
    rw [h] at hsome
    cases hsome
    rfl

private def LoopSpec {n : ℕ} (P : Profile n) (cs out : List (RepCluster n)) : Prop :=
  ValidClusterPartition out ∧
    (∀ i j : Fin out.length, i ≠ j →
      Disjoint (clusterTopChoices P out[i.val]) (clusterTopChoices P out[j.val])) ∧
    (∀ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (Mopt : Matching n),
      ConsistentMetric P d →
      (∀ k : Fin cs.length, SatisfiesClusterInv d Mopt cs[k.val]) →
      ∀ k : Fin out.length, SatisfiesClusterInv d Mopt out[k.val])

private theorem repMatchLoop_spec_aux {n : ℕ} (P : Profile n) :
    ∀ (m : ℕ) (cs : List (RepCluster n)), cs.length ≤ m →
      ValidClusterPartition cs → LoopSpec P cs (repMatchLoop P cs) := by
  intro m
  induction m with
  | zero =>
    intro cs hlen hval
    have hnone : findOverlapPair P cs = none := by
      classical
      unfold findOverlapPair
      split_ifs with hex
      · rcases hex with ⟨i, _⟩
        exact absurd i.isLt (by omega)
      · rfl
    rw [repMatchLoop_eq_none P cs hnone]
    exact ⟨hval, findOverlapPair_none_spec P cs hnone, fun _ _ _ hinv ↦ hinv⟩
  | succ m ih =>
    intro cs hlen hval
    cases h : findOverlapPair P cs with
    | none =>
      rw [repMatchLoop_eq_none P cs h]
      exact ⟨hval, findOverlapPair_none_spec P cs h, fun _ _ _ hinv ↦ hinv⟩
    | some p =>
      rcases p with ⟨i, j⟩
      have hspec := findOverlapPair_some_spec P cs h
      have hlt : (mergeAt cs i j).length < cs.length := length_mergeAt_lt cs hspec.1
      rw [repMatchLoop_eq_some P cs h]
      have hval' := validClusterPartition_mergeAt hval hspec.1
      have hrec := ih (mergeAt cs i j) (by omega) hval'
      exact ⟨hrec.1, hrec.2.1, fun d Mopt hcon hinv ↦
        hrec.2.2 d Mopt hcon (satisfiesClusterInv_mergeAt hcon hval hinv hspec.1 hspec.2)⟩

/-- The final clusters produced by `RepMatch` form a valid partition with pairwise disjoint
representative top choices and preserve `SatisfiesClusterInv`. -/
theorem repMatchClusters_spec {n : ℕ} (P : Profile n) :
    ValidClusterPartition (repMatchClusters P) ∧
      (∀ i j : Fin (repMatchClusters P).length, i ≠ j →
        Disjoint (clusterTopChoices P (repMatchClusters P)[i.val])
          (clusterTopChoices P (repMatchClusters P)[j.val])) ∧
      (∀ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (Mopt : Matching n),
        ConsistentMetric P d →
        ∀ k : Fin (repMatchClusters P).length,
          SatisfiesClusterInv d Mopt (repMatchClusters P)[k.val]) := by
  have h := repMatchLoop_spec_aux P (initClusters n).length (initClusters n) le_rfl
    (validClusterPartition_init n)
  exact ⟨h.1, h.2.1, fun d Mopt hcon ↦ h.2.2 d Mopt hcon (satisfiesClusterInv_init d Mopt)⟩

/-- For each cluster `c` in `repMatchClusters P`, pick a bijection from `c.members` to
`clusterTopChoices P c`. -/
private noncomputable def clusterBijection {n : ℕ} (P : Profile n) (c : RepCluster n) :
    {a : Fin n // a ∈ c.members} ≃ {b : Fin n // b ∈ clusterTopChoices P c} := by
  have hle : c.members.card ≤ n := by
    calc c.members.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hcard : Fintype.card {a : Fin n // a ∈ c.members} =
      Fintype.card {b : Fin n // b ∈ clusterTopChoices P c} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact (card_topChoices P c.rep hle).symm
  exact Fintype.equivOfCardEq hcard

/-- The cluster index containing agent `a` in `repMatchClusters P`. -/
private noncomputable def repMatchOwner {n : ℕ} (P : Profile n) (a : Fin n) :
    Fin (repMatchClusters P).length :=
  ((repMatchClusters_spec P).1.2.2.1 a).choose

private theorem mem_repMatchOwner {n : ℕ} (P : Profile n) (a : Fin n) :
    a ∈ (repMatchClusters P)[(repMatchOwner P a).val].members :=
  ((repMatchClusters_spec P).1.2.2.1 a).choose_spec

private theorem repMatchOwner_eq_of_mem {n : ℕ} (P : Profile n) {a : Fin n}
    {i : Fin (repMatchClusters P).length} (ha : a ∈ (repMatchClusters P)[i.val].members) :
    repMatchOwner P a = i := by
  by_contra hne
  have hdisj := (repMatchClusters_spec P).1.2.1 (repMatchOwner P a) i hne
  exact Finset.disjoint_left.1 hdisj (mem_repMatchOwner P a) ha

private noncomputable def repMatchFun {n : ℕ} (P : Profile n) (a : Fin n) : Fin n :=
  (clusterBijection P (repMatchClusters P)[(repMatchOwner P a).val]
    ⟨a, mem_repMatchOwner P a⟩).val

private theorem repMatchFun_mem_topChoices {n : ℕ} (P : Profile n) (a : Fin n) :
    repMatchFun P a ∈ clusterTopChoices P (repMatchClusters P)[(repMatchOwner P a).val] :=
  (clusterBijection P (repMatchClusters P)[(repMatchOwner P a).val]
    ⟨a, mem_repMatchOwner P a⟩).property

private theorem repMatchFun_eq_of_owner {n : ℕ} (P : Profile n) (a : Fin n)
    (i : Fin (repMatchClusters P).length) (h : repMatchOwner P a = i)
    (ha : a ∈ (repMatchClusters P)[i.val].members) :
    repMatchFun P a = (clusterBijection P (repMatchClusters P)[i.val] ⟨a, ha⟩).val := by
  cases h
  rfl

private theorem repMatchFun_injective {n : ℕ} (P : Profile n) :
    Function.Injective (repMatchFun P) := by
  intro a₁ a₂ heq
  have howner : repMatchOwner P a₁ = repMatchOwner P a₂ := by
    by_contra hne
    have hdisj := (repMatchClusters_spec P).2.1 (repMatchOwner P a₁) (repMatchOwner P a₂) hne
    have h1 := repMatchFun_mem_topChoices P a₁
    have h2 := repMatchFun_mem_topChoices P a₂
    rw [heq] at h1
    exact Finset.disjoint_left.1 hdisj h1 h2
  have hmem₁ : a₁ ∈ (repMatchClusters P)[(repMatchOwner P a₂).val].members := by
    simpa only [howner] using mem_repMatchOwner P a₁
  have hmem₂ : a₂ ∈ (repMatchClusters P)[(repMatchOwner P a₂).val].members :=
    mem_repMatchOwner P a₂
  have h1 := repMatchFun_eq_of_owner P a₁ (repMatchOwner P a₂) howner hmem₁
  have h2 := repMatchFun_eq_of_owner P a₂ (repMatchOwner P a₂) rfl hmem₂
  have hsub : clusterBijection P (repMatchClusters P)[(repMatchOwner P a₂).val] ⟨a₁, hmem₁⟩ =
      clusterBijection P (repMatchClusters P)[(repMatchOwner P a₂).val] ⟨a₂, hmem₂⟩ := by
    apply Subtype.ext
    rw [← h1, ← h2, heq]
  have hinj := (clusterBijection P (repMatchClusters P)[(repMatchOwner P a₂).val]).injective hsub
  exact congrArg Subtype.val hinj

/-- The deterministic `RepMatch` matching mechanism (Algorithm 1, `def:alg1`,
`main.tex:292-301`). -/
noncomputable def repMatch {n : ℕ} : DetMechanism n :=
  fun P ↦ Equiv.ofBijective (repMatchFun P)
    (Finite.injective_iff_bijective.1 (repMatchFun_injective P))

private theorem repMatch_mem_topChoices {n : ℕ} (P : Profile n) (a : Fin n) :
    repMatch P a ∈ clusterTopChoices P (repMatchClusters P)[(repMatchOwner P a).val] :=
  repMatchFun_mem_topChoices P a

private theorem sum_clusters_eq_sum_univ {n : ℕ} (P : Profile n) (f : Fin n → ℝ) :
    ∑ i : Fin (repMatchClusters P).length,
        ∑ a ∈ (repMatchClusters P)[i.val].members, f a =
      ∑ a : Fin n, f a := by
  classical
  let cs := repMatchClusters P
  have hpart : (Finset.univ : Finset (Fin cs.length)).biUnion (fun i ↦ cs[i.val].members) =
      Finset.univ := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨repMatchOwner P a, mem_repMatchOwner P a⟩
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length))
      (fun i : Fin cs.length ↦ cs[i.val].members) := by
    intro i _ j _ hij
    exact (repMatchClusters_spec P).1.2.1 i j hij
  rw [← Finset.sum_biUnion hdisj, hpart]

/-- `RepMatch` guarantees distortion at most `2 n²` on every consistent pseudometric
(Section 3, `main.tex:273-321`). -/
theorem repMatch_distortion_bound {n : ℕ} (P : Profile n)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (hcon : ConsistentMetric P d) :
    matchingCost d (repMatch P) ≤ 2 * (n : ℝ) ^ 2 * optCost d := by
  obtain ⟨Mopt, hMopt⟩ := exists_optMatching d
  rw [← hMopt]
  let cs := repMatchClusters P
  have hspec := repMatchClusters_spec P
  have hinv := hspec.2.2 d Mopt hcon
  have hpow := hspec.1.2.2.2
  rw [matchingCost_eq, ← sum_clusters_eq_sum_univ P]
  have hcluster : ∀ i : Fin cs.length,
      ∑ a ∈ cs[i.val].members, abDist d a (repMatch P a) ≤
        2 * (n : ℝ) ^ 2 * ∑ k ∈ cs[i.val].members, abDist d k (Mopt k) := by
    intro i
    let S : ℝ := ∑ k ∈ cs[i.val].members, abDist d k (Mopt k)
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abDist_nonneg d k (Mopt k)
    have hterm : ∀ a ∈ cs[i.val].members,
        abDist d a (repMatch P a) ≤ 2 * (2 : ℝ) ^ cs[i.val].level * S := by
      intro a ha
      have howner : repMatchOwner P a = i := repMatchOwner_eq_of_mem P ha
      have htop : repMatch P a ∈ clusterTopChoices P cs[i.val] := by
        have hm := repMatch_mem_topChoices P a
        simpa only [cs, howner] using hm
      have h1 : @dist _ d.toDist (.inl a) (.inl cs[i.val].rep) ≤
          (2 : ℝ) ^ cs[i.val].level * S := by
        have hi := hinv i a ha
        have hd0 : 0 ≤ abDist d a (Mopt a) := abDist_nonneg d a (Mopt a)
        linarith
      have h2 : abDist d cs[i.val].rep (repMatch P a) ≤ (2 : ℝ) ^ cs[i.val].level * S :=
        dist_rep_topChoice_le hcon (hinv i) htop
      have htri : abDist d a (repMatch P a) ≤
          @dist _ d.toDist (.inl a) (.inl cs[i.val].rep) +
            abDist d cs[i.val].rep (repMatch P a) := by
        rw [abDist_eq, abDist_eq]
        exact @dist_triangle _ d (.inl a) (.inl cs[i.val].rep) (.inr (repMatch P a))
      linarith
    have hsum1 : ∑ a ∈ cs[i.val].members, abDist d a (repMatch P a) ≤
        (cs[i.val].members.card : ℝ) * (2 * (2 : ℝ) ^ cs[i.val].level * S) := by
      calc
        ∑ a ∈ cs[i.val].members, abDist d a (repMatch P a)
            ≤ ∑ _a ∈ cs[i.val].members, (2 * (2 : ℝ) ^ cs[i.val].level * S) :=
              Finset.sum_le_sum hterm
        _ = (cs[i.val].members.card : ℝ) * (2 * (2 : ℝ) ^ cs[i.val].level * S) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hpowR : (2 : ℝ) ^ cs[i.val].level ≤ (cs[i.val].members.card : ℝ) := by
      exact_mod_cast hpow i
    have hcard_le_n : (cs[i.val].members.card : ℝ) ≤ (n : ℝ) := by
      have : cs[i.val].members.card ≤ n := by
        calc cs[i.val].members.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      exact_mod_cast this
    have hcard_nonneg : (0 : ℝ) ≤ (cs[i.val].members.card : ℝ) := Nat.cast_nonneg _
    have hsq : (cs[i.val].members.card : ℝ) * (2 : ℝ) ^ cs[i.val].level ≤ (n : ℝ) ^ 2 := by
      calc
        (cs[i.val].members.card : ℝ) * (2 : ℝ) ^ cs[i.val].level
            ≤ (cs[i.val].members.card : ℝ) * (cs[i.val].members.card : ℝ) :=
              mul_le_mul_of_nonneg_left hpowR hcard_nonneg
        _ ≤ (n : ℝ) * (n : ℝ) :=
              mul_le_mul hcard_le_n hcard_le_n hcard_nonneg (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
    calc
      ∑ a ∈ cs[i.val].members, abDist d a (repMatch P a)
          ≤ (cs[i.val].members.card : ℝ) * (2 * (2 : ℝ) ^ cs[i.val].level * S) := hsum1
      _ = 2 * ((cs[i.val].members.card : ℝ) * (2 : ℝ) ^ cs[i.val].level) * S := by ring
      _ ≤ 2 * (n : ℝ) ^ 2 * S := by
            have := mul_le_mul_of_nonneg_right hsq hS
            linarith
  calc
    ∑ i : Fin cs.length, ∑ a ∈ cs[i.val].members, abDist d a (repMatch P a)
        ≤ ∑ i : Fin cs.length,
            2 * (n : ℝ) ^ 2 * ∑ k ∈ cs[i.val].members, abDist d k (Mopt k) :=
          Finset.sum_le_sum fun i _ ↦ hcluster i
    _ = 2 * (n : ℝ) ^ 2 *
          ∑ i : Fin cs.length, ∑ k ∈ cs[i.val].members, abDist d k (Mopt k) := by
          rw [← Finset.mul_sum]
    _ = 2 * (n : ℝ) ^ 2 * matchingCost d Mopt := by
          rw [sum_clusters_eq_sum_univ P (fun k ↦ abDist d k (Mopt k)), matchingCost_eq]

/-- Theorem in Section 3 (`main.tex:273-275`): there exists a deterministic matching mechanism
guaranteeing distortion `O(n²)` (with explicit constant `2`). -/
theorem exists_detMechanism_quad_distortion :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), ∃ mech : DetMechanism n,
      ∀ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
        ConsistentMetric P d → matchingCost d (mech P) ≤ C * (n : ℝ) ^ 2 * optCost d :=
  ⟨2, by norm_num, fun _ ↦ ⟨repMatch, fun P d hcon ↦ repMatch_distortion_bound P d hcon⟩⟩

end Papers.arxiv_2305_12119

end
