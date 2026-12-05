module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs,
   "Resource Augmentation Analysis of the Greedy Algorithm for the Online Transportation
   Problem", arXiv:2307.08832, https://arxiv.org/abs/2307.08832. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08832.ResponseTree

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound Analysis of `GREEDY_k` for the Online Transportation Problem

This module formalizes Section 2.2 (Lemmas `lm:edge-bound`, `lm:ld-bound`, `lm:recursive-formula`,
`lm:bounded-tree` / `lemma 5`, `lm:ai=1 case`) and the main upper bound Theorem 1.1
(`thm:comp. general k`) of Arndt, Ascher, and Pruhs (`arXiv:2307.08832`).

## Main results

* `Papers.arxiv_2307_08832.ResponseTree.online_edge_le_leafDistAt`: Lemma `lm:edge-bound`,
  showing `d(s_{σ(j)}, r_j) ≤ ld(r_j)` for every request `r_j` in a valid response tree `T`.
* `Papers.arxiv_2307_08832.ResponseTree.leafDistAt_le_weightedTreeCostAt`: Lemma `lm:ld-bound`,
  showing `ld(r_j) ≤ W(r_j)` for every request `r_j` in a valid response tree `T`.
* `Papers.arxiv_2307_08832.ResponseTree.weightedTreeCost_eq_level_sum`: Lemma
  `lm:recursive-formula`, expanding `W(r_i)` as
  `∑_{ℓ=1}^h (2/k)^{ℓ-1} ∑_{(r_j, s_j) ∈ D_ℓ} d(r_j, s_j)`.
* `Papers.arxiv_2307_08832.ResponseTree.onCost_le_optCost`: Lemma `lm:bounded-tree` (`lemma 5`),
  showing `ON(T) ≤ (1 + 2 / (k - 2)) * OPT(T)` for every valid response tree `T` when `k ≥ 3`.
* `Papers.arxiv_2307_08832.greedy_competitive_unitCap`: Lemma `lm:ai=1 case`, establishing the
  `(1 + 2 / (k - 2))`-competitiveness bound under unit offline capacities `a_j = 1`.
* `Papers.arxiv_2307_08832.greedy_competitive_ratio`: Theorem 1.1 (`thm:comp. general k`),
  proving `GREEDY_k(I) ≤ (1 + 2 / (k - 2)) * OPT(I)` for all feasible instances `I` and `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2307_08832

section TreeAnalysis

variable {M : Type*} [PseudoMetricSpace M] {k : ℕ}

namespace ResponseTree

/-- Lemma `lm:edge-bound` at the root of a valid response tree: if `σ` is `k`-augmented greedy
for unit-capacity server sites, then `d(s_{σ(T.root)}, T.root) ≤ ld(T.root)`. -/
theorem online_edge_le_leafDist (hk : 0 < k) (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1)
    {τ σ : Fin I.numRequests → Fin I.numServers}
    (hσ : I.IsGreedyAssignment k σ)
    {T : ResponseTree k I.numRequests} (hT : T.IsValid τ σ) :
    dist (I.serverLoc (σ T.root)) (I.reqLoc T.root) ≤ T.leafDist hk I τ := by
  obtain ⟨path, hpath⟩ := T.exists_leafPath_length_eq hk I τ
  have hleaf : path.targetLeaf ∈ T.leafRequests := path.targetLeaf_mem
  have hunfull : loadBefore σ (τ path.targetLeaf) T.root < k :=
    (T.isValid_iff.mp hT).2.2 T.root T.root_mem_requests path.targetLeaf hleaf
  have hgreedy :
      dist (I.serverLoc (σ T.root)) (I.reqLoc T.root) ≤
        dist (I.serverLoc (τ path.targetLeaf)) (I.reqLoc T.root) := by
    refine ((I.isGreedyAssignment_iff k σ).mp hσ).2 T.root (τ path.targetLeaf) ?_
    simpa [hcap] using hunfull
  have htri : dist (I.reqLoc T.root) (I.serverLoc (τ path.targetLeaf)) ≤ path.length I τ :=
    path.metric_dist_le I τ
  rw [dist_comm] at htri
  linarith

/-- Lemma `lm:edge-bound`: for every request `r_j` in a valid response tree `T`,
`d(s_{σ(j)}, r_j) ≤ ld(r_j)`. -/
theorem online_edge_le_leafDistAt (hk : 0 < k) (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1)
    {τ σ : Fin I.numRequests → Fin I.numServers}
    (hσ : I.IsGreedyAssignment k σ)
    {T : ResponseTree k I.numRequests} (hT : T.IsValid τ σ)
    {r : Fin I.numRequests} (hr : r ∈ T.requests) :
    dist (I.serverLoc (σ r)) (I.reqLoc r) ≤ T.leafDistAt hk I τ r hr := by
  have hsub := online_edge_le_leafDist hk I hcap hσ (hT.subtreeAt hr)
  rw [T.leafDistAt_eq_subtreeAt hk I τ hr]
  simpa [T.subtreeAt_root hr] using hsub

/-- Lemma `lm:ld-bound` at the root of a valid response tree: `ld(T.root) ≤ W(T.root)`. -/
theorem leafDist_le_weightedTreeCost (hk : 0 < k) (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1)
    {τ σ : Fin I.numRequests → Fin I.numServers}
    (hσ : I.IsGreedyAssignment k σ) :
    ∀ {T : ResponseTree k I.numRequests}, T.IsValid τ σ →
      T.leafDist hk I τ ≤ T.weightedTreeCost I τ
  | .leaf r, _ => by
      rw [leafDist_leaf, weightedTreeCost_leaf]
  | .branch r ch, hT => by
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
      have hparAll := (hasValidParentEdges_branch r ch).mp ((isValid_iff _).mp hT).2.1
      -- Step 1: bound each child term `d(s_{τ(r)}, r_{b_p}) + ld(r_{b_p}) ≤ 2 * W(r_{b_p})`.
      have hterm : ∀ p : Fin k,
          dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ ≤
            2 * (ch p).weightedTreeCost I τ := by
        intro p
        have hchild_valid : (ch p).IsValid τ σ := hT.child p
        have hpar : σ (ch p).root = τ r := (hparAll p).1
        have hedge :
            dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) ≤ (ch p).leafDist hk I τ := by
          rw [← hpar]
          exact online_edge_le_leafDist hk I hcap hσ hchild_valid
        have hih : (ch p).leafDist hk I τ ≤ (ch p).weightedTreeCost I τ :=
          leafDist_le_weightedTreeCost hk I hcap hσ hchild_valid
        linarith
      -- Step 2: minimum is at most the average over the `k` children.
      have hinf_le_avg :
          Finset.univ.inf' hne
              (fun p : Fin k ↦
                dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ) ≤
            (2 / (k : ℝ)) * ∑ p : Fin k, (ch p).weightedTreeCost I τ := by
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hmul :
            (k : ℝ) *
              Finset.univ.inf' hne
                (fun p : Fin k ↦
                  dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ) ≤
              ∑ p : Fin k, (2 * (ch p).weightedTreeCost I τ) := by
          calc
            (k : ℝ) *
                Finset.univ.inf' hne
                  (fun p : Fin k ↦
                    dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ)
                = ∑ _p : Fin k,
                    Finset.univ.inf' hne
                      (fun p : Fin k ↦
                        dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) +
                          (ch p).leafDist hk I τ) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ p : Fin k,
                  (dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ) :=
                Finset.sum_le_sum fun p _ ↦ Finset.inf'_le _ (Finset.mem_univ p)
            _ ≤ ∑ p : Fin k, (2 * (ch p).weightedTreeCost I τ) :=
                Finset.sum_le_sum fun p _ ↦ hterm p
        rw [← Finset.mul_sum] at hmul
        have hdiv :
            Finset.univ.inf' hne
                (fun p : Fin k ↦
                  dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ) ≤
              (2 * ∑ p : Fin k, (ch p).weightedTreeCost I τ) / (k : ℝ) :=
          (le_div_iff₀' hkpos).mpr hmul
        simpa [div_mul_eq_mul_div] using hdiv
      rw [leafDist_branch, weightedTreeCost_branch]
      linarith

/-- Lemma `lm:ld-bound`: for every request `r_j` in a valid response tree `T`,
`ld(r_j) ≤ W(r_j)`. -/
theorem leafDistAt_le_weightedTreeCostAt (hk : 0 < k) (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1)
    {τ σ : Fin I.numRequests → Fin I.numServers}
    (hσ : I.IsGreedyAssignment k σ)
    {T : ResponseTree k I.numRequests} (hT : T.IsValid τ σ)
    {r : Fin I.numRequests} (hr : r ∈ T.requests) :
    T.leafDistAt hk I τ r hr ≤ T.weightedTreeCostAt I τ r hr := by
  rw [T.leafDistAt_eq_subtreeAt hk I τ hr, T.weightedTreeCostAt_eq_subtreeAt I τ hr]
  exact leafDist_le_weightedTreeCost hk I hcap hσ (hT.subtreeAt hr)

/-- Generalized level expansion of `weightedTreeCost` up to any bound `H ≥ T.height`. -/
private theorem weightedTreeCost_eq_level_sum_of_ge (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) :
    ∀ {T : ResponseTree k I.numRequests}, T.requestList.Nodup →
      ∀ {H : ℕ}, T.height ≤ H →
        T.weightedTreeCost I τ =
          ∑ ℓ ∈ Finset.Icc 1 H, (2 / (k : ℝ)) ^ (ℓ - 1) *
            ∑ j ∈ T.levelRequests ℓ, dist (I.reqLoc j) (I.serverLoc (τ j))
  | .leaf r, _, H, hH => by
      have h1H : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, by simpa using hH⟩
      rw [Finset.sum_eq_single 1]
      · simp
      · intro ℓ hℓ hne
        rcases ℓ with _ | _ | ℓ
        · simp at hℓ
        · exact absurd rfl hne
        · simp
      · intro hnot
        exact absurd h1H hnot
  | .branch r ch, hnd, H, hH => by
      have hdec := branch_nodup_decomp hnd
      have h1H : 1 ≤ H := le_trans (one_le_height _) hH
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, (Nat.sub_add_cancel h1H).symm⟩
      have hch_le : ∀ p : Fin k, (ch p).height ≤ H' := by
        intro p
        have hlt := height_lt_branch r ch p
        omega
      -- Split `Icc 1 (H' + 1)` into `{1}` and `Icc 2 (H' + 1)`.
      have hsplit : Finset.Icc 1 (H' + 1) = insert 1 (Finset.Icc 2 (H' + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1not : (1 : ℕ) ∉ Finset.Icc 2 (H' + 1) := by simp
      rw [hsplit, Finset.sum_insert h1not]
      simp only [Nat.sub_self, pow_zero, one_mul, levelRequests_one, root_branch,
        Finset.sum_singleton]
      -- Reindex `ℓ ∈ Icc 2 (H' + 1)` as `m + 1` for `m ∈ Icc 1 H'`.
      have hreindex :
          ∑ ℓ ∈ Finset.Icc 2 (H' + 1), (2 / (k : ℝ)) ^ (ℓ - 1) *
              ∑ j ∈ (branch r ch).levelRequests ℓ, dist (I.reqLoc j) (I.serverLoc (τ j)) =
            ∑ m ∈ Finset.Icc 1 H', (2 / (k : ℝ)) ^ m *
              ∑ j ∈ (branch r ch).levelRequests (m + 1), dist (I.reqLoc j) (I.serverLoc (τ j)) := by
        refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
        · intro ℓ hℓ
          simp only [Finset.mem_Icc] at hℓ ⊢
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_Icc] at ha hb
          omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro ℓ hℓ
          simp only [Finset.mem_Icc] at hℓ
          have hsub : ℓ - 1 + 1 = ℓ := by omega
          rw [hsub]
      rw [hreindex]
      -- Apply the induction hypothesis to each child `ch p` with bound `H'`.
      have hih : ∀ p : Fin k,
          (ch p).weightedTreeCost I τ =
            ∑ m ∈ Finset.Icc 1 H', (2 / (k : ℝ)) ^ (m - 1) *
              ∑ j ∈ (ch p).levelRequests m, dist (I.reqLoc j) (I.serverLoc (τ j)) :=
        fun p ↦ weightedTreeCost_eq_level_sum_of_ge I τ (hdec.2.1 p) (hch_le p)
      -- Expand `(branch r ch).levelRequests (m + 1)` as a disjoint biUnion over `p : Fin k`.
      have hlevel_sum : ∀ m ∈ Finset.Icc 1 H',
          ∑ j ∈ (branch r ch).levelRequests (m + 1), dist (I.reqLoc j) (I.serverLoc (τ j)) =
            ∑ p : Fin k, ∑ j ∈ (ch p).levelRequests m, dist (I.reqLoc j) (I.serverLoc (τ j)) := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm.1).symm⟩
        rw [levelRequests_branch_add_two]
        refine Finset.sum_biUnion ?_
        intro p₁ _ p₂ _ hne
        exact (hdec.2.2 p₁ p₂ hne).mono
          (levelRequests_subset_requests (ch p₁) (m' + 1))
          (levelRequests_subset_requests (ch p₂) (m' + 1))
      calc
        (branch r ch).weightedTreeCost I τ
            = dist (I.reqLoc r) (I.serverLoc (τ r)) +
                (2 / (k : ℝ)) * ∑ p : Fin k, (ch p).weightedTreeCost I τ :=
              weightedTreeCost_branch I τ r ch
        _ = dist (I.reqLoc r) (I.serverLoc (τ r)) +
              (2 / (k : ℝ)) * ∑ p : Fin k,
                ∑ m ∈ Finset.Icc 1 H', (2 / (k : ℝ)) ^ (m - 1) *
                  ∑ j ∈ (ch p).levelRequests m, dist (I.reqLoc j) (I.serverLoc (τ j)) := by
              congr 2
              exact Finset.sum_congr rfl fun p _ ↦ hih p
        _ = dist (I.reqLoc r) (I.serverLoc (τ r)) +
              (2 / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 H',
                ∑ p : Fin k, (2 / (k : ℝ)) ^ (m - 1) *
                  ∑ j ∈ (ch p).levelRequests m, dist (I.reqLoc j) (I.serverLoc (τ j)) := by
              rw [Finset.sum_comm]
        _ = dist (I.reqLoc r) (I.serverLoc (τ r)) +
              ∑ m ∈ Finset.Icc 1 H', (2 / (k : ℝ)) ^ m *
                ∑ j ∈ (branch r ch).levelRequests (m + 1),
                  dist (I.reqLoc j) (I.serverLoc (τ j)) := by
              rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [← Finset.mul_sum, ← hlevel_sum m hm]
              simp only [Finset.mem_Icc] at hm
              have hpow : (2 / (k : ℝ)) * (2 / (k : ℝ)) ^ (m - 1) = (2 / (k : ℝ)) ^ m := by
                rw [← pow_succ', Nat.sub_add_cancel hm.1]
              rw [← mul_assoc, hpow]

/-- Lemma `lm:recursive-formula`: for a response tree `T` rooted at `r_i` of height `h` with
`D_ℓ = T.levelRequests ℓ`,
`W(r_i) = ∑_{ℓ=1}^h (2 / k)^{ℓ - 1} ∑_{(r_j, s_j) ∈ D_ℓ} d(r_j, s_j)`. -/
theorem weightedTreeCost_eq_level_sum (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers)
    {T : ResponseTree k I.numRequests} (hnd : T.requestList.Nodup) :
    T.weightedTreeCost I τ =
      ∑ ℓ ∈ Finset.Icc 1 T.height, (2 / (k : ℝ)) ^ (ℓ - 1) *
        ∑ j ∈ T.levelRequests ℓ, dist (I.reqLoc j) (I.serverLoc (τ j)) :=
  weightedTreeCost_eq_level_sum_of_ge I τ hnd le_rfl

/-- Number of adversary edges on the path from `T.root` to `s_{τ(j)}` (1-indexed depth of `j`
in `T`). -/
private def depthOf {n : ℕ} : ResponseTree k n → Fin n → ℕ
  | .leaf _, _ => 1
  | .branch r ch, j =>
      if j = r then 1
      else 1 + ∑ p : Fin k, if j ∈ (ch p).requests then depthOf (ch p) j else 0

private theorem depthOf_eq_of_mem_level {n : ℕ} :
    ∀ {T : ResponseTree k n}, T.requestList.Nodup →
      ∀ {ℓ : ℕ} {j : Fin n}, j ∈ T.levelRequests ℓ → T.depthOf j = ℓ
  | .leaf r, _, ℓ, j, hj => by
      rcases ℓ with _ | _ | ℓ
      · simp at hj
      · rfl
      · simp at hj
  | .branch r ch, hnd, ℓ, j, hj => by
      have hdec := branch_nodup_decomp hnd
      rcases ℓ with _ | _ | ℓ
      · simp at hj
      · change j ∈ (branch r ch).levelRequests 1 at hj
        simp only [levelRequests_one, root_branch, Finset.mem_singleton] at hj
        simp [depthOf, hj]
      · rw [levelRequests_branch_add_two] at hj
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hj
        rcases hj with ⟨p₀, hp₀⟩
        have hj_in : j ∈ (ch p₀).requests := levelRequests_subset_requests (ch p₀) (ℓ + 1) hp₀
        have hj_ne : j ≠ r := fun heq ↦ hdec.1 p₀ (heq ▸ hj_in)
        have hih := depthOf_eq_of_mem_level (hdec.2.1 p₀) hp₀
        simp only [depthOf, hj_ne, ite_false]
        rw [Finset.sum_eq_single p₀]
        · simp [hj_in, hih, add_comm]
        · intro p _ hpne
          have hnot : j ∉ (ch p).requests :=
            Finset.disjoint_left.mp (hdec.2.2 p₀ p hpne.symm) hj_in
          simp [hnot]
        · intro hnot
          exact absurd (Finset.mem_univ p₀) hnot

private theorem weightedTreeCost_eq_depth_sum (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers)
    {T : ResponseTree k I.numRequests} (hnd : T.requestList.Nodup) :
    T.weightedTreeCost I τ =
      ∑ j ∈ T.requests, (2 / (k : ℝ)) ^ (T.depthOf j - 1) *
        dist (I.reqLoc j) (I.serverLoc (τ j)) := by
  rw [weightedTreeCost_eq_level_sum I τ hnd]
  have hcov := T.biUnion_levelRequests
  rw [← hcov, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [depthOf_eq_of_mem_level hnd hj]
  · intro ℓ₁ _ ℓ₂ _ hne
    exact T.levelRequests_disjoint hnd hne

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_sum_map_finRange {k : ℕ} (f : Fin k → ℝ) :
    ((List.finRange k).map f).sum = ∑ p : Fin k, f p := by
  rw [← List.sum_toFinset _ (List.nodup_finRange k)]
  congr 1
  ext p
  simp

private theorem sum_subtrees_weightedTreeCost (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) :
    ∀ {T : ResponseTree k I.numRequests}, T.requestList.Nodup →
      (T.subtrees.map fun S ↦ S.weightedTreeCost I τ).sum =
        ∑ j ∈ T.requests,
          (∑ b ∈ Finset.range (T.depthOf j), (2 / (k : ℝ)) ^ b) *
            dist (I.reqLoc j) (I.serverLoc (τ j))
  | .leaf r, _ => by
      simp [depthOf]
  | .branch r ch, hnd => by
      have hdec := branch_nodup_decomp hnd
      have hflat :
          (((List.finRange k).flatMap fun p ↦ (ch p).subtrees).map
              fun S ↦ S.weightedTreeCost I τ).sum =
            ∑ p : Fin k, ((ch p).subtrees.map fun S ↦ S.weightedTreeCost I τ).sum := by
        rw [List.map_flatMap, list_sum_flatMap, list_sum_map_finRange]
      have hih : ∀ p : Fin k,
          ((ch p).subtrees.map fun S ↦ S.weightedTreeCost I τ).sum =
            ∑ j ∈ (ch p).requests,
              (∑ b ∈ Finset.range ((ch p).depthOf j), (2 / (k : ℝ)) ^ b) *
                dist (I.reqLoc j) (I.serverLoc (τ j)) :=
        fun p ↦ sum_subtrees_weightedTreeCost I τ (hdec.2.1 p)
      have hdisj_biUnion :
          ∑ j ∈ Finset.univ.biUnion (fun p : Fin k ↦ (ch p).requests),
              (∑ b ∈ Finset.range ((branch r ch).depthOf j), (2 / (k : ℝ)) ^ b) *
                dist (I.reqLoc j) (I.serverLoc (τ j)) =
            ∑ p : Fin k, ∑ j ∈ (ch p).requests,
              (∑ b ∈ Finset.range ((branch r ch).depthOf j), (2 / (k : ℝ)) ^ b) *
                dist (I.reqLoc j) (I.serverLoc (τ j)) :=
        Finset.sum_biUnion fun p₁ _ p₂ _ hne ↦ hdec.2.2 p₁ p₂ hne
      have hr_not_biUnion : r ∉ Finset.univ.biUnion (fun p : Fin k ↦ (ch p).requests) := by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
        exact hdec.1
      have hdepth_child : ∀ (p : Fin k) (j : Fin I.numRequests), j ∈ (ch p).requests →
          (branch r ch).depthOf j = (ch p).depthOf j + 1 := by
        intro p j hj
        have hne : j ≠ r := fun heq ↦ hdec.1 p (heq ▸ hj)
        simp only [depthOf, hne, ite_false]
        rw [Finset.sum_eq_single p]
        · simp [hj, add_comm]
        · intro q _ hqp
          have hnot : j ∉ (ch q).requests :=
            Finset.disjoint_left.mp (hdec.2.2 p q hqp.symm) hj
          simp [hnot]
        · intro hnot
          exact absurd (Finset.mem_univ p) hnot
      rw [subtrees_branch]
      simp only [List.map_cons, List.sum_cons]
      rw [hflat, weightedTreeCost_eq_depth_sum I τ hnd]
      simp_rw [hih]
      rw [requests_branch, Finset.sum_insert hr_not_biUnion, Finset.sum_insert hr_not_biUnion]
      rw [Finset.sum_biUnion fun p₁ _ p₂ _ hne ↦ hdec.2.2 p₁ p₂ hne]
      rw [hdisj_biUnion]
      have hroot_term :
          (2 / (k : ℝ)) ^ ((branch r ch).depthOf r - 1) * dist (I.reqLoc r) (I.serverLoc (τ r)) =
            (∑ b ∈ Finset.range ((branch r ch).depthOf r), (2 / (k : ℝ)) ^ b) *
              dist (I.reqLoc r) (I.serverLoc (τ r)) := by
        simp [depthOf]
      rw [hroot_term, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hdepth_child p j hj, Finset.sum_range_succ, Nat.add_sub_cancel]
      ring

private theorem sum_subtrees_onEdge (I : TransportationInstance M)
    (σ : Fin I.numRequests → Fin I.numServers) :
    ∀ {T : ResponseTree k I.numRequests}, T.requestList.Nodup →
      (T.subtrees.map fun S ↦ dist (I.serverLoc (σ S.root)) (I.reqLoc S.root)).sum =
        T.onCost I σ
  | .leaf r, _ => by
      rw [onCost_eq_sum]
      simp
  | .branch r ch, hnd => by
      have hdec := branch_nodup_decomp hnd
      have hr_not_biUnion : r ∉ Finset.univ.biUnion (fun p : Fin k ↦ (ch p).requests) := by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
        exact hdec.1
      rw [subtrees_branch, onCost_eq_sum, requests_branch, Finset.sum_insert hr_not_biUnion]
      rw [Finset.sum_biUnion fun p₁ _ p₂ _ hne ↦ hdec.2.2 p₁ p₂ hne]
      simp only [List.map_cons, List.sum_cons, root_branch]
      congr 1
      rw [List.map_flatMap, list_sum_flatMap, list_sum_map_finRange]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sum_subtrees_onEdge I σ (hdec.2.1 p), onCost_eq_sum]

/-- Geometric series bound: for `k ≥ 3` and any `d : ℕ`,
`∑_{b=0}^{d-1} (2 / k)^b ≤ 1 + 2 / (k - 2)`. -/
private theorem geom_sum_two_div_le {k : ℕ} (hk : 3 ≤ k) (d : ℕ) :
    ∑ b ∈ Finset.range d, (2 / (k : ℝ)) ^ b ≤ 1 + 2 / ((k : ℝ) - 2) := by
  have hk_gt : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hq_nonneg : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
  have hq_lt : (2 / (k : ℝ)) < 1 := (div_lt_one hk_pos).mpr hk_gt
  have hq_ne : (2 / (k : ℝ)) ≠ 1 := ne_of_lt hq_lt
  rw [geom_sum_eq hq_ne]
  have hpow_nonneg : (0 : ℝ) ≤ (2 / (k : ℝ)) ^ d := pow_nonneg hq_nonneg d
  have hrew : ((2 / (k : ℝ)) ^ d - 1) / ((2 / (k : ℝ)) - 1) =
      (1 - (2 / (k : ℝ)) ^ d) / (1 - 2 / (k : ℝ)) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hrew]
  have h1mq_pos : (0 : ℝ) < 1 - 2 / (k : ℝ) := sub_pos.mpr hq_lt
  have hle : (1 - (2 / (k : ℝ)) ^ d) / (1 - 2 / (k : ℝ)) ≤ 1 / (1 - 2 / (k : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) h1mq_pos.le
  have hident : 1 / (1 - 2 / (k : ℝ)) = 1 + 2 / ((k : ℝ) - 2) := by
    field_simp
    ring
  linarith

/-- Lemma `lm:bounded-tree` (`lemma 5`): for `k ≥ 3` and any valid response tree `T` under a
`k`-augmented unit-capacity greedy assignment, `ON(T) ≤ (1 + 2 / (k - 2)) * OPT(T)`. -/
theorem onCost_le_optCost {k : ℕ} (hk : 3 ≤ k) (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1)
    {τ σ : Fin I.numRequests → Fin I.numServers}
    (hσ : I.IsGreedyAssignment k σ)
    {T : ResponseTree k I.numRequests} (hT : T.IsValid τ σ) :
    T.onCost I σ ≤ (1 + 2 / ((k : ℝ) - 2)) * T.optCost I τ := by
  have hkpos : 0 < k := by omega
  have hnd : T.requestList.Nodup := (T.isValid_iff.mp hT).1
  have hstep1 :
      T.onCost I σ ≤ (T.subtrees.map fun S ↦ S.weightedTreeCost I τ).sum := by
    rw [← sum_subtrees_onEdge I σ hnd]
    have hpt : ∀ S ∈ T.subtrees,
        dist (I.serverLoc (σ S.root)) (I.reqLoc S.root) ≤ S.weightedTreeCost I τ := by
      intro S hS
      have hS_valid := hT.of_mem_subtrees hS
      exact le_trans (online_edge_le_leafDist hkpos I hcap hσ hS_valid)
        (leafDist_le_weightedTreeCost hkpos I hcap hσ hS_valid)
    clear hT hnd hk hkpos hσ hcap
    generalize T.subtrees = L at hpt
    induction L with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hpt S List.mem_cons_self
      have h2 := ih fun S' hS' ↦ hpt S' (List.mem_cons_of_mem _ hS')
      linarith
  have hstep2 :
      (T.subtrees.map fun S ↦ S.weightedTreeCost I τ).sum ≤
        (1 + 2 / ((k : ℝ) - 2)) * T.optCost I τ := by
    rw [sum_subtrees_weightedTreeCost I τ hnd, optCost_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (geom_sum_two_div_le hk (T.depthOf j)) dist_nonneg
  linarith

end ResponseTree

/-! ### Unit-Capacity Competitive Ratio (Lemma `lm:ai=1 case`) -/

/-- Unit-capacity comparison against any valid offline assignment `τ`: for `k ≥ 3`,
`I.cost σ ≤ (1 + 2 / (k - 2)) * I.cost τ` when `I.serverCap j = 1` for all `j`. -/
theorem greedy_cost_le_unitCap {k : ℕ} (hk : 3 ≤ k) (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1)
    {τ σ : Fin I.numRequests → Fin I.numServers}
    (hτ : I.IsValidAssignment 1 τ) (hσ : I.IsGreedyAssignment k σ) :
    I.cost σ ≤ (1 + 2 / ((k : ℝ) - 2)) * I.cost τ := by
  have hτ_inj : Function.Injective τ :=
    (I.isValidAssignment_unitCap_iff_injective hcap τ).mp hτ
  have hσ_cap : ∀ s : Fin I.numServers, totalLoad σ s ≤ k := by
    intro s
    have hval := ((I.isValidAssignment_iff k σ).mp ((I.isGreedyAssignment_iff k σ).mp hσ).1) s
    simpa [hcap s] using hval
  obtain ⟨D⟩ := exists_treeDecomposition (k := k) hτ_inj hσ_cap
  rw [← D.sum_onCost I, ← D.sum_optCost I]
  have hlist : ∀ L : List (ResponseTree k I.numRequests),
      (∀ T ∈ L, T.IsValid τ σ) →
      (L.map fun T ↦ T.onCost I σ).sum ≤
        (1 + 2 / ((k : ℝ) - 2)) * (L.map fun T ↦ T.optCost I τ).sum := by
    intro L
    induction L with
    | nil =>
      intro _
      simp
    | cons T rest ih =>
      intro hval
      simp only [List.map_cons, List.sum_cons, mul_add]
      have h1 := ResponseTree.onCost_le_optCost hk I hcap hσ (hval T List.mem_cons_self)
      have h2 := ih fun T' hT' ↦ hval T' (List.mem_cons_of_mem _ hT')
      linarith
  exact hlist D.trees D.valid

/-- Lemma `lm:ai=1 case`: for `k ≥ 3` and any feasible instance `I` with unit offline capacities
`a_j = 1` (and online capacities `c_j = k`), every greedy assignment `σ` satisfies
`GREEDY_k(I) ≤ (1 + 2 / (k - 2)) * OPT(I)`. -/
theorem greedy_competitive_unitCap {k : ℕ} (hk : 3 ≤ k) (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1) (hI : I.IsFeasible)
    {σ : Fin I.numRequests → Fin I.numServers} (hσ : I.IsGreedyAssignment k σ) :
    I.cost σ ≤ (1 + 2 / ((k : ℝ) - 2)) * I.optCost := by
  obtain ⟨τ, hτ, hopt⟩ := I.exists_optAssignment hI
  rw [← hopt]
  exact greedy_cost_le_unitCap hk I hcap hτ hσ

/-! ### General-Capacity Reduction & Theorem 1.1 (`thm:comp. general k`) -/

private noncomputable def splitEquiv (I : TransportationInstance M) :
    (Σ j : Fin I.numServers, Fin (I.serverCap j)) ≃
      Fin (∑ j : Fin I.numServers, I.serverCap j) :=
  (Fintype.equivFin (Σ j : Fin I.numServers, Fin (I.serverCap j))).trans
    (finCongr (by simp))

private theorem loadBefore_image_eq_range {n m : ℕ} (σ : Fin n → Fin m)
    (j : Fin m) (i : Fin n) :
    (Finset.univ.filter fun p : Fin n ↦ p < i ∧ σ p = j).image (loadBefore σ j) =
      Finset.range (loadBefore σ j i) := by
  set F := Finset.univ.filter fun p : Fin n ↦ p < i ∧ σ p = j
  have hinj : Set.InjOn (loadBefore σ j) F := by
    intro a ha b hb hab
    rcases Finset.mem_filter.mp ha with ⟨_, _, hσa⟩
    rcases Finset.mem_filter.mp hb with ⟨_, _, hσb⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := loadBefore_strictMono_on_fiber σ (hσa.trans hσb.symm) hlt
      rw [hσa, hσb] at h
      omega
    · have h := loadBefore_strictMono_on_fiber σ (hσb.trans hσa.symm) hgt
      rw [hσa, hσb] at h
      omega
  have hsub : F.image (loadBefore σ j) ⊆ Finset.range (loadBefore σ j i) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hpi, hσp⟩
    rw [Finset.mem_range, loadBefore_eq_card, loadBefore_eq_card]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, hqp, hσq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hqp hpi, hσq⟩
    · intro heq
      have hpF : p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi, hσp⟩
      dsimp only [F] at hpF
      rw [← heq] at hpF
      simp at hpF
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, loadBefore_eq_card]

/-- General-capacity comparison against any valid offline assignment `τ`: for `k ≥ 3`,
`I.cost σ ≤ (1 + 2 / (k - 2)) * I.cost τ`. -/
theorem greedy_cost_le_of_valid {k : ℕ} (hk : 3 ≤ k) (I : TransportationInstance M)
    {τ σ : Fin I.numRequests → Fin I.numServers}
    (hτ : I.IsValidAssignment 1 τ) (hσ : I.IsGreedyAssignment k σ) :
    I.cost σ ≤ (1 + 2 / ((k : ℝ) - 2)) * I.cost τ := by
  let e := splitEquiv I
  let I' : TransportationInstance M :=
    { numServers := ∑ j : Fin I.numServers, I.serverCap j
      numRequests := I.numRequests
      serverLoc := fun s ↦ I.serverLoc (e.symm s).1
      serverCap := fun _ ↦ 1
      reqLoc := I.reqLoc }
  have hcap' : ∀ s, I'.serverCap s = 1 := fun _ ↦ rfl
  have hσ_iff := (I.isGreedyAssignment_iff k σ).mp hσ
  -- Step 1: lift `τ` to an injective offline assignment `τ'` on `I'` with identical cost.
  have hτ_lt : ∀ i : Fin I.numRequests, loadBefore τ (τ i) i < I.serverCap (τ i) := by
    intro i
    simpa using (I.isValidAssignment_iff_loadBefore_lt 1 τ).mp hτ i
  let τ' : Fin I.numRequests → Fin (∑ j : Fin I.numServers, I.serverCap j) :=
    fun i ↦ e ⟨τ i, ⟨loadBefore τ (τ i) i, hτ_lt i⟩⟩
  have hτ'_inj : Function.Injective τ' := by
    intro i₁ i₂ heq
    have hsig :
        (⟨τ i₁, ⟨loadBefore τ (τ i₁) i₁, hτ_lt i₁⟩⟩ :
          Σ j : Fin I.numServers, Fin (I.serverCap j)) =
        ⟨τ i₂, ⟨loadBefore τ (τ i₂) i₂, hτ_lt i₂⟩⟩ := e.injective heq
    have hτeq : τ i₁ = τ i₂ := congrArg Sigma.fst hsig
    have hlb : loadBefore τ (τ i₁) i₁ = loadBefore τ (τ i₂) i₂ :=
      congrArg (fun x : Σ j : Fin I.numServers, Fin (I.serverCap j) ↦ x.2.1) hsig
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := loadBefore_strictMono_on_fiber τ hτeq hlt
      omega
    · have h := loadBefore_strictMono_on_fiber τ hτeq.symm hgt
      omega
  have hτ'_valid : I'.IsValidAssignment 1 τ' :=
    (I'.isValidAssignment_unitCap_iff_injective hcap' τ').mpr hτ'_inj
  have hτ'_cost : I'.cost τ' = I.cost τ := by
    rw [I'.cost_eq_sum, I.cost_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [I', τ']
  -- Step 2: lift `σ` to a `k`-augmented greedy assignment `σ'` on `I'` with identical cost.
  have hkpos : 0 < k := by omega
  have hσ_lt : ∀ i : Fin I.numRequests, loadBefore σ (σ i) i / k < I.serverCap (σ i) := by
    intro i
    have hlt := (I.isValidAssignment_iff_loadBefore_lt k σ).mp hσ_iff.1 i
    exact Nat.div_lt_of_lt_mul hlt
  let σ' : Fin I.numRequests → Fin (∑ j : Fin I.numServers, I.serverCap j) :=
    fun i ↦ e ⟨σ i, ⟨loadBefore σ (σ i) i / k, hσ_lt i⟩⟩
  have hσ'_valid : I'.IsValidAssignment k σ' := by
    rw [I'.isValidAssignment_iff]
    intro s
    rw [hcap' s, mul_one, totalLoad_eq_card]
    rcases hs : e.symm s with ⟨j, t⟩
    have hs_eq : s = e ⟨j, t⟩ := by
      rw [← hs, Equiv.apply_symm_apply]
    subst hs_eq
    have hinj : Set.InjOn (fun p ↦ loadBefore σ j p % k)
        (Finset.univ.filter fun p : Fin I.numRequests ↦ σ' p = e ⟨j, t⟩) := by
      intro a ha b hb hab
      have hσ'a := (Finset.mem_filter.mp ha).2
      have hσ'b := (Finset.mem_filter.mp hb).2
      have hsig_a := e.injective hσ'a
      have hsig_b := e.injective hσ'b
      have hσa : σ a = j := congrArg Sigma.fst hsig_a
      have hσb : σ b = j := congrArg Sigma.fst hsig_b
      have hdiv_a : loadBefore σ (σ a) a / k = t.1 :=
        congrArg (fun x : Σ j' : Fin I.numServers, Fin (I.serverCap j') ↦ x.2.1) hsig_a
      have hdiv_b : loadBefore σ (σ b) b / k = t.1 :=
        congrArg (fun x : Σ j' : Fin I.numServers, Fin (I.serverCap j') ↦ x.2.1) hsig_b
      rw [hσa] at hdiv_a
      rw [hσb] at hdiv_b
      have hlb_eq : loadBefore σ j a = loadBefore σ j b := by
        dsimp only at hab
        rw [← Nat.div_add_mod (loadBefore σ j a) k, ← Nat.div_add_mod (loadBefore σ j b) k,
          hdiv_a, hdiv_b, hab]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := loadBefore_strictMono_on_fiber σ (hσa.trans hσb.symm) hlt
        rw [hσa, hσb] at h
        omega
      · have h := loadBefore_strictMono_on_fiber σ (hσb.trans hσa.symm) hgt
        rw [hσa, hσb] at h
        omega
    have hsub :
        (Finset.univ.filter fun p : Fin I.numRequests ↦ σ' p = e ⟨j, t⟩).image
            (fun p ↦ loadBefore σ j p % k) ⊆ Finset.range k := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hkpos)
    calc
      (Finset.univ.filter fun p : Fin I.numRequests ↦ σ' p = e ⟨j, t⟩).card
          = ((Finset.univ.filter fun p : Fin I.numRequests ↦ σ' p = e ⟨j, t⟩).image
              (fun p ↦ loadBefore σ j p % k)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub
      _ = k := Finset.card_range k
  have hσ'_greedy : I'.IsGreedyAssignment k σ' := by
    rw [I'.isGreedyAssignment_iff]
    refine ⟨hσ'_valid, fun i s hs ↦ ?_⟩
    rw [hcap' s, mul_one] at hs
    rcases hsym : e.symm s with ⟨j, t⟩
    have hs_eq : s = e ⟨j, t⟩ := by
      rw [← hsym, Equiv.apply_symm_apply]
    have hj_unfull : loadBefore σ j i < k * I.serverCap j := by
      by_contra hfull
      push Not at hfull
      have hcard_ge : k ≤ loadBefore σ' s i := by
        rw [loadBefore_eq_card]
        have himg := loadBefore_image_eq_range σ j i
        let G : Finset ℕ := (Finset.range k).image (fun r ↦ t.1 * k + r)
        have hG_card : G.card = k := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
        have hG_sub :
            G ⊆ (Finset.univ.filter fun p : Fin I.numRequests ↦ p < i ∧ σ' p = s).image
              (loadBefore σ j) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          have hr_lt : r < k := Finset.mem_range.mp hr
          have hx_lt : t.1 * k + r < loadBefore σ j i := by
            have h1 : (t.1 + 1) * k ≤ k * I.serverCap j := by
              rw [mul_comm k]
              exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt t.2)
            have h2 : t.1 * k + r < (t.1 + 1) * k := by
              rw [Nat.add_mul, one_mul]
              omega
            omega
          have hx_mem : t.1 * k + r ∈
              (Finset.univ.filter fun p : Fin I.numRequests ↦ p < i ∧ σ p = j).image
                (loadBefore σ j) := by
            rw [himg]
            exact Finset.mem_range.mpr hx_lt
          rcases Finset.mem_image.mp hx_mem with ⟨p, hp, hlbp⟩
          rcases Finset.mem_filter.mp hp with ⟨_, hpi, hσp⟩
          refine Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi, ?_⟩, hlbp⟩
          rw [hs_eq]
          dsimp only [σ']
          congr 1
          refine Sigma.ext hσp ?_
          subst hσp
          refine heq_of_eq (Fin.ext ?_)
          dsimp only
          rw [hlbp]
          have hdiv : (t.1 * k + r) / k = t.1 := by
            rw [mul_comm t.1 k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr_lt, add_zero]
          exact hdiv
        calc
          k = G.card := hG_card.symm
          _ ≤ ((Finset.univ.filter fun p : Fin I.numRequests ↦ p < i ∧ σ' p = s).image
                (loadBefore σ j)).card := Finset.card_le_card hG_sub
          _ ≤ (Finset.univ.filter fun p : Fin I.numRequests ↦ p < i ∧ σ' p = s).card :=
              Finset.card_image_le
      omega
    have hloc_s : I'.serverLoc s = I.serverLoc j := by
      simp [I', hsym]
    have hloc_σ' : I'.serverLoc (σ' i) = I.serverLoc (σ i) := by
      simp [I', σ']
    rw [hloc_s, hloc_σ']
    exact hσ_iff.2 i j hj_unfull
  have hσ'_cost : I'.cost σ' = I.cost σ := by
    rw [I'.cost_eq_sum, I.cost_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [I', σ']
  rw [← hσ'_cost, ← hτ'_cost]
  exact greedy_cost_le_unitCap hk I' hcap' hτ'_valid hσ'_greedy

/-- Theorem 1.1 (`thm:comp. general k`): for every feasible instance `I` of the online
transportation problem in any (pseudo)metric space `M`, every augmentation factor `k ≥ 3`, and
every `k`-augmented greedy assignment `σ`,
`GREEDY_k(I) ≤ (1 + 2 / (k - 2)) * OPT(I)`. -/
theorem greedy_competitive_ratio {k : ℕ} (hk : 3 ≤ k) (I : TransportationInstance M)
    (hI : I.IsFeasible)
    {σ : Fin I.numRequests → Fin I.numServers} (hσ : I.IsGreedyAssignment k σ) :
    I.cost σ ≤ (1 + 2 / ((k : ℝ) - 2)) * I.optCost := by
  obtain ⟨τ, hτ, hopt⟩ := I.exists_optAssignment hI
  rw [← hopt]
  exact greedy_cost_le_of_valid hk I hτ hσ

end TreeAnalysis

end Papers.arxiv_2307_08832
