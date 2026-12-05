module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Vaskin, Dmitri Jakovlev, Fedor
   Bakharev, "Optimizing substructure search: a novel approach for efficient querying in large
   chemical databases", arXiv:2310.02022, https://arxiv.org/abs/2310.02022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02022.Split
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# BallTree Construction (`Algorithm 3`) and Subtree Search (`Algorithm 1`, `arXiv:2310.02022`)

This module formalizes Algorithm 3 (`BuildTree`, `alg:BuildTree`, `main.tex:204-224`) and
Algorithm 1 (`FindInSubtree`, `alg:FindInSubtree`, `main.tex:170-187`) from Vsevolod Vaskin,
Dmitri Jakovlev, and Fedor Bakharev, *Optimizing substructure search: a novel approach for
efficient querying in large chemical databases* (`arXiv:2310.02022`).

## Main definitions

- `Papers.arxiv_2310_02022.buildTree`: Algorithm 3 (`alg:BuildTree`, `main.tex:204-224`),
  recursively splitting fingerprints via `splitFingerprints` to build a complete binary tree
  of depth `d ≥ 1` with bottom-up centroids.
- `Papers.arxiv_2310_02022.findInSubtree`: Algorithm 1 (`alg:FindInSubtree`,
  `main.tex:170-187`), returning all matching fingerprints in a subtree while pruning whenever
  `q ≰ v.centroid` (`alg:FindInSubtree:line:RecursionCut`).
- `Papers.arxiv_2310_02022.findInSubtreeVisitedNodes` and `findInSubtreeVisitedLeaves`:
  exact traversal counters for nodes examined and leaves scanned by `findInSubtree`.

## Main results

- `Papers.arxiv_2310_02022.buildTree_centroidInvariant` and `buildTree_isCompleteOfDepth`:
  `buildTree F d` (`d ≥ 1`) is a complete binary tree of depth `d` satisfying the centroid
  invariant.
- `Papers.arxiv_2310_02022.buildTree_allFingerprints_perm` and
  `buildTree_leaves_pairwise_disjoint`: the leaves partition `F` without loss or duplication.
- `Papers.arxiv_2310_02022.buildTree_leaf_length_bounds` and
  `buildTree_leaf_length_diff_le_one`: every leaf has size in
  `[⌊|F| / 2^(d-1)⌋, ⌈|F| / 2^(d-1)⌉]`, so any two leaves differ in size by at most `1`.
- `Papers.arxiv_2310_02022.findInSubtree_eq_filter` and `findInSubtree_toFinset`:
  exact correctness (`\Ensure` of Algorithm 1, `main.tex:174`) under `CentroidInvariant`.
- `Papers.arxiv_2310_02022.findInSubtreeVisitedLeaves_buildTree_le_half_of_ge`:
  quantitative half-tree pruning when `n_0 ≥ ⌊n/2⌋` at the root split bit and `q[j] = 1`.
-/

public section

namespace Papers.arxiv_2310_02022

/-- Algorithm 3 (`BuildTree`, `alg:BuildTree`, `main.tex:204-224`): builds a complete binary
`BallTree` of depth `d` (for `d ≥ 1`, with `d = 0` returning the depth-1 leaf base case)
by recursively splitting `F` via `splitFingerprints` and combining centroids bottom-up. -/
@[expose]
def buildTree {fl : ℕ} (F : List (Fingerprint fl)) : ℕ → BallTree fl
  | 0 | 1 => .leaf (listCentroid F) F
  | d + 2 =>
    let p := splitFingerprints F
    let left := buildTree p.1 (d + 1)
    let right := buildTree p.2 (d + 1)
    .branch (left.centroid ⊔ right.centroid) left right

@[simp]
theorem buildTree_one {fl : ℕ} (F : List (Fingerprint fl)) :
    buildTree F 1 = .leaf (listCentroid F) F :=
  rfl

/-- Unfolding equation for `buildTree` at depth `d + 2` (`main.tex:215-221`). -/
theorem buildTree_succ_succ {fl : ℕ} (F : List (Fingerprint fl)) (d : ℕ) :
    buildTree F (d + 2) =
      .branch ((buildTree (splitFingerprints F).1 (d + 1)).centroid ⊔
          (buildTree (splitFingerprints F).2 (d + 1)).centroid)
        (buildTree (splitFingerprints F).1 (d + 1))
        (buildTree (splitFingerprints F).2 (d + 1)) :=
  rfl

/-- `buildTree F d` always satisfies `BallTree.CentroidInvariant` (`main.tex:154, 213, 219`). -/
theorem buildTree_centroidInvariant {fl : ℕ} (F : List (Fingerprint fl)) (d : ℕ) :
    (buildTree F d).CentroidInvariant := by
  induction d generalizing F with
  | zero => exact .leaf F
  | succ d ih =>
    cases d with
    | zero => exact .leaf F
    | succ d' =>
      rw [buildTree_succ_succ]
      exact .branch (ih _) (ih _)

/-- For `d ≥ 1`, `buildTree F d` is a complete binary tree of exact depth `d`
(`main.tex:147, 233`). -/
theorem buildTree_isCompleteOfDepth {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ} (hd : 1 ≤ d) :
    (buildTree F d).IsCompleteOfDepth d := by
  induction d generalizing F with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact .leaf _ _
    | succ d' =>
      rw [buildTree_succ_succ]
      exact .branch _ (ih _ (Nat.succ_le_succ (Nat.zero_le _)))
        (ih _ (Nat.succ_le_succ (Nat.zero_le _)))

/-- Depth of `buildTree F d` for `d ≥ 1`. -/
theorem buildTree_depth {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ} (hd : 1 ≤ d) :
    (buildTree F d).depth = d :=
  (buildTree_isCompleteOfDepth F hd).depth_eq

/-- Leaf count of `buildTree F d` for `d ≥ 1` is `2 ^ (d - 1)`. -/
theorem buildTree_leafCount {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ} (hd : 1 ≤ d) :
    (buildTree F d).leafCount = 2 ^ (d - 1) :=
  (buildTree_isCompleteOfDepth F hd).leafCount_eq

/-- Total vertex count of `buildTree F d` for `d ≥ 1` is `2 ^ d - 1`. -/
theorem buildTree_nodeCount {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ} (hd : 1 ≤ d) :
    (buildTree F d).nodeCount = 2 ^ d - 1 :=
  (buildTree_isCompleteOfDepth F hd).nodeCount_eq

/-- The fingerprints across all leaves of `buildTree F d` form a permutation of `F`. -/
theorem buildTree_allFingerprints_perm {fl : ℕ} (F : List (Fingerprint fl)) (d : ℕ) :
    (buildTree F d).allFingerprints.Perm F := by
  induction d generalizing F with
  | zero => exact List.Perm.refl F
  | succ d ih =>
    cases d with
    | zero => exact List.Perm.refl F
    | succ d' =>
      rw [buildTree_succ_succ, BallTree.allFingerprints_branch]
      exact ((ih _).append (ih _)).trans (splitFingerprints_perm F)

/-- The union of all leaf sets in `buildTree F d` equals `F.toFinset` (`main.tex:226-234`). -/
theorem buildTree_allFingerprintSet {fl : ℕ} (F : List (Fingerprint fl)) (d : ℕ) :
    (buildTree F d).allFingerprintSet = F.toFinset := by
  ext f
  rw [BallTree.mem_allFingerprintSet, List.mem_toFinset]
  exact (buildTree_allFingerprints_perm F d).mem_iff

/-- The root centroid of `buildTree F d` equals `listCentroid F`. -/
theorem buildTree_centroid {fl : ℕ} (F : List (Fingerprint fl)) (d : ℕ) :
    (buildTree F d).centroid = listCentroid F := by
  rw [(buildTree_centroidInvariant F d).centroid_eq_listCentroid]
  exact listCentroid_perm (buildTree_allFingerprints_perm F d)

/-- If `F` is duplicate-free, then `(buildTree F d).allFingerprints` is duplicate-free. -/
theorem buildTree_allFingerprints_nodup {fl : ℕ} {F : List (Fingerprint fl)} (hF : F.Nodup)
    (d : ℕ) : (buildTree F d).allFingerprints.Nodup :=
  (buildTree_allFingerprints_perm F d).nodup_iff.mpr hF

/-- If `F` is duplicate-free, then every leaf bucket of `buildTree F d` is duplicate-free and
distinct leaves are pairwise disjoint (`main.tex:230`). -/
theorem buildTree_leaves_pairwise_disjoint {fl : ℕ} {F : List (Fingerprint fl)} (hF : F.Nodup)
    (d : ℕ) :
    (buildTree F d).leaves.Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint ℓ₁.toFinset ℓ₂.toFinset := by
  have hflat : (buildTree F d).leaves.flatten.Nodup := by
    rw [← BallTree.allFingerprints_eq_flatten_leaves]
    exact buildTree_allFingerprints_nodup hF d
  have hpair := (List.nodup_flatten.mp hflat).2
  refine hpair.imp ?_
  intro ℓ₁ ℓ₂ hdisj
  rw [Finset.disjoint_left]
  intro f hf1 hf2
  exact hdisj (List.mem_toFinset.mp hf1) (List.mem_toFinset.mp hf2)

/-- Helper arithmetic inequality for balanced halving under integer division. -/
private theorem div_two_add_sub_one_div_le {n k : ℕ} (hk : 0 < k) :
    ((n + 1) / 2 + k - 1) / k ≤ (n + 2 * k - 1) / (2 * k) := by
  have hmul : ((n + 1) / 2 + k - 1) / k = (2 * ((n + 1) / 2 + k - 1)) / (2 * k) := by
    rw [Nat.mul_div_mul_left _ _ (by omega : 0 < 2)]
  rw [hmul]
  exact Nat.div_le_div_right (by omega)

/-- Every leaf bucket of `buildTree F d` (`d ≥ 1`) has size between `⌊|F| / 2^(d-1)⌋` and
`⌈|F| / 2^(d-1)⌉` (`main.tex:269-274`). -/
theorem buildTree_leaf_length_bounds {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ} (hd : 1 ≤ d)
    {ℓ : List (Fingerprint fl)} (hℓ : ℓ ∈ (buildTree F d).leaves) :
    F.length / 2 ^ (d - 1) ≤ ℓ.length ∧
      ℓ.length ≤ (F.length + 2 ^ (d - 1) - 1) / 2 ^ (d - 1) := by
  induction d generalizing F with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp only [Nat.zero_add, buildTree_one, BallTree.leaves_leaf, List.mem_singleton] at hℓ
      subst hℓ
      change ℓ.length / 1 ≤ ℓ.length ∧ ℓ.length ≤ (ℓ.length + 1 - 1) / 1
      omega
    | succ d' =>
      rw [buildTree_succ_succ, BallTree.leaves_branch, List.mem_append] at hℓ
      have hd' : 1 ≤ d' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hk : 0 < 2 ^ d' := Nat.two_pow_pos d'
      have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by
        rw [Nat.pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at ih ⊢
      rcases hℓ with hleft | hright
      · obtain ⟨hlo, hhi⟩ := ih (splitFingerprints F).1 hd' hleft
        rw [splitFingerprints_left_length] at hlo hhi
        constructor
        · rw [hpow, ← Nat.div_div_eq_div_mul]
          exact hlo
        · refine hhi.trans ?_
          rw [hpow]
          have hstep : (F.length / 2 + 2 ^ d' - 1) / 2 ^ d' ≤
              ((F.length + 1) / 2 + 2 ^ d' - 1) / 2 ^ d' :=
            Nat.div_le_div_right (by omega)
          exact hstep.trans (div_two_add_sub_one_div_le hk)
      · obtain ⟨hlo, hhi⟩ := ih (splitFingerprints F).2 hd' hright
        rw [splitFingerprints_right_length] at hlo hhi
        constructor
        · rw [hpow, ← Nat.div_div_eq_div_mul]
          exact (Nat.div_le_div_right (by omega : F.length / 2 ≤ (F.length + 1) / 2)).trans hlo
        · rw [hpow]
          exact hhi.trans (div_two_add_sub_one_div_le hk)

/-- Any two leaves of `buildTree F d` (`d ≥ 1`) differ in cardinality by at most `1`. -/
theorem buildTree_leaf_length_diff_le_one {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ}
    (hd : 1 ≤ d) {ℓ₁ ℓ₂ : List (Fingerprint fl)} (h₁ : ℓ₁ ∈ (buildTree F d).leaves)
    (h₂ : ℓ₂ ∈ (buildTree F d).leaves) :
    ℓ₁.length ≤ ℓ₂.length + 1 := by
  obtain ⟨_, h1hi⟩ := buildTree_leaf_length_bounds F hd h₁
  obtain ⟨h2lo, _⟩ := buildTree_leaf_length_bounds F hd h₂
  have hm : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  have hceil : (F.length + 2 ^ (d - 1) - 1) / 2 ^ (d - 1) ≤ F.length / 2 ^ (d - 1) + 1 := by
    have hle : F.length + 2 ^ (d - 1) - 1 ≤ F.length + 2 ^ (d - 1) := Nat.sub_le _ _
    have hdiv := Nat.div_le_div_right (c := 2 ^ (d - 1)) hle
    rw [Nat.add_div_right _ hm] at hdiv
    exact hdiv
  omega

/-- Algorithm 1 (`FindInSubtree`, `alg:FindInSubtree`, `main.tex:170-187`):
searches the subtree rooted at `v` for all fingerprints `F'` satisfying `q ≤ F'`,
pruning the entire subtree at line 1 (`alg:FindInSubtree:line:RecursionCut`) whenever
`q ≰ v.centroid`. -/
@[expose]
def findInSubtree {fl : ℕ} (v : BallTree fl) (q : Fingerprint fl) : List (Fingerprint fl) :=
  if ¬ q ≤ v.centroid then
    []
  else
    match v with
    | .leaf _ entries => entries.filter fun f ↦ decide (q ≤ f)
    | .branch _ left right => findInSubtree left q ++ findInSubtree right q

/-- Pruning cutoff (`alg:FindInSubtree:line:RecursionCut`, `main.tex:176-177`):
when `q ≰ v.centroid`, `findInSubtree` returns `[]` immediately. -/
theorem findInSubtree_of_not_le {fl : ℕ} {v : BallTree fl} {q : Fingerprint fl}
    (h : ¬ q ≤ v.centroid) : findInSubtree v q = [] := by
  rw [findInSubtree.eq_def]
  simp [h]

/-- Leaf branch of Algorithm 1 (`main.tex:178-179`). -/
theorem findInSubtree_leaf_of_le {fl : ℕ} {c : Fingerprint fl} {entries : List (Fingerprint fl)}
    {q : Fingerprint fl} (h : q ≤ c) :
    findInSubtree (.leaf c entries) q = entries.filter fun f ↦ decide (q ≤ f) := by
  rw [findInSubtree.eq_def]
  simp [h]

/-- Recursive branch of Algorithm 1 (`main.tex:180-184`). -/
theorem findInSubtree_branch_of_le {fl : ℕ} {c : Fingerprint fl} {l r : BallTree fl}
    {q : Fingerprint fl} (h : q ≤ c) :
    findInSubtree (.branch c l r) q = findInSubtree l q ++ findInSubtree r q := by
  rw [findInSubtree.eq_def]
  simp [h]

/-- Exact list-level correctness of Algorithm 1 (`alg:FindInSubtree`, `main.tex:170-187`):
for every tree vertex `v` satisfying `CentroidInvariant`, `findInSubtree v q` equals the
filtered list of all fingerprints in `v` that have `q` as a submask. -/
theorem findInSubtree_eq_filter {fl : ℕ} {v : BallTree fl} (hv : v.CentroidInvariant)
    (q : Fingerprint fl) :
    findInSubtree v q = v.allFingerprints.filter fun f ↦ decide (q ≤ f) := by
  induction hv with
  | leaf entries =>
    by_cases hq : q ≤ listCentroid entries
    · rw [findInSubtree_leaf_of_le hq, BallTree.allFingerprints_leaf]
    · rw [findInSubtree_of_not_le (by simpa using hq), BallTree.allFingerprints_leaf]
      symm
      rw [List.filter_eq_nil_iff]
      intro f hf
      simp only [decide_eq_true_eq]
      intro hqf
      exact hq (hqf.trans (le_listCentroid hf))
  | @branch l r hl hr ihl ihr =>
    by_cases hq : q ≤ l.centroid ⊔ r.centroid
    · rw [findInSubtree_branch_of_le hq, ihl, ihr, BallTree.allFingerprints_branch,
        List.filter_append]
    · rw [findInSubtree_of_not_le (by simpa using hq), BallTree.allFingerprints_branch]
      symm
      rw [List.filter_eq_nil_iff]
      intro f hf
      simp only [decide_eq_true_eq]
      intro hqf
      have hfc : f ≤ l.centroid ⊔ r.centroid := by
        rcases List.mem_append.mp hf with hfl | hfr
        · exact (hl.le_centroid hfl).trans le_sup_left
        · exact (hr.le_centroid hfr).trans le_sup_right
      exact hq (hqf.trans hfc)

/-- Exact set-level `\Ensure` of Algorithm 1 (`main.tex:174`):
`findInSubtree v q` returns `{F' ∈ ⋃_{ℓ ∈ v.leaves} ℓ.set | q ≤ F'}`. -/
theorem findInSubtree_toFinset {fl : ℕ} {v : BallTree fl} (hv : v.CentroidInvariant)
    (q : Fingerprint fl) :
    (findInSubtree v q).toFinset = v.allFingerprintSet.filter fun f ↦ q ≤ f := by
  rw [findInSubtree_eq_filter hv]
  ext f
  simp [BallTree.mem_allFingerprintSet]

/-- Membership characterization for Algorithm 1 (`main.tex:174`). -/
theorem findInSubtree_mem_iff {fl : ℕ} {v : BallTree fl} (hv : v.CentroidInvariant)
    {q f : Fingerprint fl} :
    f ∈ findInSubtree v q ↔ f ∈ v.allFingerprints ∧ q ≤ f := by
  rw [findInSubtree_eq_filter hv, List.mem_filter, decide_eq_true_eq]

/-- End-to-end correctness of Algorithm 1 on a tree produced by Algorithm 3 (`BuildTree`):
the output is a permutation of `F.filter (q ≤ ·)`. -/
theorem findInSubtree_buildTree_perm {fl : ℕ} (F : List (Fingerprint fl)) (d : ℕ)
    (q : Fingerprint fl) :
    (findInSubtree (buildTree F d) q).Perm (F.filter fun f ↦ decide (q ≤ f)) := by
  rw [findInSubtree_eq_filter (buildTree_centroidInvariant F d)]
  exact (buildTree_allFingerprints_perm F d).filter _

/-- Set-level correctness of Algorithm 1 on `buildTree F d`. -/
theorem findInSubtree_buildTree_toFinset {fl : ℕ} (F : List (Fingerprint fl)) (d : ℕ)
    (q : Fingerprint fl) :
    (findInSubtree (buildTree F d) q).toFinset = F.toFinset.filter fun f ↦ q ≤ f := by
  rw [findInSubtree_toFinset (buildTree_centroidInvariant F d), buildTree_allFingerprintSet]

/-- When `F` is duplicate-free, `findInSubtree (buildTree F d) q` returns no duplicates. -/
theorem findInSubtree_buildTree_nodup {fl : ℕ} {F : List (Fingerprint fl)} (hF : F.Nodup)
    (d : ℕ) (q : Fingerprint fl) : (findInSubtree (buildTree F d) q).Nodup :=
  (findInSubtree_buildTree_perm F d q).nodup_iff.mpr (hF.filter _)

/-- Number of tree vertices examined by `findInSubtree v q` (including the pruned vertex at
line 1 of Algorithm 1). -/
@[expose]
def findInSubtreeVisitedNodes {fl : ℕ} (v : BallTree fl) (q : Fingerprint fl) : ℕ :=
  if ¬ q ≤ v.centroid then
    1
  else
    match v with
    | .leaf _ _ => 1
    | .branch _ left right =>
      1 + findInSubtreeVisitedNodes left q + findInSubtreeVisitedNodes right q

/-- Number of leaves whose fingerprint buckets are scanned by `findInSubtree v q`. -/
@[expose]
def findInSubtreeVisitedLeaves {fl : ℕ} (v : BallTree fl) (q : Fingerprint fl) : ℕ :=
  if ¬ q ≤ v.centroid then
    0
  else
    match v with
    | .leaf _ _ => 1
    | .branch _ left right =>
      findInSubtreeVisitedLeaves left q + findInSubtreeVisitedLeaves right q

/-- When `q ≰ v.centroid`, Algorithm 1 examines only the root vertex `v` (`1` node). -/
theorem findInSubtreeVisitedNodes_of_not_le {fl : ℕ} {v : BallTree fl} {q : Fingerprint fl}
    (h : ¬ q ≤ v.centroid) : findInSubtreeVisitedNodes v q = 1 := by
  rw [findInSubtreeVisitedNodes.eq_def]
  simp [h]

/-- When `q ≰ v.centroid`, Algorithm 1 scans `0` leaves in `v`'s subtree. -/
theorem findInSubtreeVisitedLeaves_of_not_le {fl : ℕ} {v : BallTree fl} {q : Fingerprint fl}
    (h : ¬ q ≤ v.centroid) : findInSubtreeVisitedLeaves v q = 0 := by
  rw [findInSubtreeVisitedLeaves.eq_def]
  simp [h]

/-- Algorithm 1 never visits more vertices than `v.nodeCount`. -/
theorem findInSubtreeVisitedNodes_le_nodeCount {fl : ℕ} (v : BallTree fl) (q : Fingerprint fl) :
    findInSubtreeVisitedNodes v q ≤ v.nodeCount := by
  induction v with
  | leaf c entries =>
    rw [findInSubtreeVisitedNodes.eq_def]
    split_ifs <;> simp
  | branch c l r ihl ihr =>
    rw [findInSubtreeVisitedNodes.eq_def]
    split_ifs
    · simp only [BallTree.nodeCount_branch]
      omega
    · simp only [BallTree.nodeCount_branch]
      omega

/-- Algorithm 1 never scans more leaves than `v.leafCount`. -/
theorem findInSubtreeVisitedLeaves_le_leafCount {fl : ℕ} (v : BallTree fl) (q : Fingerprint fl) :
    findInSubtreeVisitedLeaves v q ≤ v.leafCount := by
  induction v with
  | leaf c entries =>
    rw [findInSubtreeVisitedLeaves.eq_def]
    split_ifs <;> simp
  | branch c l r ihl ihr =>
    rw [findInSubtreeVisitedLeaves.eq_def]
    split_ifs
    · simp only [BallTree.leafCount_branch]
      omega
    · exact Nat.zero_le _

/-- Worst-case node bound on `buildTree F d` (`d ≥ 1`): at most `2 ^ d - 1` nodes examined. -/
theorem findInSubtreeVisitedNodes_buildTree_le {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ}
    (hd : 1 ≤ d) (q : Fingerprint fl) :
    findInSubtreeVisitedNodes (buildTree F d) q ≤ 2 ^ d - 1 := by
  rw [← buildTree_nodeCount F hd]
  exact findInSubtreeVisitedNodes_le_nodeCount _ _

/-- Worst-case leaf bound on `buildTree F d` (`d ≥ 1`): at most `2 ^ (d - 1)` leaves scanned. -/
theorem findInSubtreeVisitedLeaves_buildTree_le {fl : ℕ} (F : List (Fingerprint fl)) {d : ℕ}
    (hd : 1 ≤ d) (q : Fingerprint fl) :
    findInSubtreeVisitedLeaves (buildTree F d) q ≤ 2 ^ (d - 1) := by
  rw [← buildTree_leafCount F hd]
  exact findInSubtreeVisitedLeaves_le_leafCount _ _

/-- Quantitative first-level pruning guarantee (`main.tex:258-274`):
for `d ≥ 2`, `fl > 0`, and `n_0 ≥ ⌊n/2⌋` at the root split bit `j = bestSplitBit hfl F`,
any query `q` with `q j = true` prunes the entire left subtree of `buildTree F d` and
scans at most `2 ^ (d - 2)` leaves (at most half of all leaves in the tree). -/
theorem findInSubtreeVisitedLeaves_buildTree_le_half_of_ge {fl : ℕ} (hfl : 0 < fl)
    {F : List (Fingerprint fl)} {d : ℕ} (hd : 2 ≤ d)
    (hge : F.length / 2 ≤ countZeros F (bestSplitBit hfl F))
    {q : Fingerprint fl} (hq : q (bestSplitBit hfl F) = true) :
    findInSubtreeVisitedLeaves (buildTree F d) q ≤ 2 ^ (d - 2) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [buildTree_succ_succ, findInSubtreeVisitedLeaves.eq_def]
  split_ifs
  · dsimp only
    have hpr : ¬ q ≤ (buildTree (splitFingerprints F).1 (d' + 1)).centroid := by
      rw [buildTree_centroid]
      exact splitFingerprints_prunes_left_of_ge hfl hge hq
    rw [findInSubtreeVisitedLeaves_of_not_le hpr, zero_add]
    have hle := findInSubtreeVisitedLeaves_buildTree_le (splitFingerprints F).2
      (Nat.succ_le_succ (Nat.zero_le d')) q
    simpa using hle
  · exact Nat.zero_le _

end Papers.arxiv_2310_02022
