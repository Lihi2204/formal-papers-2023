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

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2310_02022.Tree
import Mathlib.Tactic.FinCases

/-!
# Superstructure Search (`Algorithm 2`), Filter-and-Verify Pipeline & Chemical-Graph Witness
(`arXiv:2310.02022`)

This module formalizes Algorithm 2 (`FindMetaStructures`, `alg:FindMetaStructures`,
`main.tex:189-200`), the filter-and-verify equivalence with exhaustive fingerprint scanning
(`main.tex:69, 126`), a canonical computable BallTree database builder `buildDatabaseTree`,
and a genuine graph-theoretic instantiation via `SimpleGraph.IsContained` (`⊑`, subgraph
isomorphism, `main.tex:95`) establishing joint non-vacuity and documenting the argument-order
discrepancy between the prose in `main.tex:162-163` and Algorithm 2 (`main.tex:193-197`).

## Main definitions

- `Papers.arxiv_2310_02022.fingerprintPreimage`: database preimage `fp⁻¹(F') ∩ ℳ`.
- `Papers.arxiv_2310_02022.candidateSuperstructures`: BallTree filtering output
  `⋃_{F' ∈ FindInSubtree(T.root, fp(M))} fp⁻¹(F')`.
- `Papers.arxiv_2310_02022.findMetaStructures`: Algorithm 2 (`alg:FindMetaStructures`,
  `main.tex:189-200`).
- `Papers.arxiv_2310_02022.IsMonotoneFingerprint`: screening soundness
  `SubStructure(M, M') → fp(M) ≤ fp(M')`.
- `Papers.arxiv_2310_02022.buildDatabaseTree`: canonical computable BallTree index over
  `db.image fp`.
- `Papers.arxiv_2310_02022.hasSubgraphCopy` and `motifFingerprint`: computable subgraph-motif
  fingerprints on finite `SimpleGraph`s.

## Main results

- `Papers.arxiv_2310_02022.candidateSuperstructures_eq_exhaustive_filter`: BallTree filtering
  produces the exact same verification candidate set as exhaustive fingerprint scanning
  (`main.tex:69, 126`).
- `Papers.arxiv_2310_02022.findMetaStructures_eq_superstructures` and
  `findMetaStructures_buildDatabaseTree_eq_superstructures`: exact correctness (`\Ensure` of
  Algorithm 2, `main.tex:193`) combining Algorithms 1–4.
- `Papers.arxiv_2310_02022.motifFingerprint_isMonotone`: motif-presence fingerprints are
  monotone under subgraph isomorphism (`SimpleGraph.IsContained`).
- `Papers.arxiv_2310_02022.joint_nonvacuity_graph_substructure_search`: unconditional
  non-degenerate 6-graph witness exhibiting non-injective fingerprints, filter false positives,
  exact verification, and strict BallTree pruning (`1` of `4` leaves scanned).
- `Papers.arxiv_2310_02022.prose_reversed_substructure_misses_strict_substructure`:
  concrete witness showing that verifying the reversed predicate `SubStructure(M', M)`
  mentioned in `main.tex:162-163` misses strict substructures filtered out by `fp(M) ≤ fp(M')`.
-/

public section

namespace Papers.arxiv_2310_02022

open scoped SimpleGraph

/-- The database preimage `fp⁻¹(f) ∩ db = {m ∈ db | fp m = f}` (`main.tex:162, 197`). -/
@[expose]
def fingerprintPreimage {M : Type*} {fl : ℕ} (db : Finset M) (fp : M → Fingerprint fl)
    (f : Fingerprint fl) : Finset M :=
  db.filter fun m ↦ fp m = f

/-- Membership characterization for `fingerprintPreimage`. -/
theorem mem_fingerprintPreimage {M : Type*} {fl : ℕ} {db : Finset M}
    {fp : M → Fingerprint fl} {f : Fingerprint fl} {m : M} :
    m ∈ fingerprintPreimage db fp f ↔ m ∈ db ∧ fp m = f := by
  simp [fingerprintPreimage]

/-- The candidate set `⋃_{F' ∈ FindInSubtree(t, fp q)} fp⁻¹(F')` produced by the BallTree
filtering stage before external verification (`main.tex:162, 196-197`). -/
@[expose]
def candidateSuperstructures {M : Type*} [DecidableEq M] {fl : ℕ} (db : Finset M)
    (fp : M → Fingerprint fl) (t : BallTree fl) (q : M) : Finset M :=
  (findInSubtree t (fp q)).toFinset.biUnion (fingerprintPreimage db fp)

/-- Algorithm 2 (`FindMetaStructures`, `alg:FindMetaStructures`, `main.tex:189-200`):
computes `F ← fp(M)`, `F_M ← FindInSubtree(T.root, F)`, and filters the preimage union
`⋃_{F' ∈ F_M} fp⁻¹(F')` using the external predicate `SubStructure(M, M')`. -/
@[expose]
def findMetaStructures {M : Type*} [DecidableEq M] {fl : ℕ} (db : Finset M)
    (fp : M → Fingerprint fl) (subStructure : M → M → Prop) [DecidableRel subStructure]
    (t : BallTree fl) (q : M) : Finset M :=
  (candidateSuperstructures db fp t q).filter fun m' ↦ subStructure q m'

/-- Standard screening soundness of a molecular fingerprint: whenever `m₁` is a substructure
of `m₂`, every feature present in `m₁` is present in `m₂` (`fp m₁ ≤ fp m₂`). -/
@[expose]
def IsMonotoneFingerprint {M : Type*} {fl : ℕ} (fp : M → Fingerprint fl)
    (subStructure : M → M → Prop) : Prop :=
  ∀ m₁ m₂ : M, subStructure m₁ m₂ → fp m₁ ≤ fp m₂

/-- Characterization of `IsMonotoneFingerprint`. -/
theorem isMonotoneFingerprint_iff {M : Type*} {fl : ℕ} {fp : M → Fingerprint fl}
    {subStructure : M → M → Prop} :
    IsMonotoneFingerprint fp subStructure ↔ ∀ m₁ m₂ : M, subStructure m₁ m₂ → fp m₁ ≤ fp m₂ :=
  Iff.rfl

/-- Filter-stage equivalence (`main.tex:69, 126`): for any BallTree `t` satisfying the centroid
invariant and covering `db.image fp`, BallTree filtering produces the exact same candidate set
as exhaustive linear fingerprint scanning `{m' ∈ db | fp q ≤ fp m'}`. -/
theorem candidateSuperstructures_eq_exhaustive_filter {M : Type*} [DecidableEq M] {fl : ℕ}
    {db : Finset M} {fp : M → Fingerprint fl} {t : BallTree fl}
    (ht : t.CentroidInvariant) (hcov : db.image fp ⊆ t.allFingerprintSet) (q : M) :
    candidateSuperstructures db fp t q = db.filter fun m' ↦ fp q ≤ fp m' := by
  ext m'
  simp only [candidateSuperstructures, Finset.mem_biUnion, mem_fingerprintPreimage,
    Finset.mem_filter, List.mem_toFinset, findInSubtree_mem_iff ht]
  constructor
  · rintro ⟨f, ⟨_, hle⟩, hm', rfl⟩
    exact ⟨hm', hle⟩
  · rintro ⟨hm', hle⟩
    have hmem : fp m' ∈ t.allFingerprints :=
      List.mem_toFinset.mp (hcov (Finset.mem_image_of_mem fp hm'))
    exact ⟨fp m', ⟨hmem, hle⟩, hm', rfl⟩

/-- Zero false negatives and database containment for the BallTree filtering stage. -/
theorem superstructures_subset_candidateSuperstructures {M : Type*} [DecidableEq M] {fl : ℕ}
    {db : Finset M} {fp : M → Fingerprint fl} {subStructure : M → M → Prop}
    [DecidableRel subStructure] {t : BallTree fl} (ht : t.CentroidInvariant)
    (hcov : db.image fp ⊆ t.allFingerprintSet) {q : M}
    (hmono : ∀ m' ∈ db, subStructure q m' → fp q ≤ fp m') :
    (db.filter fun m' ↦ subStructure q m') ⊆ candidateSuperstructures db fp t q ∧
      candidateSuperstructures db fp t q ⊆ db := by
  rw [candidateSuperstructures_eq_exhaustive_filter ht hcov q]
  constructor
  · intro m' hm'
    rw [Finset.mem_filter] at hm' ⊢
    exact ⟨hm'.1, hmono m' hm'.1 hm'.2⟩
  · exact Finset.filter_subset _ db

/-- Exact correctness (`\Ensure`) of Algorithm 2 (`alg:FindMetaStructures`, `main.tex:193`):
for any BallTree `t` satisfying `CentroidInvariant` and covering `db.image fp`, and any
monotone fingerprint `fp` on `(q, db)`, `findMetaStructures` returns exactly
`{m' ∈ db | subStructure q m'}`. -/
theorem findMetaStructures_eq_superstructures {M : Type*} [DecidableEq M] {fl : ℕ}
    {db : Finset M} {fp : M → Fingerprint fl} {subStructure : M → M → Prop}
    [DecidableRel subStructure] {t : BallTree fl} (ht : t.CentroidInvariant)
    (hcov : db.image fp ⊆ t.allFingerprintSet) {q : M}
    (hmono : ∀ m' ∈ db, subStructure q m' → fp q ≤ fp m') :
    findMetaStructures db fp subStructure t q = db.filter fun m' ↦ subStructure q m' := by
  rw [findMetaStructures, candidateSuperstructures_eq_exhaustive_filter ht hcov q]
  ext m'
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hm', _⟩, hsub⟩
    exact ⟨hm', hsub⟩
  · rintro ⟨hm', hsub⟩
    exact ⟨⟨hm', hmono m' hm' hsub⟩, hsub⟩

/-- Canonical total order on `Fingerprint fl` induced by `Cslib.BitString.equivFin fl`, used
to convert `Finset (Fingerprint fl)` into a deterministic duplicate-free list computably. -/
@[expose]
def fingerprintOrder {fl : ℕ} (f₁ f₂ : Fingerprint fl) : Prop :=
  Cslib.BitString.equivFin fl f₁ ≤ Cslib.BitString.equivFin fl f₂

instance instIsTransFingerprintOrder {fl : ℕ} :
    IsTrans (Fingerprint fl) (fingerprintOrder (fl := fl)) where
  trans _ _ _ h₁ h₂ := le_trans h₁ h₂

instance instAntisymmFingerprintOrder {fl : ℕ} :
    Std.Antisymm (fingerprintOrder (fl := fl)) where
  antisymm _ _ h₁ h₂ := (Cslib.BitString.equivFin fl).injective (le_antisymm h₁ h₂)

instance instTotalFingerprintOrder {fl : ℕ} :
    Std.Total (fingerprintOrder (fl := fl)) where
  total _ _ := le_total _ _

instance instDecidableRelFingerprintOrder {fl : ℕ} :
    DecidableRel (fingerprintOrder (fl := fl)) :=
  fun f₁ f₂ ↦ inferInstanceAs (Decidable (Cslib.BitString.equivFin fl f₁ ≤
    Cslib.BitString.equivFin fl f₂))

/-- Deterministic computable conversion from a finite set of fingerprints to a sorted,
duplicate-free list. -/
@[expose]
def canonicalFingerprintList {fl : ℕ} (S : Finset (Fingerprint fl)) : List (Fingerprint fl) :=
  S.sort (fingerprintOrder (fl := fl))

/-- `canonicalFingerprintList S` has no duplicates. -/
theorem canonicalFingerprintList_nodup {fl : ℕ} (S : Finset (Fingerprint fl)) :
    (canonicalFingerprintList S).Nodup :=
  Finset.sort_nodup S (fingerprintOrder (fl := fl))

/-- `canonicalFingerprintList S` contains the exact same elements as `S`. -/
@[simp]
theorem canonicalFingerprintList_toFinset {fl : ℕ} (S : Finset (Fingerprint fl)) :
    (canonicalFingerprintList S).toFinset = S :=
  Finset.sort_toFinset S (fingerprintOrder (fl := fl))

/-- Length of `canonicalFingerprintList S` equals `S.card`. -/
@[simp]
theorem canonicalFingerprintList_length {fl : ℕ} (S : Finset (Fingerprint fl)) :
    (canonicalFingerprintList S).length = S.card :=
  Finset.length_sort (r := fingerprintOrder (fl := fl))

/-- End-to-end computable BallTree index construction for a molecule database `db`, fingerprint
map `fp`, and depth `d` (`Algorithms 3 & 4`, `main.tex:204-256`). -/
@[expose]
def buildDatabaseTree {M : Type*} {fl : ℕ} (db : Finset M) (fp : M → Fingerprint fl)
    (d : ℕ) : BallTree fl :=
  buildTree (canonicalFingerprintList (db.image fp)) d

/-- `buildDatabaseTree db fp d` satisfies the centroid invariant. -/
theorem buildDatabaseTree_centroidInvariant {M : Type*} {fl : ℕ} (db : Finset M)
    (fp : M → Fingerprint fl) (d : ℕ) :
    (buildDatabaseTree db fp d).CentroidInvariant :=
  buildTree_centroidInvariant _ d

/-- For `d ≥ 1`, `buildDatabaseTree db fp d` is a complete binary tree of exact depth `d`. -/
theorem buildDatabaseTree_isCompleteOfDepth {M : Type*} {fl : ℕ} (db : Finset M)
    (fp : M → Fingerprint fl) {d : ℕ} (hd : 1 ≤ d) :
    (buildDatabaseTree db fp d).IsCompleteOfDepth d :=
  buildTree_isCompleteOfDepth _ hd

/-- `buildDatabaseTree db fp d` stores exactly the set `db.image fp` of database fingerprints. -/
theorem buildDatabaseTree_allFingerprintSet {M : Type*} {fl : ℕ} (db : Finset M)
    (fp : M → Fingerprint fl) (d : ℕ) :
    (buildDatabaseTree db fp d).allFingerprintSet = db.image fp := by
  rw [buildDatabaseTree, buildTree_allFingerprintSet, canonicalFingerprintList_toFinset]

/-- The leaves of `buildDatabaseTree db fp d` are pairwise disjoint. -/
theorem buildDatabaseTree_leaves_pairwise_disjoint {M : Type*} {fl : ℕ} (db : Finset M)
    (fp : M → Fingerprint fl) (d : ℕ) :
    (buildDatabaseTree db fp d).leaves.Pairwise fun ℓ₁ ℓ₂ ↦
      Disjoint ℓ₁.toFinset ℓ₂.toFinset :=
  buildTree_leaves_pairwise_disjoint (canonicalFingerprintList_nodup _) d

/-- End-to-end filter equivalence on `buildDatabaseTree db fp d` (`main.tex:69, 126`). -/
theorem candidateSuperstructures_buildDatabaseTree_eq_exhaustive {M : Type*} [DecidableEq M]
    {fl : ℕ} (db : Finset M) (fp : M → Fingerprint fl) (d : ℕ) (q : M) :
    candidateSuperstructures db fp (buildDatabaseTree db fp d) q =
      db.filter fun m' ↦ fp q ≤ fp m' :=
  candidateSuperstructures_eq_exhaustive_filter (buildDatabaseTree_centroidInvariant db fp d)
    (by rw [buildDatabaseTree_allFingerprintSet]) q

/-- End-to-end correctness of the complete BallTree substructure search pipeline (Algorithms 1–4,
`main.tex:170-256`): for any monotone fingerprint `fp`, querying `buildDatabaseTree db fp d`
with Algorithm 2 returns `{m' ∈ db | subStructure q m'}`. -/
theorem findMetaStructures_buildDatabaseTree_eq_superstructures {M : Type*} [DecidableEq M]
    {fl : ℕ} (db : Finset M) {fp : M → Fingerprint fl} {subStructure : M → M → Prop}
    [DecidableRel subStructure] (hmono : IsMonotoneFingerprint fp subStructure) (d : ℕ) (q : M) :
    findMetaStructures db fp subStructure (buildDatabaseTree db fp d) q =
      db.filter fun m' ↦ subStructure q m' :=
  findMetaStructures_eq_superstructures (buildDatabaseTree_centroidInvariant db fp d)
    (by rw [buildDatabaseTree_allFingerprintSet]) (fun m' _ hsub ↦ hmono q m' hsub)

/-! ## Canonical Graph-Theoretic Substructure Instantiation and Non-Vacuity Witnesses -/

/-- Computable subgraph-isomorphism predicate (`H ⊑ G`) on finite `SimpleGraph`s over `Fin k`
and `Fin n`. -/
@[expose]
def hasSubgraphCopy {k n : ℕ} (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel G.Adj] : Bool :=
  decide (∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b))

/-- `hasSubgraphCopy H G = true` if and only if `G` contains a subgraph isomorphic to `H`
(`SimpleGraph.IsContained H G`, `main.tex:95`). -/
theorem hasSubgraphCopy_eq_true_iff {k n : ℕ} (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel G.Adj] :
    hasSubgraphCopy H G = true ↔ H ⊑ G := by
  rw [hasSubgraphCopy, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hinj, hrel⟩
    exact ⟨SimpleGraph.Copy.mk ⟨f, fun {a b} hab ↦ hrel a b hab⟩ hinj⟩
  · rintro ⟨c⟩
    exact ⟨c, c.injective, fun a b hab ↦ c.toHom.map_rel hab⟩

/-- Structural-key fingerprint for a finite graph `G` over `Fin n` determined by a family of
`fl` finite motif graphs `motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k)` (with decidable
adjacency): bit `i` is `1` iff motif `i` embeds as a subgraph of `G`. -/
@[expose]
def motifFingerprint {fl n : ℕ}
    (motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k))
    (decMotifs : ∀ i, DecidableRel (motifs i).2.Adj)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fingerprint fl :=
  fun i ↦ @hasSubgraphCopy (motifs i).1 n (motifs i).2 G (decMotifs i) _

/-- Pointwise characterization of `motifFingerprint`. -/
theorem motifFingerprint_apply_eq_true_iff {fl n : ℕ}
    (motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k))
    (decMotifs : ∀ i, DecidableRel (motifs i).2.Adj)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin fl) :
    motifFingerprint motifs decMotifs G i = true ↔ (motifs i).2 ⊑ G :=
  @hasSubgraphCopy_eq_true_iff (motifs i).1 n (motifs i).2 G (decMotifs i) _

/-- Monotonicity of structural-key fingerprints under subgraph isomorphism (`SimpleGraph.Copy`):
if `G ⊑ H`, then every motif occurring in `G` also occurs in `H`, so `fp G ≤ fp H`. -/
theorem motifFingerprint_mono {fl n : ℕ}
    (motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k))
    (decMotifs : ∀ i, DecidableRel (motifs i).2.Adj)
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ⊑ H) :
    motifFingerprint motifs decMotifs G ≤ motifFingerprint motifs decMotifs H := by
  rw [fingerprint_le_iff_true]
  intro i hi
  rw [motifFingerprint_apply_eq_true_iff] at hi ⊢
  exact hi.trans hGH

/-- Noncomputable motif fingerprint defined for arbitrary `SimpleGraph V` without requiring
`DecidableRel` hypotheses in the type signature. -/
noncomputable def generalMotifFingerprint {fl : ℕ}
    (motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k))
    {V : Type*} (G : SimpleGraph V) : Fingerprint fl :=
  fun i ↦ by
    classical
    exact decide ((motifs i).2 ⊑ G)

/-- Pointwise characterization of `generalMotifFingerprint`. -/
theorem generalMotifFingerprint_apply_eq_true_iff {fl : ℕ}
    (motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k))
    {V : Type*} (G : SimpleGraph V) (i : Fin fl) :
    generalMotifFingerprint motifs G i = true ↔ (motifs i).2 ⊑ G := by
  unfold generalMotifFingerprint
  classical
  simp

/-- `generalMotifFingerprint` is monotone with respect to `SimpleGraph.IsContained` on any
vertex type `V`. -/
theorem generalMotifFingerprint_isMonotone {fl : ℕ}
    (motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k)) (V : Type*) :
    IsMonotoneFingerprint (generalMotifFingerprint motifs (V := V)) SimpleGraph.IsContained := by
  intro G H hGH
  rw [fingerprint_le_iff_true]
  intro i hi
  rw [generalMotifFingerprint_apply_eq_true_iff] at hi ⊢
  exact hi.trans hGH

/-! ### Concrete 6-Graph Intended-Domain Witness and Prose Argument-Order Witness -/

/-- Helper constructor for a symmetric, loopless `SimpleGraph` from a decidable boolean
relation on `Fin n`. -/
private def graphOfSymmBool {n : ℕ} (r : Fin n → Fin n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b ↦ r a b = true

/-- Path graph `P_3` (`0 - 1 - 2`) on `Fin 3`. -/
private def motifP3 : SimpleGraph (Fin 3) :=
  graphOfSymmBool fun a b ↦ (a = 0 && b = 1) || (a = 1 && b = 2)

/-- Three canonical chemical-skeleton motifs: edge `K_2`, 2-edge path `P_3`, and triangle `K_3`. -/
private def threeMotifs : Fin 3 → Σ k : ℕ, SimpleGraph (Fin k)
  | ⟨0, _⟩ => ⟨2, (⊤ : SimpleGraph (Fin 2))⟩
  | ⟨1, _⟩ => ⟨3, motifP3⟩
  | ⟨2, _⟩ => ⟨3, (⊤ : SimpleGraph (Fin 3))⟩

/-- Six concrete 4-vertex molecular skeleton graphs: empty `E_4`, single edge `K_2 + 2 K_1`,
path `P_3 + K_1`, star `K_{1,3}`, triangle `K_3 + K_1`, and complete graph `K_4`. -/
private def witnessGraph : Fin 6 → SimpleGraph (Fin 4)
  | ⟨0, _⟩ => (⊥ : SimpleGraph (Fin 4))
  | ⟨1, _⟩ => graphOfSymmBool fun a b ↦ a = 0 && b = 1
  | ⟨2, _⟩ => graphOfSymmBool fun a b ↦ (a = 0 && b = 1) || (a = 1 && b = 2)
  | ⟨3, _⟩ => graphOfSymmBool fun a b ↦ (a = 0 && b = 1) || (a = 0 && b = 2) || (a = 0 && b = 3)
  | ⟨4, _⟩ => graphOfSymmBool fun a b ↦ (a = 0 && b = 1) || (a = 1 && b = 2) || (a = 0 && b = 2)
  | ⟨5, _⟩ => (⊤ : SimpleGraph (Fin 4))

private theorem witnessGraph_injective : Function.Injective witnessGraph := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso
       have h1 := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 1) hij
       have h2 := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 1 2) hij
       have h3 := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 2) hij
       have h4 := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 3) hij
       have h5 := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 2 3) hij
       simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel] at h1 h2 h3 h4 h5)

private theorem k2_isContained_of_adj {G : SimpleGraph (Fin 4)} {u v : Fin 4} (huv : G.Adj u v) :
    (⊤ : SimpleGraph (Fin 2)) ⊑ G := by
  refine ⟨SimpleGraph.Copy.mk ⟨![u, v], ?_⟩ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hab rfl).elim
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab huv.ne
    · exact absurd hab.symm huv.ne
    · rfl

private theorem p3_isContained_of_path {G : SimpleGraph (Fin 4)} {u v w : Fin 4}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) :
    motifP3 ⊑ G := by
  refine ⟨SimpleGraph.Copy.mk ⟨![u, v, w], ?_⟩ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    all_goals simp [motifP3, graphOfSymmBool, SimpleGraph.fromRel] at hab
    · exact huv
    · exact huv.symm
    · exact hvw
    · exact hvw.symm
  · intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd hab huv.ne
      | exact absurd hab.symm huv.ne
      | exact absurd hab hvw.ne
      | exact absurd hab.symm hvw.ne
      | exact absurd hab huw
      | exact absurd hab.symm huw

private theorem k3_isContained_of_triangle {G : SimpleGraph (Fin 4)} {u v w : Fin 4}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ G := by
  refine ⟨SimpleGraph.Copy.mk ⟨![u, v, w], ?_⟩ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact huv
    · exact huw
    · exact huv.symm
    · exact (hab rfl).elim
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact (hab rfl).elim
  · intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd hab huv.ne
      | exact absurd hab.symm huv.ne
      | exact absurd hab hvw.ne
      | exact absurd hab.symm hvw.ne
      | exact absurd hab huw.ne
      | exact absurd hab.symm huw.ne

private theorem not_k3_of_two_coloring {G : SimpleGraph (Fin 4)} (col : Fin 4 → Bool)
    (hcol : ∀ a b, G.Adj a b → col a ≠ col b) : ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ G := by
  rintro ⟨c⟩
  have h01 : col (c 0) ≠ col (c 1) := hcol _ _ (c.toHom.map_rel (by decide))
  have h12 : col (c 1) ≠ col (c 2) := hcol _ _ (c.toHom.map_rel (by decide))
  have h02 : col (c 0) ≠ col (c 2) := hcol _ _ (c.toHom.map_rel (by decide))
  cases h0 : col (c 0) <;> cases h1 : col (c 1) <;> cases h2 : col (c 2) <;> simp_all

private theorem not_p3_witnessGraph1 : ¬ motifP3 ⊑ witnessGraph 1 := by
  rintro ⟨c⟩
  have h01 : (witnessGraph 1).Adj (c 0) (c 1) :=
    c.toHom.map_rel (by simp [motifP3, graphOfSymmBool, SimpleGraph.fromRel])
  have h12 : (witnessGraph 1).Adj (c 1) (c 2) :=
    c.toHom.map_rel (by simp [motifP3, graphOfSymmBool, SimpleGraph.fromRel])
  have h02 : c 0 ≠ c 2 := fun h ↦ absurd (c.injective h) (by decide)
  generalize c 0 = v0, c 1 = v1, c 2 = v2 at h01 h12 h02
  fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;>
    simp_all [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]

private theorem generalMotifFingerprint_apply_eq_false_iff {fl : ℕ}
    (motifs : Fin fl → Σ k : ℕ, SimpleGraph (Fin k))
    {V : Type*} (G : SimpleGraph V) (i : Fin fl) :
    generalMotifFingerprint motifs G i = false ↔ ¬ (motifs i).2 ⊑ G := by
  rw [← Bool.not_eq_true, generalMotifFingerprint_apply_eq_true_iff]

private theorem fp_witnessGraph_0 :
    generalMotifFingerprint threeMotifs (witnessGraph 0) = ![false, false, false] := by
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 0) 0 = false
    rw [generalMotifFingerprint_apply_eq_false_iff]
    rintro ⟨c⟩
    exact c.toHom.map_rel (a := (0 : Fin 2)) (b := (1 : Fin 2)) (by simp [threeMotifs])
  | 1, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 0) 1 = false
    rw [generalMotifFingerprint_apply_eq_false_iff]
    rintro ⟨c⟩
    exact c.toHom.map_rel (a := (0 : Fin 3)) (b := (1 : Fin 3))
      (by simp [threeMotifs, motifP3, graphOfSymmBool, SimpleGraph.fromRel])
  | 2, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 0) 2 = false
    rw [generalMotifFingerprint_apply_eq_false_iff]
    rintro ⟨c⟩
    exact c.toHom.map_rel (a := (0 : Fin 3)) (b := (1 : Fin 3)) (by simp [threeMotifs])

private theorem fp_witnessGraph_1 :
    generalMotifFingerprint threeMotifs (witnessGraph 1) = ![true, false, false] := by
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 1) 0 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact k2_isContained_of_adj (u := 0) (v := 1)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
  | 1, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 1) 1 = false
    rw [generalMotifFingerprint_apply_eq_false_iff]
    exact not_p3_witnessGraph1
  | 2, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 1) 2 = false
    rw [generalMotifFingerprint_apply_eq_false_iff]
    refine not_k3_of_two_coloring ![false, true, false, true] fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp_all [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]

private theorem fp_witnessGraph_2 :
    generalMotifFingerprint threeMotifs (witnessGraph 2) = ![true, true, false] := by
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 2) 0 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact k2_isContained_of_adj (u := 0) (v := 1)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
  | 1, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 2) 1 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact p3_isContained_of_path (u := 0) (v := 1) (w := 2)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]) (by decide)
  | 2, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 2) 2 = false
    rw [generalMotifFingerprint_apply_eq_false_iff]
    refine not_k3_of_two_coloring ![false, true, false, true] fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp_all [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]

private theorem fp_witnessGraph_3 :
    generalMotifFingerprint threeMotifs (witnessGraph 3) = ![true, true, false] := by
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 3) 0 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact k2_isContained_of_adj (u := 0) (v := 1)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
  | 1, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 3) 1 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact p3_isContained_of_path (u := 1) (v := 0) (w := 2)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]) (by decide)
  | 2, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 3) 2 = false
    rw [generalMotifFingerprint_apply_eq_false_iff]
    refine not_k3_of_two_coloring ![true, false, false, false] fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp_all [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]

private theorem fp_witnessGraph_4 :
    generalMotifFingerprint threeMotifs (witnessGraph 4) = ![true, true, true] := by
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 4) 0 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact k2_isContained_of_adj (u := 0) (v := 1)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
  | 1, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 4) 1 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact p3_isContained_of_path (u := 0) (v := 1) (w := 2)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]) (by decide)
  | 2, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 4) 2 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact k3_isContained_of_triangle (u := 0) (v := 1) (w := 2)
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel])

private theorem fp_witnessGraph_5 :
    generalMotifFingerprint threeMotifs (witnessGraph 5) = ![true, true, true] := by
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 5) 0 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact k2_isContained_of_adj (u := 0) (v := 1) (by simp [witnessGraph])
  | 1, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 5) 1 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact p3_isContained_of_path (u := 0) (v := 1) (w := 2)
      (by simp [witnessGraph]) (by simp [witnessGraph]) (by decide)
  | 2, _ =>
    change generalMotifFingerprint threeMotifs (witnessGraph 5) 2 = true
    rw [generalMotifFingerprint_apply_eq_true_iff]
    exact k3_isContained_of_triangle (u := 0) (v := 1) (w := 2)
      (by simp [witnessGraph]) (by simp [witnessGraph]) (by simp [witnessGraph])

private def witnessFpList : List (Fingerprint 3) :=
  [![false, false, false], ![true, false, false], ![true, true, false], ![true, true, true]]

private def witnessFpFinset : Finset (Fingerprint 3) :=
  witnessFpList.toFinset

private theorem witnessFpFinset_card : witnessFpFinset.card = 4 := by
  decide

private theorem canonicalFingerprintList_witnessFpFinset :
    canonicalFingerprintList witnessFpFinset = witnessFpList := by
  dsimp only [canonicalFingerprintList, witnessFpFinset]
  exact (List.toFinset_sort (r := fingerprintOrder (fl := 3)) (by decide)).mpr (by decide)

private theorem witnessTree_leaves_for_triangle :
    findInSubtreeVisitedLeaves
        (buildTree (canonicalFingerprintList witnessFpFinset) 3)
        ![true, true, true] = 1 := by
  rw [canonicalFingerprintList_witnessFpFinset]
  decide

private theorem witnessGraph2_isContained_witnessGraph5 :
    witnessGraph 2 ⊑ witnessGraph 5 :=
  SimpleGraph.IsContained.of_le fun _ _ hab ↦ hab.ne

private theorem witnessGraph2_adj_cases {u v : Fin 4} (h : (witnessGraph 2).Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 2 ∧ v = 1) := by
  fin_cases u <;> fin_cases v <;>
    simp_all [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]

private theorem witnessGraph3_not_isContained_witnessGraph2 :
    ¬ witnessGraph 3 ⊑ witnessGraph 2 := by
  rintro ⟨c⟩
  have h1 := witnessGraph2_adj_cases
    (c.toHom.map_rel (a := (0 : Fin 4)) (b := (1 : Fin 4))
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]))
  have h2 := witnessGraph2_adj_cases
    (c.toHom.map_rel (a := (0 : Fin 4)) (b := (2 : Fin 4))
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]))
  have h3 := witnessGraph2_adj_cases
    (c.toHom.map_rel (a := (0 : Fin 4)) (b := (3 : Fin 4))
      (by simp [witnessGraph, graphOfSymmBool, SimpleGraph.fromRel]))
  have h12 : c 1 ≠ c 2 := fun h ↦ absurd (c.injective h) (by decide)
  have h13 : c 1 ≠ c 3 := fun h ↦ absurd (c.injective h) (by decide)
  have h23 : c 2 ≠ c 3 := fun h ↦ absurd (c.injective h) (by decide)
  rcases h1 with ⟨hu0, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv1⟩
  · rcases h2 with ⟨_, hv2⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
    · exact h12 (hv1.trans hv2.symm)
    · exact absurd (hu0.symm.trans h01) (by decide)
    · exact absurd (hu0.symm.trans h02) (by decide)
  · rcases h2 with ⟨h10, _⟩ | ⟨_, hv2⟩ | ⟨h12', _⟩
    · exact absurd (hu1.symm.trans h10) (by decide)
    · rcases h3 with ⟨h10, _⟩ | ⟨_, hv3⟩ | ⟨h12', _⟩
      · exact absurd (hu1.symm.trans h10) (by decide)
      · rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> rcases hv3 with hv3 | hv3
        · exact h12 (hv1.trans hv2.symm)
        · exact h12 (hv1.trans hv2.symm)
        · exact h13 (hv1.trans hv3.symm)
        · exact h23 (hv2.trans hv3.symm)
        · exact h23 (hv2.trans hv3.symm)
        · exact h13 (hv1.trans hv3.symm)
        · exact h12 (hv1.trans hv2.symm)
        · exact h12 (hv1.trans hv2.symm)
      · exact absurd (hu1.symm.trans h12') (by decide)
    · exact absurd (hu1.symm.trans h12') (by decide)
  · rcases h2 with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, hv2⟩
    · exact absurd (hu2.symm.trans h20) (by decide)
    · exact absurd (hu2.symm.trans h21) (by decide)
    · exact h12 (hv1.trans hv2.symm)

/-- Unconditional joint non-vacuity witness on a genuine 6-graph chemical-skeleton database
over `SimpleGraph (Fin 4)` with `fl = 3` structural motifs (`K_2`, `P_3`, `K_3`) and a depth-3
BallTree (`4` leaves, `7` nodes). It jointly inhabits:
- `db.card = 6` and `(db.image fp).card = 4` (non-injective fingerprints with genuine filter
  false positives: `P_3 + K_1` passes the filter for query `K_{1,3}` and is rejected by
  verification);
- `IsMonotoneFingerprint fp SimpleGraph.IsContained`;
- `t.CentroidInvariant`, `t.IsCompleteOfDepth 3`, `t.leafCount = 4`, `t.nodeCount = 7`, and
  `t.allFingerprintSet = db.image fp`;
- exact Algorithm 2 correctness `findMetaStructures = {m' ∈ db | q ⊑ m'}`; and
- strict BallTree pruning (`findInSubtreeVisitedLeaves t (fp q) = 1 < 4 = t.leafCount`). -/
theorem joint_nonvacuity_graph_substructure_search :
    ∃ (db : Finset (SimpleGraph (Fin 4)))
      (fp : SimpleGraph (Fin 4) → Fingerprint 3)
      (t : BallTree 3),
      db.card = 6 ∧
      (db.image fp).card = 4 ∧
      IsMonotoneFingerprint fp SimpleGraph.IsContained ∧
      t.CentroidInvariant ∧
      t.IsCompleteOfDepth 3 ∧
      t.leafCount = 4 ∧
      t.nodeCount = 7 ∧
      t.allFingerprintSet = db.image fp ∧
      (∀ [DecidableEq (SimpleGraph (Fin 4))]
        [DecidableRel (SimpleGraph.IsContained (V := Fin 4) (W := Fin 4))]
        (q : SimpleGraph (Fin 4)),
        findMetaStructures db fp SimpleGraph.IsContained t q =
          db.filter fun m' ↦ q ⊑ m') ∧
      (∃ m₁ ∈ db, ∃ m₂ ∈ db, fp m₁ ≤ fp m₂ ∧ ¬ m₁ ⊑ m₂) ∧
      (∃ q ∈ db, findInSubtreeVisitedLeaves t (fp q) = 1 ∧ 1 < t.leafCount) := by
  let db : Finset (SimpleGraph (Fin 4)) :=
    Finset.univ.map ⟨witnessGraph, witnessGraph_injective⟩
  let fp : SimpleGraph (Fin 4) → Fingerprint 3 := generalMotifFingerprint threeMotifs
  let t : BallTree 3 := buildDatabaseTree db fp 3
  have himg : db.image fp = witnessFpFinset := by
    ext f
    simp only [db, Finset.mem_image, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [fp]
      fin_cases i
      · simp [fp_witnessGraph_0, witnessFpFinset, witnessFpList]
      · simp [fp_witnessGraph_1, witnessFpFinset, witnessFpList]
      · simp [fp_witnessGraph_2, witnessFpFinset, witnessFpList]
      · simp [fp_witnessGraph_3, witnessFpFinset, witnessFpList]
      · simp [fp_witnessGraph_4, witnessFpFinset, witnessFpList]
      · simp [fp_witnessGraph_5, witnessFpFinset, witnessFpList]
    · intro hf
      simp only [witnessFpFinset, witnessFpList, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact ⟨0, by dsimp only [fp]; exact fp_witnessGraph_0⟩
      · exact ⟨1, by dsimp only [fp]; exact fp_witnessGraph_1⟩
      · exact ⟨2, by dsimp only [fp]; exact fp_witnessGraph_2⟩
      · exact ⟨4, by dsimp only [fp]; exact fp_witnessGraph_4⟩
  refine ⟨db, fp, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [db]
  · rw [himg, witnessFpFinset_card]
  · exact generalMotifFingerprint_isMonotone threeMotifs (Fin 4)
  · exact buildDatabaseTree_centroidInvariant db fp 3
  · exact buildDatabaseTree_isCompleteOfDepth db fp (by omega)
  · exact (buildDatabaseTree_isCompleteOfDepth db fp (by omega)).leafCount_eq
  · exact (buildDatabaseTree_isCompleteOfDepth db fp (by omega)).nodeCount_eq
  · exact buildDatabaseTree_allFingerprintSet db fp 3
  · intro _ _ q
    exact findMetaStructures_buildDatabaseTree_eq_superstructures db
      (generalMotifFingerprint_isMonotone threeMotifs (Fin 4)) 3 q
  · refine ⟨witnessGraph 3, ?_, witnessGraph 2, ?_, ?_, witnessGraph3_not_isContained_witnessGraph2⟩
    · exact Finset.mem_map.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · simp only [fp, fp_witnessGraph_3, fp_witnessGraph_2]
      exact le_rfl
  · refine ⟨witnessGraph 4, Finset.mem_map.mpr ⟨4, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · simp only [t, buildDatabaseTree, himg, fp, fp_witnessGraph_4]
      exact witnessTree_leaves_for_triangle
    · rw [(buildDatabaseTree_isCompleteOfDepth db fp (by omega)).leafCount_eq]
      decide

/-- Formal witness to the argument-order discrepancy between the prose in `main.tex:162-163`
(which describes verifying `SubStructure(M', M)`, i.e. whether `M'` is a substructure of `M`)
and Algorithm 2 (`alg:FindMetaStructures`, `main.tex:193-197`, which verifies
`SubStructure(M, M')` for superstructures of `M`). On the 6-graph database with monotone motif
fingerprints, filtering by `fp(M) ≤ fp(M')` excludes the strict substructure `P_3 + K_1` of
`K_4`, so evaluating the reversed predicate on `candidateSuperstructures` disagrees with
`{m' ∈ db | m' ⊑ K_4}`. -/
theorem prose_reversed_substructure_misses_strict_substructure :
    ∃ (db : Finset (SimpleGraph (Fin 4)))
      (fp : SimpleGraph (Fin 4) → Fingerprint 3)
      (t : BallTree 3)
      (query sub : SimpleGraph (Fin 4)),
      IsMonotoneFingerprint fp SimpleGraph.IsContained ∧
      t.CentroidInvariant ∧
      t.allFingerprintSet = db.image fp ∧
      sub ∈ db ∧
      sub ⊑ query ∧
      ∀ [DecidableEq (SimpleGraph (Fin 4))],
        sub ∉ candidateSuperstructures db fp t query := by
  let db : Finset (SimpleGraph (Fin 4)) :=
    Finset.univ.map ⟨witnessGraph, witnessGraph_injective⟩
  let fp : SimpleGraph (Fin 4) → Fingerprint 3 := generalMotifFingerprint threeMotifs
  let t : BallTree 3 := buildDatabaseTree db fp 3
  refine ⟨db, fp, t, witnessGraph 5, witnessGraph 2,
    generalMotifFingerprint_isMonotone threeMotifs (Fin 4),
    buildDatabaseTree_centroidInvariant db fp 3,
    buildDatabaseTree_allFingerprintSet db fp 3,
    Finset.mem_map.mpr ⟨2, Finset.mem_univ _, rfl⟩,
    witnessGraph2_isContained_witnessGraph5, ?_⟩
  intro _ hmem
  rw [candidateSuperstructures_buildDatabaseTree_eq_exhaustive, Finset.mem_filter] at hmem
  have hle : fp (witnessGraph 5) ≤ fp (witnessGraph 2) := hmem.2
  simp only [fp, fp_witnessGraph_5, fp_witnessGraph_2] at hle
  have hbit := hle 2
  have hnt : ¬ (true : Bool) ≤ false := by decide
  exact hnt hbit

end Papers.arxiv_2310_02022
