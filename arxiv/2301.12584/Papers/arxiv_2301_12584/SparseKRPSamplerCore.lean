module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bharadwaj, Osman Asif Malik, Riley
   Murray, Laura Grigori, Aydin Buluc, James Demmel, "Fast Exact Leverage Score Sampling from
   Khatri-Rao Products with Applications to Tensor Decomposition", arXiv:2301.12584,
   https://arxiv.org/abs/2301.12584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12584.KRPSampler
public import Papers.arxiv_2301_12584.SparseSampler

import Mathlib.Tactic.FinCases

/-!
# Sparse-Input Khatri-Rao Sampler Core: Construction, Updates, Subfamily & Low-Memory Sampling

This module defines the end-to-end sparse-input Khatri-Rao leverage-score sampler `SparseKRPSampler`
(Appendix A.8 Corollary A.1, Bharadwaj, Malik, Murray, Grigori,
Buluc, and Demmel, `arXiv:2301.12584`) and proves exactness of all sampling and dynamic update
operations under standard Lean axioms:

1. **Construction, zero-leak factor Gram extraction, and mode restriction (`SparseKRPSampler`,
   `constructSparseKRPSampler`, `SparseKRPSampler.factorGram`,
   `SparseKRPSampler.singleLeaf_gram_ops_le`, `SparseKRPSampler.reindexModes`,
   `SparseKRPSampler.restrictSubfamily`)**: constructs `Z j = buildSparseRowSampler (U j) ...` for
   each factor `j`, extracts `G_j = U_jᵀ U_j` from cached `rootGram` when `1 < L_j` or in
   `2 R nnz(U_j) ≤ 2 R^3` scratch when `rootGram = none` (zero stored Gram matrices), and supports
   `O(1)` tree reuse on mode subfamilies.
2. **Dynamic full-factor and path-based single-entry updates (`SparseKRPSampler.updateFactor`,
   `SparseKRPSampler.updateEntry`, `SparseKRPSampler.updateEntry_of_no_overflow`)**: wires
   `updateEntry` directly to root-to-leaf `SparseRowSampler.updateEntry` (Algorithm 5) with leaf
   capacity preservation on existing-nonzero or zeroing updates.
3. **Two-stage spectral conditional, batch, low-memory, subfamily, and leave-one-out sampling
   (`SparseKRPSampler.stage1Sampler`, `SparseKRPSampler.sampleMode`,
   `SparseKRPSampler.sampleBatch`, `SparseKRPSampler.sampleBatchLowMem`,
   `SparseKRPSampler.sampleSubfamilyBatch`, `SparseKRPSampler.sampleLeaveOneOutBatch`)**: wires
   first-stage `E_k` to `ks.factorGram k`, proves exact Lebesgue pushforward to
   `(rowLeveragePMF hA).toMeasure` and `Measure.pi`, proves pointwise equivalence of the `O(R^3)`-
   scratch loop-interchanged batch sampler, and establishes leave-one-out pushforward exactness for
   sketched CP-ALS.

## Main declarations

- `Papers.arxiv_2301_12584.SparseKRPSampler`, `constructSparseKRPSampler`,
  `SparseKRPSampler.reindexModes`, `SparseKRPSampler.restrictSubfamily`,
  `SparseKRPSampler.updateFactor`, `SparseKRPSampler.updateEntry`,
  `SparseKRPSampler.updateEntry_of_no_overflow`, `SparseKRPSampler.factorGram`,
  `SparseKRPSampler.factorGram_eq_krpFactorGram`, `SparseKRPSampler.singleLeaf_gram_ops_le`.
- `Papers.arxiv_2301_12584.SparseKRPSampler.stage1Sampler`, `SparseKRPSampler.sampleMode`,
  `SparseKRPSampler.sampleState`, `SparseKRPSampler.samplePrefix`, `SparseKRPSampler.sampleOne`,
  `SparseKRPSampler.sampleBatch`, `SparseKRPSampler.sampleBatchLowMem`,
  `SparseKRPSampler.sampleBatchLowMem_eq_sampleBatch`, `SparseKRPSampler.sampleSubfamilyBatch`,
  `SparseKRPSampler.sampleLeaveOneOutBatch`.

## Source correspondence

- `neurips_2023.tex`, Section 1 (Theorem 1.1, lines 194–203),
  Appendix A.6 (lines 1411–1520), Appendix A.7 (Algorithm 5 `UpdateSampler`, lines 1521–1562),
  and Appendix A.8 (Corollary A.1, lines 1563–1664).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2301_12584

local instance instIsProbabilityMeasureUnitIntervalCore :
    IsProbabilityMeasure unitIntervalMeasure :=
  isProbabilityMeasure_unitIntervalMeasure

local instance instIsProbabilityMeasureKrpPairCore :
    IsProbabilityMeasure krpPairMeasure :=
  isProbabilityMeasure_krpPairMeasure

local instance instIsProbabilityMeasureKrpSampleCore (N : ℕ) :
    IsProbabilityMeasure (krpSampleMeasure N) :=
  isProbabilityMeasure_krpSampleMeasure N

private lemma measurable_of_finite_dom_core {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-! ### 1. `SparseKRPSampler` Data Structure, Construction, Updates, and Zero-Leak Gram -/

/-- End-to-end sparse-input Khatri-Rao leverage sampling data structure maintaining one
`SparseRowSampler (I j) R` (`Y = Matrix.of 1`) for each sparse input factor `U j`. -/
@[ext]
structure SparseKRPSampler {N : ℕ} (I : Fin N → ℕ) (R : ℕ) where
  /-- Input sparse factor matrices `U j ∈ ℝ^{I_j × R}`. -/
  U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ
  /-- Positive column count `0 < R`. -/
  hR : 0 < R
  /-- Positive row count `0 < I j` for every mode `j`. -/
  hI : ∀ j : Fin N, 0 < I j
  /-- Per-factor sparse segment-tree row samplers `Z j` parameterized by `Y = Matrix.of 1`. -/
  Z : ∀ j : Fin N, SparseRowSampler (I j) R
  /-- Consistency invariant identifying `(Z j).U` with `U j` for every mode `j`. -/
  hZ_U : ∀ j : Fin N, (Z j).U = U j

/-- Constructs a `SparseKRPSampler I R` by calling `buildSparseRowSampler (U j) (hI j) hR` for
each sparse factor matrix `j : Fin N`. -/
noncomputable def constructSparseKRPSampler {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) : SparseKRPSampler I R where
  U := U
  hR := hR
  hI := hI
  Z j := buildSparseRowSampler (U j) (hI j) hR
  hZ_U j := buildSparseRowSampler_U (U j) (hI j) hR

/-- Factor matrices stored in `constructSparseKRPSampler U hI hR` equal `U`. -/
@[simp, grind =]
theorem constructSparseKRPSampler_U {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) :
    (constructSparseKRPSampler U hI hR).U = U := by rfl

/-- Mode-`j` sparse row sampler of `constructSparseKRPSampler U hI hR` equals
`buildSparseRowSampler (U j) (hI j) hR`. -/
@[simp, grind =]
theorem constructSparseKRPSampler_Z {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) (j : Fin N) :
    (constructSparseKRPSampler U hI hR).Z j = buildSparseRowSampler (U j) (hI j) hR := by rfl

/-- Segment list of mode `j` in `constructSparseKRPSampler U hI hR` equals
`sparseGreedySegments (U j)`. -/
theorem constructSparseKRPSampler_Z_segments {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) (j : Fin N) :
    ((constructSparseKRPSampler U hI hR).Z j).segments = sparseGreedySegments (U j) :=
  buildSparseRowSampler_segments (U j) (hI j) hR

/-- Segment tree of mode `j` in `constructSparseKRPSampler U hI hR` equals
`buildSparseSegTree (U j) (hI j) hR`. -/
theorem constructSparseKRPSampler_Z_tree {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) (j : Fin N) :
    ((constructSparseKRPSampler U hI hR).Z j).tree = buildSparseSegTree (U j) (hI j) hR :=
  buildSparseRowSampler_tree (U j) (hI j) hR

/-- Reindexes or restricts a `SparseKRPSampler` along `f : Fin M → Fin N` in `O(1)` without
rebuilding any `SparseRowSampler`. -/
def SparseKRPSampler.reindexModes {N M R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (f : Fin M → Fin N) : SparseKRPSampler (I ∘ f) R where
  U m := ks.U (f m)
  hR := ks.hR
  hI m := ks.hI (f m)
  Z m := ks.Z (f m)
  hZ_U m := ks.hZ_U (f m)

/-- Factor matrices of `ks.reindexModes f` are `fun m ↦ ks.U (f m)`. -/
@[simp, grind =]
theorem SparseKRPSampler.reindexModes_U {N M R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (f : Fin M → Fin N) :
    (ks.reindexModes f).U = fun m ↦ ks.U (f m) := by rfl

/-- Restricts `ks : SparseKRPSampler I R` to any injected mode subfamily `e : Fin M ↪ Fin N` in
`O(1)` without rebuilding any `SparseRowSampler`. -/
def SparseKRPSampler.restrictSubfamily {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N) :
    SparseKRPSampler (fun m ↦ I (e m)) R where
  U := subfamilyFactors ks.U e
  hR := ks.hR
  hI m := ks.hI (e m)
  Z m := ks.Z (e m)
  hZ_U m := (ks.hZ_U (e m)).trans (subfamilyFactors_apply ks.U e m).symm

/-- Factor matrices of `ks.restrictSubfamily e` equal `subfamilyFactors ks.U e`. -/
@[simp, grind =]
theorem SparseKRPSampler.restrictSubfamily_U {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N) :
    (ks.restrictSubfamily e).U = subfamilyFactors ks.U e := by rfl

/-- Mode-`m` sampler of `ks.restrictSubfamily e` equals `ks.Z (e m)`. -/
@[simp, grind =]
theorem SparseKRPSampler.restrictSubfamily_Z {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N) (m : Fin M) :
    (ks.restrictSubfamily e).Z m = ks.Z (e m) := by rfl

/-- Updates factor `j` of `ks` to `U_new`, rebuilding only mode `j`'s sparse row sampler while
preserving `ks.Z k` for all `k ≠ j`. -/
noncomputable def SparseKRPSampler.updateFactor {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    SparseKRPSampler I R where
  U := Function.update ks.U j U_new
  hR := ks.hR
  hI := ks.hI
  Z := Function.update ks.Z j (buildSparseRowSampler U_new (ks.hI j) ks.hR)
  hZ_U k := by
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, Function.update_self, buildSparseRowSampler_U]
    · simp [Function.update_of_ne hk, ks.hZ_U k]

/-- Factor family of `ks.updateFactor j U_new` equals `Function.update ks.U j U_new`. -/
@[simp, grind =]
theorem SparseKRPSampler.updateFactor_U {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    (ks.updateFactor j U_new).U = Function.update ks.U j U_new := by rfl

/-- Mode-`j` sparse row sampler after `ks.updateFactor j U_new`. -/
@[simp, grind =]
theorem SparseKRPSampler.updateFactor_Z_self {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    (ks.updateFactor j U_new).Z j = buildSparseRowSampler U_new (ks.hI j) ks.hR := by
  rw [show (ks.updateFactor j U_new).Z =
    Function.update ks.Z j (buildSparseRowSampler U_new (ks.hI j) ks.hR) from rfl,
    Function.update_self]

/-- Updating factor `j` leaves `ks.Z k` untouched for every mode `k ≠ j`. -/
theorem SparseKRPSampler.updateFactor_Z_of_ne {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {j k : Fin N} (hk : k ≠ j)
    (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    (ks.updateFactor j U_new).Z k = ks.Z k := by
  rw [show (ks.updateFactor j U_new).Z =
    Function.update ks.Z j (buildSparseRowSampler U_new (ks.hI j) ks.hR) from rfl,
    Function.update_of_ne hk]

/-- Single-entry dynamic update on `ks : SparseKRPSampler I R` (Algorithm 5): updates entry `(r, c)`
of factor `j` to `u_hat` via in-place path update `(ks.Z j).updateEntry r c u_hat` whenever leaf
capacity `≤ R ^ 2` holds, leaving all other modes `k ≠ j` untouched. -/
noncomputable def SparseKRPSampler.updateEntry {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    SparseKRPSampler I R where
  U := Function.update ks.U j (matrixUpdateEntry (ks.U j) r c u_hat)
  hR := ks.hR
  hI := ks.hI
  Z := Function.update ks.Z j ((ks.Z j).updateEntry r c u_hat)
  hZ_U k := by
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, Function.update_self, SparseRowSampler.updateEntry_U, ks.hZ_U k]
    · simp [Function.update_of_ne hk, ks.hZ_U k]

/-- Factor family of `ks.updateEntry j r c u_hat`. -/
@[simp, grind =]
theorem SparseKRPSampler.updateEntry_U {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntry j r c u_hat).U =
      Function.update ks.U j (matrixUpdateEntry (ks.U j) r c u_hat) := by rfl

/-- Mode-`j` sparse row sampler after `ks.updateEntry j r c u_hat`. -/
@[simp, grind =]
theorem SparseKRPSampler.updateEntry_Z_self {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntry j r c u_hat).Z j = (ks.Z j).updateEntry r c u_hat := by
  rw [show (ks.updateEntry j r c u_hat).Z =
    Function.update ks.Z j ((ks.Z j).updateEntry r c u_hat) from rfl, Function.update_self]

/-- Single-entry update on factor `j` leaves `ks.Z k` untouched for every mode `k ≠ j`. -/
theorem SparseKRPSampler.updateEntry_Z_of_ne {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {j k : Fin N} (hk : k ≠ j)
    (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntry j r c u_hat).Z k = ks.Z k := by
  rw [show (ks.updateEntry j r c u_hat).Z =
    Function.update ks.Z j ((ks.Z j).updateEntry r c u_hat) from rfl, Function.update_of_ne hk]

/-- When `ks.U j r c ≠ 0 ∨ u_hat = 0`, `ks.updateEntry j r c u_hat` performs an in-place
root-to-leaf path update on `ks.Z j` preserving tree depth, leaf count, and segments. -/
theorem SparseKRPSampler.updateEntry_of_no_overflow {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ)
    (hno : ks.U j r c ≠ 0 ∨ u_hat = 0) :
    let Z' := (ks.updateEntry j r c u_hat).Z j
    Z'.tree = (ks.Z j).tree.updateEntry (ks.Z j).U r c u_hat ∧
    Z'.rootGram = (ks.Z j).rootGram.map (· + rankTwoEntryDelta (ks.Z j).U r c u_hat) ∧
    Z'.tree.depth = (ks.Z j).tree.depth ∧
    Z'.tree.leafCount = (ks.Z j).tree.leafCount ∧
    Z'.segments = (ks.Z j).segments := by
  have hno' : (ks.Z j).U r c ≠ 0 ∨ u_hat = 0 := by rwa [ks.hZ_U j]
  simpa only [SparseKRPSampler.updateEntry_Z_self] using
    (ks.Z j).updateEntry_of_no_overflow r c u_hat hno'

/-- Obtains the factor Gram matrix `G_j = U_jᵀ U_j` during `KRPSample`: reads the cached
`rootGram` when `(ks.Z j).rootGram = some G` (`1 < L_j`), or accumulates nonzero row outer
products over `(ks.Z j).leafRows` in scratch space when `rootGram = none` (`L_j = 1`). -/
noncomputable def SparseKRPSampler.factorGram {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) : Matrix (Fin R) (Fin R) ℝ :=
  match (ks.Z j).rootGram with
  | some G => G
  | none => ((ks.Z j).leafRows.flatten.map fun s ↦ Matrix.vecMulVec (ks.U j s) (ks.U j s)).sum

/-- Definitional expansion of `SparseKRPSampler.factorGram`. -/
theorem SparseKRPSampler.factorGram_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) :
    ks.factorGram j =
      match (ks.Z j).rootGram with
      | some G => G
      | none =>
        ((ks.Z j).leafRows.flatten.map fun s ↦ Matrix.vecMulVec (ks.U j s) (ks.U j s)).sum := by rfl

/-- `ks.factorGram j` recovers `krpFactorGram ks.U j = (U j)ᵀ * U j` in both the multi-leaf
(`rootGram = some G`) and single-leaf (`rootGram = none`) regimes. -/
theorem SparseKRPSampler.factorGram_eq_krpFactorGram {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) :
    ks.factorGram j = krpFactorGram ks.U j := by
  classical
  rw [SparseKRPSampler.factorGram_def]
  rcases hrg : (ks.Z j).rootGram with _ | G
  · have hic0 : (ks.Z j).tree.internalCount = 0 := (ks.Z j).rootGram_none_iff.mp hrg
    rcases htree : (ks.Z j).tree with ⟨lo, hi, rows⟩ | ⟨lo, mid, hi, leftGram, l, r⟩
    · have hlo := (ks.Z j).root_lo
      have hhi := (ks.Z j).root_hi
      rw [htree, SparseSegTree.leaf_lo] at hlo
      rw [htree, SparseSegTree.leaf_hi] at hhi
      have hleaf : (ks.Z j).leafRows = [sparseLeafRows (ks.U j) 0 (I j)] := by
        rw [SparseRowSampler.leafRows_eq, SparseRowSampler.segments_def, htree,
          SparseSegTree.leaf_collectSegments, List.map_singleton, hlo, hhi, ks.hZ_U j]
      dsimp only
      rw [hleaf, List.flatten_singleton,
        ← List.sum_toFinset _ (sparseLeafRows_nodup (ks.U j) 0 (I j)),
        krpFactorGram_eq_sum_vecMulVec]
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      rw [List.mem_toFinset, mem_sparseLeafRows] at hs
      have hnz : ¬ (0 < rowNnz (ks.U j) s) := fun h ↦ hs ⟨Nat.zero_le _, s.2, h⟩
      have hz : ∀ r : Fin R, ks.U j s r = 0 :=
        (rowNnz_eq_zero_iff (ks.U j) s).mp (Nat.eq_zero_of_not_pos hnz)
      ext r₁ r₂
      simp [Matrix.vecMulVec_apply, hz]
    · rw [htree, SparseSegTree.node_internalCount] at hic0
      omega
  · rw [(ks.Z j).rootGram_eq_transpose_mul_self hrg, ks.hZ_U j, ← krpFactorGram_def]

/-- Positive semidefiniteness of `ks.factorGram j`. -/
theorem SparseKRPSampler.factorGram_posSemidef {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) : (ks.factorGram j).PosSemidef := by
  rw [ks.factorGram_eq_krpFactorGram j, krpFactorGram_def]
  exact posSemidef_transpose_mul_self (ks.U j)

/-- In the single-leaf regime `(ks.Z j).rootGram = none`, `ks.U j` has at most `R ^ 2`
nonzeros, `(ks.Z j).storageScalars = matrixNnz (ks.U j)` (zero stored Gram matrices), and scratch
Gram accumulation takes `2 * R * matrixNnz (ks.U j) ≤ 2 * R ^ 3` scalar operations. -/
theorem SparseKRPSampler.singleLeaf_gram_ops_le {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (hnone : (ks.Z j).rootGram = none) :
    matrixNnz (ks.U j) ≤ R ^ 2 ∧
      (ks.Z j).storageScalars = matrixNnz (ks.U j) ∧
      2 * R * matrixNnz (ks.U j) ≤ 2 * R ^ 3 := by
  have hs1 := (ks.Z j).singleLeaf_nnz_le hnone
  rw [ks.hZ_U j] at hs1
  have hstor : (ks.Z j).storageScalars = matrixNnz (ks.U j) := by
    rw [SparseRowSampler.storageScalars_def, (ks.Z j).rootGram_none_iff.mp hnone, hnone,
      ks.hZ_U j]
    simp
  refine ⟨hs1.2, hstor, ?_⟩
  calc 2 * R * matrixNnz (ks.U j) ≤ 2 * R * R ^ 2 := Nat.mul_le_mul_left (2 * R) hs1.2
    _ = 2 * R ^ 3 := by ring

/-! ### 2. Two-Stage Sparse Conditional, Sequential, and Batch Sampling -/

/-- First-stage dense `RowSampler R R 1` (`F = 1`) for scaled eigenvectors `√Λ_k V_kᵀ` of
`krpFutureGram ks.U k` weighted by `ks.factorGram k`. -/
noncomputable def SparseKRPSampler.stage1Sampler {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) : RowSampler R R 1 :=
  buildRowSampler
    (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
    (ks.factorGram k)
    (ks.factorGram_posSemidef k)
    Nat.one_pos
    ks.hR

/-- Definitional expansion of `ks.stage1Sampler k`. -/
theorem SparseKRPSampler.stage1Sampler_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) :
    ks.stage1Sampler k =
      buildRowSampler
        (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
        (ks.factorGram k)
        (ks.factorGram_posSemidef k)
        Nat.one_pos
        ks.hR := by rfl

/-- Input matrix of `ks.stage1Sampler k`. -/
@[simp, grind =]
theorem SparseKRPSampler.stage1Sampler_U {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) :
    (ks.stage1Sampler k).U = psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k) :=
  buildRowSampler_U (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
    (ks.factorGram k) (ks.factorGram_posSemidef k) Nat.one_pos ks.hR

/-- Weighting matrix of `ks.stage1Sampler k` equals `ks.factorGram k`. -/
@[simp, grind =]
theorem SparseKRPSampler.stage1Sampler_Y {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) :
    (ks.stage1Sampler k).Y = ks.factorGram k :=
  buildRowSampler_Y (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
    (ks.factorGram k) (ks.factorGram_posSemidef k) Nat.one_pos ks.hR

/-- Weighting matrix of `ks.stage1Sampler k` equals `(ks.U k)ᵀ * ks.U k`. -/
theorem SparseKRPSampler.stage1Sampler_Y_eq {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) :
    (ks.stage1Sampler k).Y = (ks.U k)ᵀ * ks.U k := by
  rw [ks.stage1Sampler_Y, ks.factorGram_eq_krpFactorGram, krpFactorGram_def]

/-- Two-stage mode-`k` draw from `[0, 1) × [0, 1)`: Stage 1 draws eigenvector index `u : Fin R`
from `ks.stage1Sampler k` using `d.1`, and Stage 2 draws row index `t_k : Fin (I k)` from the
sparse segment-tree sampler `ks.Z k` with projected history `r ↦ V_k[r, u] * h r` using `d.2`. -/
noncomputable def SparseKRPSampler.sampleMode {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) (h : Fin R → ℝ) (d : ℝ × ℝ) : Fin (I k) :=
  let hY := krpFutureGram_posSemidef ks.U k
  let u := (ks.stage1Sampler k).querySample h d.1
  sparseQuerySample (ks.Z k) (fun r ↦ psdEigenvectorMatrix hY r u * h r) d.2

/-- Definitional expansion of `SparseKRPSampler.sampleMode`. -/
theorem SparseKRPSampler.sampleMode_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) (h : Fin R → ℝ) (d : ℝ × ℝ) :
    ks.sampleMode k h d =
      let hY := krpFutureGram_posSemidef ks.U k
      let u := (ks.stage1Sampler k).querySample h d.1
      sparseQuerySample (ks.Z k) (fun r ↦ psdEigenvectorMatrix hY r u * h r) d.2 := by rfl

private lemma preimage_sampleMode_singleton {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) (h : Fin R → ℝ) (s : Fin (I k)) :
    ks.sampleMode k h ⁻¹' {s} =
      ⋃ u ∈ (Finset.univ : Finset (Fin R)),
        ((ks.stage1Sampler k).querySample h ⁻¹' {u}) ×ˢ
          (sparseQuerySample (ks.Z k)
            (fun r ↦ psdEigenvectorMatrix (krpFutureGram_posSemidef ks.U k) r u * h r) ⁻¹'
              {s}) := by
  ext ⟨d₁, d₂⟩
  simp [SparseKRPSampler.sampleMode_def]

/-- Measurability of the two-stage single-mode sampling map `ks.sampleMode k h`. -/
theorem SparseKRPSampler.measurable_sampleMode {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) (h : Fin R → ℝ) :
    Measurable (ks.sampleMode k h) := by
  classical
  intro T _
  have hdecomp : ks.sampleMode k h ⁻¹' T =
      ⋃ s ∈ Finset.univ.filter (fun s : Fin (I k) ↦ s ∈ T), ks.sampleMode k h ⁻¹' {s} := by
    ext p; simp
  rw [hdecomp]
  refine Finset.measurableSet_biUnion _ fun s _ ↦ ?_
  rw [preimage_sampleMode_singleton]
  exact Finset.measurableSet_biUnion _ fun u _ ↦ MeasurableSet.prod
    ((ks.stage1Sampler k).measurable_querySample h (measurableSet_singleton u))
    (measurable_sparseQuerySample (ks.Z k) _ (measurableSet_singleton s))

/-- **Single-mode two-stage sparse pushforward identity**: pushing forward `krpPairMeasure` on
`[0, 1)^2` under `ks.sampleMode k h` yields
`(rowDistPMF (krpFutureGram_posSemidef ks.U k) hC).toMeasure`. -/
theorem SparseKRPSampler.map_sampleMode_eq_rowDistPMF {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : Fin N) (h : Fin R → ℝ)
    (hC : 0 < rowNormConst h (ks.U k) (krpFutureGram ks.U k)) :
    krpPairMeasure.map (ks.sampleMode k h) =
      (rowDistPMF (krpFutureGram_posSemidef ks.U k) hC).toMeasure := by
  set hY := krpFutureGram_posSemidef ks.U k
  set hGk := posSemidef_transpose_mul_self (ks.U k)
  have hC1 : 0 < rowNormConst h (psdScaledEigTranspose hY) ((ks.U k)ᵀ * ks.U k) :=
    lt_of_lt_of_eq hC (firstStage_rowNormConst_eq h (ks.U k) hY).symm
  have hC1_E : 0 < rowNormConst h (ks.stage1Sampler k).U (ks.stage1Sampler k).Y := by
    rwa [ks.stage1Sampler_U k, ks.stage1Sampler_Y_eq k]
  apply Measure.ext_of_singleton
  intro s
  rw [Measure.map_apply (ks.measurable_sampleMode k h) (measurableSet_singleton s),
    preimage_sampleMode_singleton]
  let rect (u : Fin R) : Set (ℝ × ℝ) :=
    ((ks.stage1Sampler k).querySample h ⁻¹' {u}) ×ˢ
      (sparseQuerySample (ks.Z k) (fun r ↦ psdEigenvectorMatrix hY r u * h r) ⁻¹' {s})
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R))) rect := by
    intro u₁ _ u₂ _ hne
    change Disjoint (rect u₁) (rect u₂)
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact hne (hp₁.1.symm.trans hp₂.1)
  have hmeas_rect : ∀ u ∈ (Finset.univ : Finset (Fin R)), MeasurableSet (rect u) := fun u _ ↦
    MeasurableSet.prod
      ((ks.stage1Sampler k).measurable_querySample h (measurableSet_singleton u))
      (measurable_sparseQuerySample (ks.Z k) _ (measurableSet_singleton s))
  change krpPairMeasure (⋃ u ∈ (Finset.univ : Finset (Fin R)), rect u) = _
  rw [measure_biUnion_finset hdisj hmeas_rect]
  simp_rw [rect, krpPairMeasure_def, Measure.prod_prod]
  have hstage1 (u : Fin R) :
      unitIntervalMeasure ((ks.stage1Sampler k).querySample h ⁻¹' {u}) = rowDistPMF hGk hC1 u := by
    have hmap := (ks.stage1Sampler k).map_volume_Ico_querySample h hC1_E
    have happ := congrArg (fun ν : Measure (Fin R) ↦ ν {u}) hmap
    rw [← unitIntervalMeasure_def,
      Measure.map_apply ((ks.stage1Sampler k).measurable_querySample h)
        (measurableSet_singleton u),
      PMF.toMeasure_apply_singleton _ u (measurableSet_singleton u)] at happ
    simpa only [rowDistPMF_apply, ks.stage1Sampler_U k, ks.stage1Sampler_Y_eq k] using happ
  rw [PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),
    ← twoStage_bindOnSupport_eq_rowDistPMF hY hC, PMF.bindOnSupport_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hstage1 u]
  split_ifs with hu0
  · rw [hu0, zero_mul, mul_zero]
  · congr 1
    have hC2 := secondStage_rowNormConst_pos_of_mem_support hY hGk hC1 u hu0
    have hC2_Z : 0 < rowNormConst (fun r ↦ psdEigenvectorMatrix hY r u * h r)
        (ks.Z k).U (Matrix.of 1) := by rwa [ks.hZ_U k]
    have hmap2 := map_volume_Ico_sparseQuerySample (ks.Z k)
      (fun r ↦ psdEigenvectorMatrix hY r u * h r) hC2_Z
    have happ2 := congrArg (fun ν : Measure (Fin (I k)) ↦ ν {s}) hmap2
    rw [← unitIntervalMeasure_def,
      Measure.map_apply (measurable_sparseQuerySample (ks.Z k) _) (measurableSet_singleton s),
      PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s)] at happ2
    rw [happ2, rowDistPMF_apply, rowDistPMF_apply, ks.hZ_U k]

/-- Single-mode transition updating `(s_{<k}, h)` to `(s_{<k+1}, h')` using a supplied first-stage
sampler `E_k` and sparse second-stage sampler `ks.Z ⟨k, hk⟩`. -/
noncomputable def SparseKRPSampler.krpStepUpdate {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) : KRPPrefix I (k + 1) × (Fin R → ℝ) :=
  let hY := krpFutureGram_posSemidef ks.U ⟨k, hk⟩
  let u := E_k.querySample st.2 p.1
  let t_k := sparseQuerySample (ks.Z ⟨k, hk⟩) (fun r ↦ psdEigenvectorMatrix hY r u * st.2 r) p.2
  (prefixSnoc hk st.1 t_k, st.2 * ks.U ⟨k, hk⟩ t_k)

/-- Definitional expansion of `SparseKRPSampler.krpStepUpdate`. -/
theorem SparseKRPSampler.krpStepUpdate_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) :
    ks.krpStepUpdate hk E_k st p =
      let hY := krpFutureGram_posSemidef ks.U ⟨k, hk⟩
      let u := E_k.querySample st.2 p.1
      let t_k := sparseQuerySample (ks.Z ⟨k, hk⟩)
        (fun r ↦ psdEigenvectorMatrix hY r u * st.2 r) p.2
      (prefixSnoc hk st.1 t_k, st.2 * ks.U ⟨k, hk⟩ t_k) := by rfl

/-- Sequential `k`-step state `(s_{<k}, h_{<k})` of `SparseKRPSampler` sampling. -/
noncomputable def SparseKRPSampler.sampleState {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) :
    ∀ (k : ℕ), k ≤ N → (Fin N → ℝ × ℝ) → KRPPrefix I k × (Fin R → ℝ)
  | 0, _, _ => (prefixZero, 1)
  | k + 1, hk1, ω =>
    let st := ks.sampleState k (Nat.le_of_succ_le hk1) ω
    ks.krpStepUpdate hk1 (ks.stage1Sampler ⟨k, hk1⟩) st (ω ⟨k, hk1⟩)

/-- Sequential `k`-mode prefix draw `s_{<k} : KRPPrefix I k`. -/
noncomputable def SparseKRPSampler.samplePrefix {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : ℕ) (hk : k ≤ N) (ω : Fin N → ℝ × ℝ) : KRPPrefix I k :=
  (ks.sampleState k hk ω).1

/-- Definitional expansion of `SparseKRPSampler.samplePrefix`. -/
theorem SparseKRPSampler.samplePrefix_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : ℕ) (hk : k ≤ N) (ω : Fin N → ℝ × ℝ) :
    ks.samplePrefix k hk ω = (ks.sampleState k hk ω).1 := by rfl

/-- Running history `(ks.sampleState k hk ω).2` equals
`krpHistory ks.U (ks.samplePrefix k hk ω)`. -/
theorem SparseKRPSampler.sampleState_snd_eq_krpHistory {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : ℕ) (hk : k ≤ N) (ω : Fin N → ℝ × ℝ) :
    (ks.sampleState k hk ω).2 = krpHistory ks.U (ks.samplePrefix k hk ω) := by
  induction k with
  | zero => simp [SparseKRPSampler.samplePrefix_def, SparseKRPSampler.sampleState]
  | succ k ih =>
    simp only [SparseKRPSampler.samplePrefix_def, SparseKRPSampler.sampleState,
      SparseKRPSampler.krpStepUpdate]
    rw [krpHistory_snoc, ← SparseKRPSampler.samplePrefix_def, ih (Nat.le_of_succ_le hk)]

private lemma eq_prefixSnoc_split_core {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s : KRPPrefix I (k + 1)) :
    s = prefixSnoc hk (fun a ↦ s ⟨a.1, Nat.lt_succ_of_lt a.2⟩)
      (s ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) := by
  funext ⟨a, ha⟩
  by_cases hlt : a.1 < k
  · exact (prefixSnoc_lt hk (fun b ↦ s ⟨b.1, Nat.lt_succ_of_lt b.2⟩)
      (s ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) a hlt).symm
  · have ha_eq : k = a.1 := by omega
    have heq : (⟨k, hk⟩ : Fin N) = a := Fin.ext ha_eq
    subst heq
    exact (prefixSnoc_self hk _ _).symm

private lemma prefixSnoc_inj_iff_core {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s₁ s₂ : KRPPrefix I k) (t₁ t₂ : Fin (I ⟨k, hk⟩)) :
    prefixSnoc hk s₁ t₁ = prefixSnoc hk s₂ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  · funext ⟨a, ha⟩
    have h1 := congrFun h ⟨a, Nat.lt_succ_of_lt ha⟩
    rwa [prefixSnoc_lt, prefixSnoc_lt] at h1
  · have h2 := congrFun h ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
    rwa [prefixSnoc_self, prefixSnoc_self] at h2

private lemma samplePrefix_succ_eq {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : ℕ) (hk : k + 1 ≤ N) (ω : Fin N → ℝ × ℝ) :
    ks.samplePrefix (k + 1) hk ω =
      prefixSnoc hk (ks.samplePrefix k (Nat.le_of_succ_le hk) ω)
        (ks.sampleMode ⟨k, hk⟩ (krpHistory ks.U (ks.samplePrefix k (Nat.le_of_succ_le hk) ω))
          (ω ⟨k, hk⟩)) := by
  rw [SparseKRPSampler.samplePrefix_def, SparseKRPSampler.sampleState,
    SparseKRPSampler.krpStepUpdate, SparseKRPSampler.sampleState_snd_eq_krpHistory]
  rfl

private noncomputable def sparsePrefixCylinder {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (s_lt : KRPPrefix I k) (a : Fin N) : Set (ℝ × ℝ) :=
  if ha : a.1 < k then
    ks.sampleMode a
      (krpHistory ks.U (fun b : {b : Fin N // b.1 < a.1} ↦ s_lt ⟨b.1, lt_trans b.2 ha⟩))
      ⁻¹' {s_lt ⟨a, ha⟩}
  else
    Set.univ

private lemma sparsePrefixCylinder_measurableSet {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (s_lt : KRPPrefix I k) (a : Fin N) :
    MeasurableSet (sparsePrefixCylinder ks s_lt a) := by
  unfold sparsePrefixCylinder
  split_ifs with ha
  · exact ks.measurable_sampleMode a _ (measurableSet_singleton _)
  · exact MeasurableSet.univ

private lemma sparsePrefixCylinder_snoc_ne {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (hk : k < N)
    (s_prev : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) {a : Fin N} (hne : a ≠ ⟨k, hk⟩) :
    sparsePrefixCylinder ks (prefixSnoc hk s_prev s_k) a = sparsePrefixCylinder ks s_prev a := by
  have hval_ne : a.1 ≠ k := fun h ↦ hne (Fin.ext h)
  unfold sparsePrefixCylinder
  by_cases ha : a.1 < k
  · have ha1 : a.1 < k + 1 := Nat.lt_succ_of_lt ha
    simp only [ha, ha1, ↓reduceDIte]
    have hhist : (fun b : {b : Fin N // b.1 < a.1} ↦
        prefixSnoc hk s_prev s_k ⟨b.1, lt_trans b.2 ha1⟩) =
        fun b : {b : Fin N // b.1 < a.1} ↦ s_prev ⟨b.1, lt_trans b.2 ha⟩ := by
      funext b; exact prefixSnoc_lt hk s_prev s_k b.1 (lt_trans b.2 ha)
    rw [hhist, prefixSnoc_lt hk s_prev s_k a ha]
  · have ha1 : ¬ (a.1 < k + 1) := by omega
    simp [ha, ha1]

private lemma sparsePrefixCylinder_snoc_self {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (hk : k < N)
    (s_prev : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) :
    sparsePrefixCylinder ks (prefixSnoc hk s_prev s_k) ⟨k, hk⟩ =
      ks.sampleMode ⟨k, hk⟩ (krpHistory ks.U s_prev) ⁻¹' {s_k} := by
  unfold sparsePrefixCylinder
  have hk1 : (⟨k, hk⟩ : Fin N).1 < k + 1 := Nat.lt_succ_self k
  simp only [hk1, ↓reduceDIte]
  have hhist : (fun b : {b : Fin N // b.1 < k} ↦
      prefixSnoc hk s_prev s_k ⟨b.1, lt_trans b.2 hk1⟩) = s_prev := by
    funext b; exact prefixSnoc_lt hk s_prev s_k b.1 b.2
  rw [hhist, prefixSnoc_self hk s_prev s_k]

private lemma preimage_sparseSamplePrefix_eq_pi {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) :
    ∀ (k : ℕ) (hk : k ≤ N) (s_lt : KRPPrefix I k),
      ks.samplePrefix k hk ⁻¹' {s_lt} = Set.univ.pi (sparsePrefixCylinder ks s_lt)
  | 0, _, s_lt => by
    rw [eq_prefixZero s_lt]
    ext d
    simp [SparseKRPSampler.samplePrefix_def, SparseKRPSampler.sampleState, sparsePrefixCylinder]
  | k + 1, hk1, s_lt => by
    have hk : k < N := hk1
    set s_prev : KRPPrefix I k := fun a ↦ s_lt ⟨a.1, Nat.lt_succ_of_lt a.2⟩
    set s_k : Fin (I ⟨k, hk⟩) := s_lt ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
    rw [eq_prefixSnoc_split_core hk s_lt]
    change ks.samplePrefix (k + 1) hk1 ⁻¹' {prefixSnoc hk s_prev s_k} =
      Set.univ.pi (sparsePrefixCylinder ks (prefixSnoc hk s_prev s_k))
    ext d
    have hstep : ks.samplePrefix (k + 1) hk1 d = prefixSnoc hk s_prev s_k ↔
        ks.samplePrefix k hk.le d = s_prev ∧
          ks.sampleMode ⟨k, hk⟩ (krpHistory ks.U s_prev) (d ⟨k, hk⟩) = s_k := by
      rw [samplePrefix_succ_eq ks k hk1 d, prefixSnoc_inj_iff_core]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
    have ih := Set.ext_iff.mp (preimage_sparseSamplePrefix_eq_pi ks k hk.le s_prev) d
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      true_implies] at ih ⊢
    rw [hstep, ih]
    constructor
    · rintro ⟨hprev, hcur⟩ a
      by_cases ha : a = ⟨k, hk⟩
      · subst ha; rw [sparsePrefixCylinder_snoc_self]; exact hcur
      · rw [sparsePrefixCylinder_snoc_ne ks hk s_prev s_k ha]; exact hprev a
    · intro hall
      refine ⟨fun a ↦ ?_, ?_⟩
      · by_cases ha : a = ⟨k, hk⟩
        · subst ha; simp [sparsePrefixCylinder]
        · rw [← sparsePrefixCylinder_snoc_ne ks hk s_prev s_k ha]; exact hall a
      · have hk_mem := hall ⟨k, hk⟩
        rwa [sparsePrefixCylinder_snoc_self] at hk_mem

/-- Measurability of `ks.samplePrefix k hk`. -/
theorem SparseKRPSampler.measurable_samplePrefix {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (k : ℕ) (hk : k ≤ N) :
    Measurable (ks.samplePrefix k hk) := by
  classical
  intro T _
  have hdecomp : ks.samplePrefix k hk ⁻¹' T =
      ⋃ s_lt ∈ Finset.univ.filter (fun s_lt : KRPPrefix I k ↦ s_lt ∈ T),
        ks.samplePrefix k hk ⁻¹' {s_lt} := by
    ext d; simp
  rw [hdecomp]
  refine Finset.measurableSet_biUnion _ fun s_lt _ ↦ ?_
  rw [preimage_sparseSamplePrefix_eq_pi]
  exact MeasurableSet.univ_pi fun a ↦ sparsePrefixCylinder_measurableSet ks s_lt a

private lemma map_sparseSamplePrefix_singleton {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hA : krpFin ks.U ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ N) (s_lt : KRPPrefix I k),
      ((krpSampleMeasure N).map (ks.samplePrefix k hk)) {s_lt} = krpPrefixPMF hA k hk s_lt
  | 0, hk, s_lt => by
    rw [eq_prefixZero s_lt, Measure.map_apply (ks.measurable_samplePrefix 0 hk)
      (measurableSet_singleton _), preimage_sparseSamplePrefix_eq_pi, krpSampleMeasure_def,
      Measure.pi_pi]
    simp [sparsePrefixCylinder, krpPrefixPMF_zero]
  | k + 1, hk1, s_lt => by
    have hk : k < N := hk1
    set s_prev : KRPPrefix I k := fun a ↦ s_lt ⟨a.1, Nat.lt_succ_of_lt a.2⟩
    set s_k : Fin (I ⟨k, hk⟩) := s_lt ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
    rw [eq_prefixSnoc_split_core hk s_lt]
    have ih := map_sparseSamplePrefix_singleton ks hA k hk.le s_prev
    rw [Measure.map_apply (ks.measurable_samplePrefix k hk.le) (measurableSet_singleton _),
      preimage_sparseSamplePrefix_eq_pi, krpSampleMeasure_def, Measure.pi_pi] at ih
    rw [Measure.map_apply (ks.measurable_samplePrefix (k + 1) hk1) (measurableSet_singleton _),
      preimage_sparseSamplePrefix_eq_pi, krpSampleMeasure_def, Measure.pi_pi]
    have hprod_split :
        (∏ a : Fin N, krpPairMeasure (sparsePrefixCylinder ks (prefixSnoc hk s_prev s_k) a)) =
        (∏ a : Fin N, krpPairMeasure (sparsePrefixCylinder ks s_prev a)) *
          krpPairMeasure (ks.sampleMode ⟨k, hk⟩ (krpHistory ks.U s_prev) ⁻¹' {s_k}) := by
      have herase_next := Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
        (fun a ↦ krpPairMeasure (sparsePrefixCylinder ks (prefixSnoc hk s_prev s_k) a))
        (Finset.mem_univ ⟨k, hk⟩)
      have herase_prev := Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
        (fun a ↦ krpPairMeasure (sparsePrefixCylinder ks s_prev a))
        (Finset.mem_univ ⟨k, hk⟩)
      have hself_prev : krpPairMeasure (sparsePrefixCylinder ks s_prev ⟨k, hk⟩) = 1 := by
        simp [sparsePrefixCylinder]
      have hrest_eq : (∏ a ∈ Finset.univ.erase ⟨k, hk⟩,
          krpPairMeasure (sparsePrefixCylinder ks (prefixSnoc hk s_prev s_k) a)) =
          ∏ a ∈ Finset.univ.erase ⟨k, hk⟩, krpPairMeasure (sparsePrefixCylinder ks s_prev a) :=
        Finset.prod_congr rfl fun a ha ↦ by
          rw [sparsePrefixCylinder_snoc_ne ks hk s_prev s_k (Finset.mem_erase.mp ha).1]
      rw [← herase_next, sparsePrefixCylinder_snoc_self, hrest_eq, ← herase_prev, hself_prev,
        one_mul, mul_comm]
    rw [hprod_split, ih, krpPrefixPMF_succ hA hk1, PMF.bindOnSupport_apply,
      tsum_eq_single s_prev]
    · split_ifs with h0
      · rw [h0, zero_mul, mul_zero]
      · congr 1
        have hCk := krpPrefixPMF_rowNormConst_pos hA hk h0
        have hmap_mode := ks.map_sampleMode_eq_rowDistPMF ⟨k, hk⟩ (krpHistory ks.U s_prev) hCk
        have happ_mode := congrArg (fun ν : Measure (Fin (I ⟨k, hk⟩)) ↦ ν {s_k}) hmap_mode
        rw [Measure.map_apply (ks.measurable_sampleMode ⟨k, hk⟩ _) (measurableSet_singleton s_k),
          PMF.toMeasure_apply_singleton _ s_k (measurableSet_singleton s_k)] at happ_mode
        rw [happ_mode, PMF.map_apply, tsum_eq_single s_k]
        · simp [s_prev, s_k]
        · intro b hb
          split_ifs with heq
          · exact absurd ((prefixSnoc_inj_iff_core hk s_prev s_prev s_k b).mp heq).2.symm hb
          · rfl
    · intro a ha
      split_ifs with h0
      · exact mul_zero _
      · rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
        split_ifs with heq
        · exact absurd ((prefixSnoc_inj_iff_core hk s_prev a s_k b).mp heq).1.symm ha
        · rfl

/-- Prefix pushforward correctness: `(krpSampleMeasure N).map (ks.samplePrefix k hk) =
(krpPrefixPMF hA k hk).toMeasure`. -/
theorem SparseKRPSampler.map_samplePrefix_eq_krpPrefixPMF {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hA : krpFin ks.U ≠ 0) (k : ℕ) (hk : k ≤ N) :
    (krpSampleMeasure N).map (ks.samplePrefix k hk) = (krpPrefixPMF hA k hk).toMeasure := by
  apply Measure.ext_of_singleton
  intro s_lt
  rw [map_sparseSamplePrefix_singleton ks hA k hk s_lt,
    PMF.toMeasure_apply_singleton _ s_lt (measurableSet_singleton s_lt)]

/-- Draws a single full Khatri-Rao multi-index `s : ∀ k : Fin N, Fin (I k)` via `SparseKRPSampler`.
-/
noncomputable def SparseKRPSampler.sampleOne {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (ω : Fin N → ℝ × ℝ) : ∀ k : Fin N, Fin (I k) :=
  prefixFullEquiv (ks.samplePrefix N le_rfl ω)

/-- Definitional expansion of `SparseKRPSampler.sampleOne`. -/
theorem SparseKRPSampler.sampleOne_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (ω : Fin N → ℝ × ℝ) :
    ks.sampleOne ω = prefixFullEquiv (ks.samplePrefix N le_rfl ω) := by rfl

/-- Measurability of `ks.sampleOne`. -/
theorem SparseKRPSampler.measurable_sampleOne {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) : Measurable ks.sampleOne :=
  (measurable_of_finite_dom_core prefixFullEquiv).comp (ks.measurable_samplePrefix N le_rfl)

/-- **Exact single-draw distributional correctness of `SparseKRPSampler`**: pushing forward
`krpSampleMeasure N` under `ks.sampleOne` yields `(rowLeveragePMF hA).toMeasure`. -/
theorem SparseKRPSampler.map_sampleOne_eq_rowLeveragePMF {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hA : krpFin ks.U ≠ 0) :
    (krpSampleMeasure N).map ks.sampleOne = (rowLeveragePMF hA).toMeasure := by
  have hcomp : ks.sampleOne = prefixFullEquiv ∘ ks.samplePrefix N le_rfl := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite_dom_core _)
      (ks.measurable_samplePrefix N le_rfl),
    ks.map_samplePrefix_eq_krpPrefixPMF hA N le_rfl,
    PMF.toMeasure_map prefixFullEquiv (krpPrefixPMF hA N le_rfl)
      (measurable_of_finite_dom_core _),
    ← krpSequentialPMF_def, krpSequentialPMF_eq_rowLeveragePMF]

/-- Draws a batch of `J` Khatri-Rao multi-indices from `ω : Fin J → Fin N → ℝ × ℝ`. -/
noncomputable def SparseKRPSampler.sampleBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    Fin J → ∀ k : Fin N, Fin (I k) :=
  fun j ↦ ks.sampleOne (ω j)

/-- Sample `j` of `ks.sampleBatch J ω` equals `ks.sampleOne (ω j)`. -/
@[simp, grind =]
theorem SparseKRPSampler.sampleBatch_apply {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (j : Fin J) :
    ks.sampleBatch J ω j = ks.sampleOne (ω j) := by rfl

/-- Measurability of `ks.sampleBatch J`. -/
theorem SparseKRPSampler.measurable_sampleBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) : Measurable (ks.sampleBatch J) :=
  measurable_pi_iff.mpr fun j ↦ ks.measurable_sampleOne.comp (measurable_pi_apply j)

/-- **Exact `J`-sample batch distributional correctness of `SparseKRPSampler`**: pushing forward
`krpBatchMeasure J N` under `ks.sampleBatch J` equals
`Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure`. -/
theorem SparseKRPSampler.map_sampleBatch_eq_productMeasure {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hA : krpFin ks.U ≠ 0) (J : ℕ) :
    (krpBatchMeasure J N).map (ks.sampleBatch J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure := by
  have : ∀ _ : Fin J, SigmaFinite ((krpSampleMeasure N).map ks.sampleOne) := fun _ ↦ by
    rw [ks.map_sampleOne_eq_rowLeveragePMF hA]; infer_instance
  have hfn : ks.sampleBatch J = fun ω d ↦ ks.sampleOne (ω d) := rfl
  rw [krpBatchMeasure_def, hfn]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin J ↦ krpSampleMeasure N)
    (f := fun _ : Fin J ↦ ks.sampleOne) (fun _ ↦ ks.measurable_sampleOne.aemeasurable)
  simpa only [ks.map_sampleOne_eq_rowLeveragePMF hA] using hpi

/-! ### 3. Low-Memory Loop Interchange, Arbitrary-Subfamily, and Leave-One-Out Sampling -/

/-- Outer-mode loop-interchanged recursion (Appendix A.6 lines 1457–1476): at mode `k`, builds one
stage-1 sampler `E_k` (`O(R^3)` scratch), advances all `J` running history vectors `(s_{<k, d},
h_d)`, and discards `E_k` before mode `k + 1`. -/
noncomputable def SparseKRPSampler.sampleBatchLowMemAux {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    ∀ (k : ℕ), k ≤ N → (Fin J → KRPPrefix I k × (Fin R → ℝ))
  | 0, _ => fun _ ↦ (prefixZero, 1)
  | k + 1, hk1 =>
    let prev := ks.sampleBatchLowMemAux J ω k (Nat.le_of_succ_le hk1)
    let E_k := ks.stage1Sampler ⟨k, hk1⟩
    fun d ↦ ks.krpStepUpdate hk1 E_k (prev d) (ω d ⟨k, hk1⟩)

/-- Low-memory `J`-sample sparse Khatri-Rao batch query using `O(R^3)` stage-1 scratch space. -/
noncomputable def SparseKRPSampler.sampleBatchLowMem {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    Fin J → ∀ k : Fin N, Fin (I k) :=
  fun d ↦ prefixFullEquiv (ks.sampleBatchLowMemAux J ω N le_rfl d).1

/-- Zero-step equation for `SparseKRPSampler.sampleBatchLowMemAux`. -/
@[simp]
theorem SparseKRPSampler.sampleBatchLowMemAux_zero {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (h0 : 0 ≤ N) :
    ks.sampleBatchLowMemAux J ω 0 h0 = fun _ ↦ (prefixZero, 1) := by rfl

/-- Step equation for `SparseKRPSampler.sampleBatchLowMemAux`. -/
@[simp]
theorem SparseKRPSampler.sampleBatchLowMemAux_succ {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (k : ℕ) (hk1 : k + 1 ≤ N) :
    ks.sampleBatchLowMemAux J ω (k + 1) hk1 =
      fun d ↦ ks.krpStepUpdate hk1 (ks.stage1Sampler ⟨k, hk1⟩)
        (ks.sampleBatchLowMemAux J ω k (Nat.le_of_succ_le hk1) d) (ω d ⟨k, hk1⟩) := by rfl

/-- Definitional expansion of `SparseKRPSampler.sampleBatchLowMem`. -/
theorem SparseKRPSampler.sampleBatchLowMem_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    ks.sampleBatchLowMem J ω =
      fun d ↦ prefixFullEquiv (ks.sampleBatchLowMemAux J ω N le_rfl d).1 := by rfl

private lemma sparseSampleBatchLowMemAux_eq_sampleState {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ)
    (k : ℕ) (hk : k ≤ N) (d : Fin J) :
    ks.sampleBatchLowMemAux J ω k hk d = ks.sampleState k hk (ω d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [SparseKRPSampler.sampleBatchLowMemAux, SparseKRPSampler.sampleState]
    rw [ih (Nat.le_of_succ_le hk)]

/-- **Exact loop-interchange equivalence**: `ks.sampleBatchLowMem J` agrees pointwise with
`ks.sampleBatch J` on every randomness realization `ω`. -/
theorem SparseKRPSampler.sampleBatchLowMem_eq_sampleBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) : ks.sampleBatchLowMem J = ks.sampleBatch J := by
  funext ω d
  change prefixFullEquiv (ks.sampleBatchLowMemAux J ω N le_rfl d).1 =
    prefixFullEquiv (ks.sampleState N le_rfl (ω d)).1
  rw [sparseSampleBatchLowMemAux_eq_sampleState]

/-- Distributional exactness of `ks.sampleBatchLowMem J`. -/
theorem SparseKRPSampler.map_sampleBatchLowMem_eq_productMeasure {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hA : krpFin ks.U ≠ 0) (J : ℕ) :
    (krpBatchMeasure J N).map (ks.sampleBatchLowMem J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure := by
  rw [ks.sampleBatchLowMem_eq_sampleBatch]
  exact ks.map_sampleBatch_eq_productMeasure hA J

/-- Draws one row multi-index from the Khatri-Rao product of the subfamily `e : Fin M ↪ Fin N`. -/
noncomputable def SparseKRPSampler.sampleSubfamilyOne {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N) (ω : Fin M → ℝ × ℝ) :
    ∀ m : Fin M, Fin (I (e m)) :=
  (ks.restrictSubfamily e).sampleOne ω

/-- Measurability of `ks.sampleSubfamilyOne e`. -/
theorem SparseKRPSampler.measurable_sampleSubfamilyOne {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N) : Measurable (ks.sampleSubfamilyOne e) :=
  (ks.restrictSubfamily e).measurable_sampleOne

/-- Single-draw distributional exactness on any Khatri-Rao subfamily `e : Fin M ↪ Fin N`. -/
theorem SparseKRPSampler.map_sampleSubfamilyOne_eq_rowLeveragePMF {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N)
    (hSub : krpFin (subfamilyFactors ks.U e) ≠ 0) :
    (krpSampleMeasure M).map (ks.sampleSubfamilyOne e) = (rowLeveragePMF hSub).toMeasure :=
  (ks.restrictSubfamily e).map_sampleOne_eq_rowLeveragePMF hSub

/-- Draws `J` samples from the Khatri-Rao product of the subfamily `e : Fin M ↪ Fin N` in
low-memory `O(R^3)`-scratch mode. -/
noncomputable def SparseKRPSampler.sampleSubfamilyBatch {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N) (J : ℕ) (ω : Fin J → Fin M → ℝ × ℝ) :
    Fin J → ∀ m : Fin M, Fin (I (e m)) :=
  (ks.restrictSubfamily e).sampleBatchLowMem J ω

/-- Measurability of `ks.sampleSubfamilyBatch e J`. -/
theorem SparseKRPSampler.measurable_sampleSubfamilyBatch {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N) (J : ℕ) :
    Measurable (ks.sampleSubfamilyBatch e J) := by
  have heq : ks.sampleSubfamilyBatch e J = (ks.restrictSubfamily e).sampleBatch J :=
    (ks.restrictSubfamily e).sampleBatchLowMem_eq_sampleBatch J
  rw [heq]
  exact (ks.restrictSubfamily e).measurable_sampleBatch J

/-- **Arbitrary-subfamily batch exactness (Corollary A.1)**: `ks.sampleSubfamilyBatch e J` pushes
forward `krpBatchMeasure J M` to `J` i.i.d. draws from `(rowLeveragePMF hSub).toMeasure`. -/
theorem SparseKRPSampler.map_sampleSubfamilyBatch_eq_productMeasure {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (e : Fin M ↪ Fin N)
    (hSub : krpFin (subfamilyFactors ks.U e) ≠ 0) (J : ℕ) :
    (krpBatchMeasure J M).map (ks.sampleSubfamilyBatch e J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hSub).toMeasure :=
  (ks.restrictSubfamily e).map_sampleBatchLowMem_eq_productMeasure hSub J

/-- Draws one mixed-radix row index of `krpLeaveOneOut ks.U j` excluding mode `j`. -/
noncomputable def SparseKRPSampler.sampleLeaveOneOutOne {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (ω : Fin (N - 1) → ℝ × ℝ) :
    Fin (∏ k ∈ Finset.univ.erase j, I k) :=
  leaveOneOutRowEquiv I j (ks.sampleSubfamilyOne (otherModesEmbedding j) ω)

/-- Measurability of `ks.sampleLeaveOneOutOne j`. -/
theorem SparseKRPSampler.measurable_sampleLeaveOneOutOne {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) : Measurable (ks.sampleLeaveOneOutOne j) :=
  (measurable_of_finite_dom_core (leaveOneOutRowEquiv I j)).comp
    (ks.measurable_sampleSubfamilyOne (otherModesEmbedding j))

/-- Single-draw leave-one-out pushforward exactness for `krpLeaveOneOut ks.U j ≠ 0`. -/
theorem SparseKRPSampler.map_sampleLeaveOneOutOne_eq_rowLeveragePMF {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (hU : krpLeaveOneOut ks.U j ≠ 0) :
    (krpSampleMeasure (N - 1)).map (ks.sampleLeaveOneOutOne j) = (rowLeveragePMF hU).toMeasure := by
  have hSub : krpFin (subfamilyFactors ks.U (otherModesEmbedding j)) ≠ 0 :=
    (krpLeaveOneOut_ne_zero_iff ks.U j).mp hU
  have hcomp : ks.sampleLeaveOneOutOne j =
      leaveOneOutRowEquiv I j ∘ ks.sampleSubfamilyOne (otherModesEmbedding j) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite_dom_core (leaveOneOutRowEquiv I j))
      (ks.measurable_sampleSubfamilyOne (otherModesEmbedding j)),
    ks.map_sampleSubfamilyOne_eq_rowLeveragePMF (otherModesEmbedding j) hSub,
    PMF.toMeasure_map (leaveOneOutRowEquiv I j) (rowLeveragePMF hSub)
      (measurable_of_finite_dom_core (leaveOneOutRowEquiv I j)),
    map_leaveOneOutRowEquiv_rowLeveragePMF ks.U j hU]

/-- Draws a batch of `J` leave-one-out row indices of `krpLeaveOneOut ks.U j` in low-memory
`O(R^3)`-scratch mode. -/
noncomputable def SparseKRPSampler.sampleLeaveOneOutBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (J : ℕ) (ω : Fin J → Fin (N - 1) → ℝ × ℝ) :
    Fin J → Fin (∏ k ∈ Finset.univ.erase j, I k) :=
  fun d ↦ leaveOneOutRowEquiv I j (ks.sampleSubfamilyBatch (otherModesEmbedding j) J ω d)

/-- Sample `d` of `ks.sampleLeaveOneOutBatch j J ω` equals `ks.sampleLeaveOneOutOne j (ω d)`. -/
@[simp, grind =]
theorem SparseKRPSampler.sampleLeaveOneOutBatch_apply {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (J : ℕ) (ω : Fin J → Fin (N - 1) → ℝ × ℝ)
    (d : Fin J) :
    ks.sampleLeaveOneOutBatch j J ω d = ks.sampleLeaveOneOutOne j (ω d) := by
  dsimp only [SparseKRPSampler.sampleLeaveOneOutBatch, SparseKRPSampler.sampleSubfamilyBatch]
  have heq := congrFun (congrFun
    ((ks.restrictSubfamily (otherModesEmbedding j)).sampleBatchLowMem_eq_sampleBatch J) ω) d
  rw [heq]; rfl

/-- Measurability of `ks.sampleLeaveOneOutBatch j J`. -/
theorem SparseKRPSampler.measurable_sampleLeaveOneOutBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (J : ℕ) :
    Measurable (ks.sampleLeaveOneOutBatch j J) := by
  have heq : ks.sampleLeaveOneOutBatch j J =
      fun ω d ↦ ks.sampleLeaveOneOutOne j (ω d) :=
    funext fun ω ↦ funext fun d ↦ ks.sampleLeaveOneOutBatch_apply j J ω d
  rw [heq]
  exact measurable_pi_iff.mpr fun d ↦
    (ks.measurable_sampleLeaveOneOutOne j).comp (measurable_pi_apply d)

/-- **Leave-one-out batch pushforward exactness**: for `hU : krpLeaveOneOut ks.U j ≠ 0`, pushing
forward `krpBatchMeasure J (N - 1)` under `ks.sampleLeaveOneOutBatch j J` yields `J` i.i.d. draws
from `(rowLeveragePMF hU).toMeasure`. -/
theorem SparseKRPSampler.map_sampleLeaveOneOutBatch_eq_productMeasure {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (hU : krpLeaveOneOut ks.U j ≠ 0) (J : ℕ) :
    (krpBatchMeasure J (N - 1)).map (ks.sampleLeaveOneOutBatch j J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hU).toMeasure := by
  have heq : ks.sampleLeaveOneOutBatch j J =
      fun ω d ↦ ks.sampleLeaveOneOutOne j (ω d) :=
    funext fun ω ↦ funext fun d ↦ ks.sampleLeaveOneOutBatch_apply j J ω d
  have : ∀ _ : Fin J,
      SigmaFinite ((krpSampleMeasure (N - 1)).map (ks.sampleLeaveOneOutOne j)) :=
    fun _ ↦ by rw [ks.map_sampleLeaveOneOutOne_eq_rowLeveragePMF j hU]; infer_instance
  rw [heq, krpBatchMeasure_def]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin J ↦ krpSampleMeasure (N - 1))
    (f := fun _ : Fin J ↦ ks.sampleLeaveOneOutOne j)
    (fun _ ↦ (ks.measurable_sampleLeaveOneOutOne j).aemeasurable)
  simpa only [ks.map_sampleLeaveOneOutOne_eq_rowLeveragePMF j hU] using hpi

end Papers.arxiv_2301_12584
