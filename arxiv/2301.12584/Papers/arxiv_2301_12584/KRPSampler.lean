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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2301_12584.ConditionalLeverage
public import Papers.arxiv_2301_12584.RowSamplerUpdate
public import Papers.arxiv_2301_12584.TensorCP

import Mathlib.Tactic.FinCases

/-!
# Efficient Khatri-Rao Product Leverage-Score Sampler and Dynamic Updates

This module formalizes the Khatri-Rao product leverage-score sampling data structure, two-stage
spectral mixture query execution, dynamic single-entry and full-matrix updates, arbitrary-subfamily
and leave-one-out sampling, low-memory loop-interchanged batch sampling, and balanced tree-depth
invariants (Algorithms 1, 2, and 5 of Bharadwaj, Malik, Murray, Grigori, Buluc, and Demmel,
`arXiv:2301.12584`) under standard Lean axioms; exact/asymptotic/instrumented complexity bounds,
`efficient_krp_leverage_sampling` (Theorem 1.1), and concrete witnesses reside in
`KRPSamplerComplexity`:

1. **Persistent Khatri-Rao sampler (`KRPSampler`, `constructKRPSampler`)**: Algorithm 1 storing
   per-mode row samplers `Z_j = BuildSampler(U_j, F = R, (1))` and optional cached Gram matrices
   `G_j : Option (Matrix (Fin R) (Fin R) ℝ)` (omitted as `none` when `I_j < R` for `O(1)` space).
2. **Dynamic single-entry and full-matrix updates (`KRPSampler.updateEntry`,
   `KRPSampler.updateMatrix`)**: Algorithm 5 root-to-leaf rank-2 Gram update (built on
   `RowSampler.updateEntry` and `rankTwoEntryDelta`) modifying only row `c` and column `c` at each
   ancestor, plus `O(I_j R^2)` single-factor replacement in isolation.
3. **Two-stage spectral query, sequential KRP sampling, subset/leave-one-out sampling, and
   low-memory loop interchange (`twoStageQuery`, `KRPSampler.sampleOne`, `KRPSampler.sampleBatch`,
   `KRPSampler.sampleBatchLowMem`, `KRPSampler.restrictSubfamily`,
   `KRPSampler.sampleSubfamilyBatch`, `KRPSampler.sampleLeaveOneOutBatch`)**: Algorithm 2
   distributional exactness pushing forward uniform `[0, 1)` product measures to `rowLeveragePMF`
   and `Measure.pi`, `O(1)` tree reuse on mode subfamilies and leave-one-out CP-ALS subproblems,
   and exact pointwise equivalence of the `O(R^3)`-scratch loop-interchanged batch sampler.
4. **Balanced tree depth invariant (`KRPSampler.depthBound`)**: preserved under construction,
   single-entry update, full-matrix replacement, and subfamily restriction.

## Main declarations

- `Papers.arxiv_2301_12584.KRPSampler`, `constructKRPSampler`, `KRPSampler.factorGram`,
  `KRPSampler.storageScalars`, `KRPSampler.mode_storageScalars_of_lt`,
  `KRPSampler.updateEntry`, `KRPSampler.updateMatrix`, `KRPSampler.depthBound`.
- `Papers.arxiv_2301_12584.twoStageQuery`, `KRPSampler.sampleOne`, `KRPSampler.sampleBatch`,
  `KRPSampler.sampleBatchLowMem`, `KRPSampler.restrictSubfamily`,
  `KRPSampler.sampleSubfamilyBatch`, `KRPSampler.sampleLeaveOneOutBatch`.

## Source correspondence

- `neurips_2023.tex`, Section 1 (Theorem 1.1, lines 176–193), Section 3.2 (Algorithms 1 & 2,
  lines 591–747), Appendix A.6 (lines 1411–1520), and Appendix A.7 (Algorithm 5, lines 1521–1562).

## Formalization Notes

- `KRPSampler.G` uses `Option (Matrix (Fin R) (Fin R) ℝ)` (`none` iff `I_j < R`) so the small-row
  regime literally stores zero `R × R` matrices (`KRPSampler.mode_storageScalars_of_lt`), computing
  `U_jᵀ U_j` in `O(R^3)` scratch via `KRPSampler.factorGram` when needed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Filter Matrix

namespace Papers.arxiv_2301_12584

/-! ### 1. Uniform `[0, 1)` Product Randomness Measures -/

/-- Uniform Lebesgue probability measure on `[0, 1)`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional expansion of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1) := by rfl

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico]; norm_num

local instance instIsProbabilityMeasureUnitInterval : IsProbabilityMeasure unitIntervalMeasure :=
  isProbabilityMeasure_unitIntervalMeasure

/-- Product uniform measure on `[0, 1) × [0, 1)` driving a single two-stage mode draw. -/
noncomputable def krpPairMeasure : Measure (ℝ × ℝ) :=
  unitIntervalMeasure.prod unitIntervalMeasure

/-- Definitional expansion of `krpPairMeasure`. -/
theorem krpPairMeasure_def : krpPairMeasure = unitIntervalMeasure.prod unitIntervalMeasure := by rfl

/-- `krpPairMeasure` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_krpPairMeasure : IsProbabilityMeasure krpPairMeasure := by
  rw [krpPairMeasure_def]; infer_instance

local instance instIsProbabilityMeasureKrpPair : IsProbabilityMeasure krpPairMeasure :=
  isProbabilityMeasure_krpPairMeasure

/-- Product uniform measure on `Fin N → ℝ × ℝ` driving one `N`-mode Khatri-Rao sample. -/
noncomputable def krpSampleMeasure (N : ℕ) : Measure (Fin N → ℝ × ℝ) :=
  Measure.pi fun _ : Fin N ↦ krpPairMeasure

/-- Definitional expansion of `krpSampleMeasure`. -/
theorem krpSampleMeasure_def (N : ℕ) :
    krpSampleMeasure N = Measure.pi fun _ : Fin N ↦ krpPairMeasure := by rfl

/-- `krpSampleMeasure N` is a probability measure on `Fin N → ℝ × ℝ`. -/
theorem isProbabilityMeasure_krpSampleMeasure (N : ℕ) :
    IsProbabilityMeasure (krpSampleMeasure N) := by rw [krpSampleMeasure_def]; infer_instance

local instance instIsProbabilityMeasureKrpSample (N : ℕ) :
    IsProbabilityMeasure (krpSampleMeasure N) := isProbabilityMeasure_krpSampleMeasure N

/-- Product uniform measure on `Fin J → Fin N → ℝ × ℝ` driving `J` i.i.d. `N`-mode draws. -/
noncomputable def krpBatchMeasure (J N : ℕ) : Measure (Fin J → Fin N → ℝ × ℝ) :=
  Measure.pi fun _ : Fin J ↦ krpSampleMeasure N

/-- Definitional expansion of `krpBatchMeasure`. -/
theorem krpBatchMeasure_def (J N : ℕ) :
    krpBatchMeasure J N = Measure.pi fun _ : Fin J ↦ krpSampleMeasure N := by rfl

/-- `krpBatchMeasure J N` is a probability measure on `Fin J → Fin N → ℝ × ℝ`. -/
theorem isProbabilityMeasure_krpBatchMeasure (J N : ℕ) :
    IsProbabilityMeasure (krpBatchMeasure J N) := by rw [krpBatchMeasure_def]; infer_instance

/-! ### 2. Algorithm 1: `ConstructKRPSampler` and Cached Gram Identities -/

/-- Persistent Khatri-Rao leverage-score sampling data structure (Algorithm 1,
`ConstructKRPSampler`) maintaining `N` rank-1 leaf-capacity-`R` segment-tree row samplers `Z_j`
and optional cached `R × R` factor Gram matrices `G_j = U_jᵀ * U_j` (omitted as `none` in the
small-row `I_j < R` regime of Appendix A.6 to achieve `O(1)` space overhead). -/
@[ext]
structure KRPSampler {N : ℕ} (I : Fin N → ℕ) (R : ℕ) where
  /-- Input factor matrices `U_0, ..., U_{N-1}` with `U j ∈ ℝ^{I_j × R}`. -/
  U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ
  /-- Positive column count `0 < R`. -/
  hR : 0 < R
  /-- Positive row count `0 < I j` for every factor matrix `j`. -/
  hI : ∀ j : Fin N, 0 < I j
  /-- Persistent second-stage segment-tree row samplers `Z_j = BuildSampler(U_j, F = R, (1))`. -/
  Z : ∀ j : Fin N, RowSampler (I j) R R
  /-- Cached factor Gram matrices `G_j = U_jᵀ * U_j`, omitted (`none`) when `I j < R`. -/
  G : Fin N → Option (Matrix (Fin R) (Fin R) ℝ)
  /-- Invariant: `Z j` stores factor matrix `U j`. -/
  hZ_U : ∀ j : Fin N, (Z j).U = U j
  /-- Invariant: `Z j` uses weighting matrix `Matrix.of 1`. -/
  hZ_Y : ∀ j : Fin N, (Z j).Y = Matrix.of 1
  /-- Invariant: `G j = none` if and only if `I j < R` (`O(1)` persistent storage regime). -/
  hG_none_iff : ∀ j : Fin N, G j = none ↔ I j < R
  /-- Invariant: whenever `G j = some M`, `M = (U j)ᵀ * U j`. -/
  hG_some_eq : ∀ j : Fin N, ∀ M, G j = some M → M = (U j)ᵀ * U j

/-- Algorithm 1 (`ConstructKRPSampler`): constructs `Z_j = BuildSampler(U_j, F = R, (1))` and
caches `G_j = some (U_jᵀ * U_j)` when `R ≤ I j` (or `none` when `I j < R`) for each mode
`j : Fin N`. -/
def constructKRPSampler {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    KRPSampler I R where
  U := U
  hR := hR
  hI := hI
  Z j := buildRowSampler (U j) (Matrix.of 1) allOnes_posSemidef hR (hI j)
  G j := if I j < R then none else some ((U j)ᵀ * U j)
  hZ_U j := buildRowSampler_U (U j) (Matrix.of 1) allOnes_posSemidef hR (hI j)
  hZ_Y j := buildRowSampler_Y (U j) (Matrix.of 1) allOnes_posSemidef hR (hI j)
  hG_none_iff j := by split_ifs with h <;> simp [h]
  hG_some_eq j M hM := by
    by_cases h : I j < R
    · simp [h] at hM
    · simp only [h, ↓reduceIte, Option.some.injEq] at hM
      exact hM.symm

/-- Factor matrices stored in `constructKRPSampler U hR hI`. -/
@[simp, grind =]
theorem constructKRPSampler_U {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    (constructKRPSampler U hR hI).U = U := by rfl

/-- Mode-`j` row sampler stored in `constructKRPSampler U hR hI`. -/
@[simp, grind =]
theorem constructKRPSampler_Z {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j)
    (j : Fin N) :
    (constructKRPSampler U hR hI).Z j =
      buildRowSampler (U j) (Matrix.of 1) allOnes_posSemidef hR (hI j) := by rfl

/-- Optional Gram matrix stored in `constructKRPSampler U hR hI`. -/
@[simp, grind =]
theorem constructKRPSampler_G {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j)
    (j : Fin N) :
    (constructKRPSampler U hR hI).G j =
      if I j < R then none else some ((U j)ᵀ * U j) := by rfl

/-- Obtains the factor Gram matrix `U_jᵀ * U_j`: reads cached `ks.G j` when `R ≤ I j`, or
computes `(ks.U j)ᵀ * ks.U j` in `O(R^3)` scratch space when `I j < R` (`ks.G j = none`). -/
def KRPSampler.factorGram {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (j : Fin N) :
    Matrix (Fin R) (Fin R) ℝ :=
  match ks.G j with
  | some M => M
  | none => (ks.U j)ᵀ * ks.U j

/-- `ks.factorGram j` always equals `(ks.U j)ᵀ * ks.U j`. -/
theorem KRPSampler.factorGram_eq {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (j : Fin N) :
    ks.factorGram j = (ks.U j)ᵀ * ks.U j := by
  dsimp only [KRPSampler.factorGram]
  rcases hG : ks.G j with _ | M
  · rfl
  · exact ks.hG_some_eq j M hG

/-- Positive semidefiniteness of the factor Gram matrix `ks.factorGram j`. -/
theorem KRPSampler.gram_posSemidef {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (j : Fin N) :
    (ks.factorGram j).PosSemidef := by
  rw [ks.factorGram_eq j]; exact posSemidef_transpose_mul_self (ks.U j)

/-- Whenever `(ks.Z j).tree = some t`, its cached root partial Gram matrix equals
`ks.factorGram j`. -/
theorem KRPSampler.Z_root_partialGram {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (j : Fin N) {t : SegTree R} (ht : (ks.Z j).tree = some t) :
    t.partialGram = ks.factorGram j := by
  rw [(ks.Z j).root_partialGram ht, ks.hZ_U j, ks.factorGram_eq j]

/-- Actual persistent scalar storage of `ks : KRPSampler I R`: sums `(ks.Z j).storageScalars`
plus `R^2` when `ks.G j = some _` (`0` when `ks.G j = none`, i.e., `I j < R`). -/
def KRPSampler.storageScalars {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) : ℕ :=
  ∑ j : Fin N, ((ks.Z j).storageScalars + if (ks.G j).isSome then R ^ 2 else 0)

/-- Definitional expansion of `KRPSampler.storageScalars`. -/
theorem KRPSampler.storageScalars_def {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) :
    ks.storageScalars =
      ∑ j : Fin N, ((ks.Z j).storageScalars + if (ks.G j).isSome then R ^ 2 else 0) := by rfl

/-- In the small-row regime `I j < R`, mode `j` of `ks` stores zero `R × R` matrices (`1` scalar
total). -/
theorem KRPSampler.mode_storageScalars_of_lt {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    {j : Fin N} (hlt : I j < R) :
    (ks.Z j).storageScalars + (if (ks.G j).isSome then R ^ 2 else 0) = 1 := by
  have hZ : (ks.Z j).tree = none := ((ks.Z j).tree_none_iff).mpr hlt
  have hG : ks.G j = none := (ks.hG_none_iff j).mpr hlt
  rw [RowSampler.storageScalars_of_none hZ, hG]; rfl

/-- Future Gram matrix `G_{>k} = (⊛_a G_a)⁺ ⊙ ⊛_{a > k} G_a` computed from `ks.factorGram`. -/
noncomputable def KRPSampler.futureGram {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : Fin N) : Matrix (Fin R) (Fin R) ℝ :=
  (hadamardFin ks.factorGram).pinv ⊙
    Matrix.of fun r₁ r₂ ↦ ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a), ks.factorGram a r₁ r₂

/-- `ks.futureGram k` equals `krpFutureGram ks.U k`. -/
theorem KRPSampler.futureGram_eq {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (k : Fin N) :
    ks.futureGram k = krpFutureGram ks.U k := by
  have hG_eq : ks.factorGram = krpFactorGram ks.U :=
    funext fun j ↦ (ks.factorGram_eq j).trans (krpFactorGram_def ks.U j).symm
  rw [KRPSampler.futureGram, hG_eq, ← krpTotalGram_def, ← krpFutureGram_def]

/-! ### 3. Algorithm 5: Dynamic Single-Entry Updates and Full-Matrix Replacement -/

/-- Single-entry dynamic update on `ks : KRPSampler I R` (Algorithm 5): updates entry `(r, c)` of
factor matrix `j` to `u_hat`, updating only `ks.Z j` along one root-to-leaf path and `ks.G j` by
`rankTwoEntryDelta` (leaving `ks.G j = none` untouched when `I j < R`). -/
def KRPSampler.updateEntry {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (j : Fin N)
    (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) : KRPSampler I R where
  U := Function.update ks.U j (matrixUpdateEntry (ks.U j) r c u_hat)
  hR := ks.hR
  hI := ks.hI
  Z := Function.update ks.Z j ((ks.Z j).updateEntry r c u_hat)
  G := Function.update ks.G j ((ks.G j).map (· + rankTwoEntryDelta (ks.U j) r c u_hat))
  hZ_U j' := by rcases eq_or_ne j' j with rfl | hj <;> simp [*, Function.update_of_ne, ks.hZ_U]
  hZ_Y j' := by rcases eq_or_ne j' j with rfl | hj <;> simp [*, Function.update_of_ne, ks.hZ_Y]
  hG_none_iff j' := by
    rcases eq_or_ne j' j with rfl | hj
    · simp only [Function.update_self, Option.map_eq_none_iff]
      exact ks.hG_none_iff j'
    · simp [Function.update_of_ne hj, ks.hG_none_iff]
  hG_some_eq j' M hM := by
    rcases eq_or_ne j' j with rfl | hj
    · simp only [Function.update_self, Option.map_eq_some_iff] at hM
      rcases hM with ⟨M0, hM0, rfl⟩
      rw [Function.update_self, ks.hG_some_eq j' M0 hM0, transpose_matrixUpdateEntry_mul_self]
    · simp only [Function.update_of_ne hj] at hM ⊢
      exact ks.hG_some_eq j' M hM

/-- Factor matrix family after `ks.updateEntry j r c u_hat`. -/
@[simp, grind =]
theorem KRPSampler.updateEntry_U {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (j : Fin N)
    (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntry j r c u_hat).U =
      Function.update ks.U j (matrixUpdateEntry (ks.U j) r c u_hat) := by rfl

/-- Full-matrix dynamic update on `ks : KRPSampler I R` (Theorem 1.1 part 1): replaces factor `U_j`
by `U_new`, rebuilding only `Z j` and `G j` in `O(I_j R^2)` operations (or `none` for `G j` when
`I j < R`). -/
def KRPSampler.updateMatrix {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (j : Fin N)
    (U_new : Matrix (Fin (I j)) (Fin R) ℝ) : KRPSampler I R where
  U := Function.update ks.U j U_new
  hR := ks.hR
  hI := ks.hI
  Z := Function.update ks.Z j
    (buildRowSampler U_new (Matrix.of 1) allOnes_posSemidef ks.hR (ks.hI j))
  G := Function.update ks.G j (if I j < R then none else some (U_newᵀ * U_new))
  hZ_U j' := by
    rcases eq_or_ne j' j with rfl | hj
    · rw [Function.update_self, Function.update_self, buildRowSampler_U]
    · simp [Function.update_of_ne hj, ks.hZ_U]
  hZ_Y j' := by
    rcases eq_or_ne j' j with rfl | hj
    · rw [Function.update_self, buildRowSampler_Y]
    · simp [Function.update_of_ne hj, ks.hZ_Y]
  hG_none_iff j' := by
    rcases eq_or_ne j' j with rfl | hj
    · simp only [Function.update_self]; split_ifs with h <;> simp [h]
    · simp [Function.update_of_ne hj, ks.hG_none_iff]
  hG_some_eq j' M hM := by
    rcases eq_or_ne j' j with rfl | hj
    · simp only [Function.update_self] at hM ⊢
      by_cases h : I j' < R
      · simp [h] at hM
      · simp only [h, ↓reduceIte, Option.some.injEq] at hM
        exact hM.symm
    · simp only [Function.update_of_ne hj] at hM ⊢
      exact ks.hG_some_eq j' M hM

/-- Factor matrix family after `ks.updateMatrix j U_new`. -/
@[simp, grind =]
theorem KRPSampler.updateMatrix_U {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) (j : Fin N)
    (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    (ks.updateMatrix j U_new).U = Function.update ks.U j U_new := by rfl

/-! ### 4. Two-Stage Spectral Query and Algorithm 2 (`KRPSample`) -/

/-- Two-stage spectral mixture draw at a single mode (Algorithm 2 lines 10–11): draws eigenvector
index `u = E.querySample h p.1`, then draws row index `t = Z.querySample (V[:, u] ⊙ h) p.2`. -/
noncomputable def twoStageQuery {I_k R : ℕ} (E : RowSampler R R 1) (Z : RowSampler I_k R R)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (h : Fin R → ℝ) (p : ℝ × ℝ) : Fin I_k :=
  let u := E.querySample h p.1
  Z.querySample (fun r ↦ psdEigenvectorMatrix hY r u * h r) p.2

/-- Definitional expansion of `twoStageQuery`. -/
theorem twoStageQuery_def {I_k R : ℕ} (E : RowSampler R R 1) (Z : RowSampler I_k R R)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (h : Fin R → ℝ) (p : ℝ × ℝ) :
    twoStageQuery E Z hY h p =
      let u := E.querySample h p.1
      Z.querySample (fun r ↦ psdEigenvectorMatrix hY r u * h r) p.2 := by rfl

/-- Measurability of `twoStageQuery E Z hY h` on `ℝ × ℝ`. -/
theorem measurable_twoStageQuery {I_k R : ℕ} (E : RowSampler R R 1) (Z : RowSampler I_k R R)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (h : Fin R → ℝ) :
    Measurable (twoStageQuery E Z hY h) := by
  intro s hs
  have hpre : twoStageQuery E Z hY h ⁻¹' s =
      ⋃ u : Fin R, (E.querySample h ⁻¹' {u}) ×ˢ
        (Z.querySample (fun r ↦ psdEigenvectorMatrix hY r u * h r) ⁻¹' s) := by
    ext ⟨d₁, d₂⟩
    simp only [Set.mem_preimage, twoStageQuery_def, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff]
    refine ⟨fun hmem ↦ ⟨_, rfl, hmem⟩, ?_⟩; rintro ⟨_, rfl, hmem⟩; exact hmem
  rw [hpre]
  exact MeasurableSet.iUnion fun u ↦
    (E.measurable_querySample h (measurableSet_singleton u)).prod (Z.measurable_querySample _ hs)

/-- **Distributional exactness of two-stage spectral mixture sampling**: pushing forward
`krpPairMeasure` on `[0, 1)^2` under `twoStageQuery E Z hY h` yields
`(rowDistPMF hY hC).toMeasure`. -/
theorem map_krpPairMeasure_twoStageQuery {I_k R : ℕ} (E : RowSampler R R 1)
    (Z : RowSampler I_k R R) {U_mat : Matrix (Fin I_k) (Fin R) ℝ}
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (h : Fin R → ℝ)
    (hEU : E.U = psdScaledEigTranspose hY) (hEY : E.Y = U_matᵀ * U_mat)
    (hZU : Z.U = U_mat) (hZY : Z.Y = Matrix.of 1) (hC : 0 < rowNormConst h U_mat Y) :
    krpPairMeasure.map (twoStageQuery E Z hY h) = (rowDistPMF hY hC).toMeasure := by
  apply MeasureTheory.Measure.ext_of_singleton; intro t
  rw [Measure.map_apply (measurable_twoStageQuery E Z hY h) (measurableSet_singleton t),
    rowDistPMF_toMeasure_singleton hY hC t]
  let A (u : Fin R) : Set ℝ := E.querySample h ⁻¹' {u}
  let B (u : Fin R) : Set ℝ :=
    Z.querySample (fun r ↦ psdEigenvectorMatrix hY r u * h r) ⁻¹' {t}
  have hpre : twoStageQuery E Z hY h ⁻¹' {t} =
      ⋃ u ∈ (Finset.univ : Finset (Fin R)), A u ×ˢ B u := by
    ext ⟨d₁, d₂⟩; simp [A, B, twoStageQuery_def]
  have hdisj : Pairwise fun u₁ u₂ : Fin R ↦ Disjoint (A u₁ ×ˢ B u₁) (A u₂ ×ˢ B u₂) := by
    intro u₁ u₂ hne; rw [Set.disjoint_left]; intro p hp₁ hp₂; exact hne (hp₁.1.symm.trans hp₂.1)
  have hmeas_rect (u : Fin R) : MeasurableSet (A u ×ˢ B u) :=
    (E.measurable_querySample h (measurableSet_singleton u)).prod
      (Z.measurable_querySample _ (measurableSet_singleton t))
  rw [hpre, measure_biUnion_finset (fun u₁ _ u₂ _ hne ↦ hdisj hne) (fun u _ ↦ hmeas_rect u)]
  simp_rw [krpPairMeasure_def, Measure.prod_prod]
  let hGk : (U_matᵀ * U_mat).PosSemidef := posSemidef_transpose_mul_self U_mat
  let hC1 : 0 < rowNormConst h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) :=
    lt_of_lt_of_eq hC (firstStage_rowNormConst_eq h U_mat hY).symm
  have hC1_E : 0 < rowNormConst h E.U E.Y := by rwa [hEU, hEY]
  have hA_meas (u : Fin R) : unitIntervalMeasure (A u) = rowDistPMF hGk hC1 u := by
    have hu_eq := congrArg (fun μ ↦ μ {u}) (E.map_volume_Ico_querySample h hC1_E)
    rw [← unitIntervalMeasure_def, Measure.map_apply (E.measurable_querySample h)
      (measurableSet_singleton u), rowDistPMF_toMeasure_singleton] at hu_eq
    simpa only [A, rowDistPMF_apply, hEU, hEY] using hu_eq
  have hbind := congrArg (fun p ↦ p t) (twoStage_bindOnSupport_eq_rowDistPMF hY hC)
  rw [← rowDistPMF_apply hY hC t, ← hbind, PMF.bindOnSupport_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hA_meas u]; split_ifs with hu0
  · simp [hu0]
  · congr 1
    have hu_supp : u ∈ (rowDistPMF hGk hC1).support := (PMF.mem_support_iff _ u).mpr hu0
    have hC2 := secondStage_rowNormConst_pos_of_mem_support hY hGk hC1 u hu_supp
    have hC2_Z : 0 < rowNormConst (fun r ↦ psdEigenvectorMatrix hY r u * h r) Z.U Z.Y := by
      rwa [hZU, hZY]
    have ht_eq := congrArg (fun μ ↦ μ {t})
      (Z.map_volume_Ico_querySample (fun r ↦ psdEigenvectorMatrix hY r u * h r) hC2_Z)
    rw [← unitIntervalMeasure_def, Measure.map_apply (Z.measurable_querySample _)
      (measurableSet_singleton t), rowDistPMF_toMeasure_singleton] at ht_eq
    simpa only [B, rowDistPMF_apply, hZU, hZY] using ht_eq

/-- Constructs the first-stage sampler `E_k = BuildSampler(√Λ_k V_kᵀ, F = 1, G_k)` for mode `k`. -/
noncomputable def KRPSampler.buildStage1Sampler {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : Fin N) : RowSampler R R 1 :=
  buildRowSampler (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
    (ks.factorGram k) (ks.gram_posSemidef k) Nat.one_pos ks.hR

/-- Definitional expansion of `ks.buildStage1Sampler k`. -/
theorem KRPSampler.buildStage1Sampler_def {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : Fin N) :
    ks.buildStage1Sampler k =
      buildRowSampler (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
        (ks.factorGram k) (ks.gram_posSemidef k) Nat.one_pos ks.hR := by rfl

/-- Input matrix of `ks.buildStage1Sampler k`. -/
@[simp, grind =]
theorem KRPSampler.buildStage1Sampler_U {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : Fin N) :
    (ks.buildStage1Sampler k).U = psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k) :=
  buildRowSampler_U (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
    (ks.factorGram k) (ks.gram_posSemidef k) Nat.one_pos ks.hR

/-- Weighting matrix of `ks.buildStage1Sampler k`. -/
@[simp, grind =]
theorem KRPSampler.buildStage1Sampler_Y {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : Fin N) : (ks.buildStage1Sampler k).Y = ks.factorGram k :=
  buildRowSampler_Y (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U k))
    (ks.factorGram k) (ks.gram_posSemidef k) Nat.one_pos ks.hR

/-- Single-mode transition of Algorithm 2 lines 10–12 updating `(s_{<k}, h)` to `(s_{<k+1}, h')`. -/
noncomputable def KRPSampler.krpStepUpdate {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) : KRPPrefix I (k + 1) × (Fin R → ℝ) :=
  let t_k := twoStageQuery E_k (ks.Z ⟨k, hk⟩) (krpFutureGram_posSemidef ks.U ⟨k, hk⟩) st.2 p
  (prefixSnoc hk st.1 t_k, st.2 * ks.U ⟨k, hk⟩ t_k)

/-- Definitional expansion of `ks.krpStepUpdate`. -/
theorem KRPSampler.krpStepUpdate_def {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) :
    ks.krpStepUpdate hk E_k st p =
      let t_k := twoStageQuery E_k (ks.Z ⟨k, hk⟩) (krpFutureGram_posSemidef ks.U ⟨k, hk⟩) st.2 p
      (prefixSnoc hk st.1 t_k, st.2 * ks.U ⟨k, hk⟩ t_k) := by rfl

/-- Sequential `k`-step state `(s_{<k}, h_{<k})` of Algorithm 2. -/
noncomputable def KRPSampler.sampleState {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) :
    ∀ (k : ℕ), k ≤ N → (Fin N → ℝ × ℝ) → KRPPrefix I k × (Fin R → ℝ)
  | 0, _, _ => (prefixZero, 1)
  | k + 1, hk1, ω =>
    let st := ks.sampleState k (Nat.le_of_succ_le hk1) ω
    ks.krpStepUpdate hk1 (ks.buildStage1Sampler ⟨k, hk1⟩) st (ω ⟨k, hk1⟩)

/-- Sequential `k`-mode prefix draw `s_{<k} : KRPPrefix I k`. -/
noncomputable def KRPSampler.samplePrefix {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : ℕ) (hk : k ≤ N) (ω : Fin N → ℝ × ℝ) : KRPPrefix I k := (ks.sampleState k hk ω).1

/-- Definitional expansion of `KRPSampler.samplePrefix`. -/
theorem KRPSampler.samplePrefix_def {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : ℕ) (hk : k ≤ N) (ω : Fin N → ℝ × ℝ) :
    ks.samplePrefix k hk ω = (ks.sampleState k hk ω).1 := by rfl

/-- Running history `(ks.sampleState k hk ω).2` equals
`krpHistory ks.U (ks.samplePrefix k hk ω)`. -/
theorem KRPSampler.sampleState_snd_eq_krpHistory {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : ℕ) (hk : k ≤ N) (ω : Fin N → ℝ × ℝ) :
    (ks.sampleState k hk ω).2 = krpHistory ks.U (ks.samplePrefix k hk ω) := by
  induction k with
  | zero => simp [KRPSampler.samplePrefix_def, KRPSampler.sampleState]
  | succ k ih =>
    simp only [KRPSampler.samplePrefix_def, KRPSampler.sampleState, KRPSampler.krpStepUpdate]
    rw [krpHistory_snoc, ← KRPSampler.samplePrefix_def, ih (Nat.le_of_succ_le hk)]

private def projCoordsLt {N : ℕ} (k : ℕ) (ω : Fin N → ℝ × ℝ) :
    {a : Fin N // a.1 < k} → ℝ × ℝ := fun a ↦ ω a.1

private noncomputable def prefixOnCoords {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) :
    ∀ (k : ℕ), k ≤ N → ({a : Fin N // a.1 < k} → ℝ × ℝ) → KRPPrefix I k
  | 0, _, _ => prefixZero
  | k + 1, hk1, ω_lt =>
    let s_lt := prefixOnCoords ks k (Nat.le_of_succ_le hk1)
      (fun a ↦ ω_lt ⟨a.1, Nat.lt_succ_of_lt a.2⟩)
    let t_k := twoStageQuery (ks.buildStage1Sampler ⟨k, hk1⟩) (ks.Z ⟨k, hk1⟩)
      (krpFutureGram_posSemidef ks.U ⟨k, hk1⟩) (krpHistory ks.U s_lt)
      (ω_lt ⟨⟨k, hk1⟩, Nat.lt_succ_self k⟩)
    prefixSnoc hk1 s_lt t_k

private lemma samplePrefix_eq_prefixOnCoords {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : ℕ) (hk : k ≤ N) (ω : Fin N → ℝ × ℝ) :
    ks.samplePrefix k hk ω = prefixOnCoords ks k hk (projCoordsLt k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsnd := ks.sampleState_snd_eq_krpHistory k (Nat.le_of_succ_le hk) ω
    simp only [KRPSampler.samplePrefix_def, KRPSampler.sampleState, KRPSampler.krpStepUpdate,
      prefixOnCoords]
    rw [← KRPSampler.samplePrefix_def, hsnd, ih (Nat.le_of_succ_le hk)]; rfl

private lemma measurable_of_finite_dom {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma measurable_prefixOnCoords {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : ℕ) (hk : k ≤ N) : Measurable (prefixOnCoords ks k hk) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hsub : Measurable (fun (ω_lt : {a : Fin N // a.1 < k + 1} → ℝ × ℝ)
        (a : {a : Fin N // a.1 < k}) ↦ ω_lt ⟨a.1, Nat.lt_succ_of_lt a.2⟩) :=
      measurable_pi_iff.mpr fun a ↦
        measurable_pi_apply (⟨a.1, Nat.lt_succ_of_lt a.2⟩ : {a : Fin N // a.1 < k + 1})
    have hprev := (ih (Nat.le_of_succ_le hk)).comp hsub
    intro s hs
    let prevFn (ω_lt : {a : Fin N // a.1 < k + 1} → ℝ × ℝ) : KRPPrefix I k :=
      prefixOnCoords ks k (Nat.le_of_succ_le hk) (fun a ↦ ω_lt ⟨a.1, Nat.lt_succ_of_lt a.2⟩)
    let stepFn (s_lt : KRPPrefix I k) (ω_lt : {a : Fin N // a.1 < k + 1} → ℝ × ℝ) :
        KRPPrefix I (k + 1) :=
      prefixSnoc hk s_lt (twoStageQuery (ks.buildStage1Sampler ⟨k, hk⟩) (ks.Z ⟨k, hk⟩)
        (krpFutureGram_posSemidef ks.U ⟨k, hk⟩) (krpHistory ks.U s_lt)
        (ω_lt ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩))
    have hpre : prefixOnCoords ks (k + 1) hk ⁻¹' s =
        ⋃ s_lt : KRPPrefix I k, (prevFn ⁻¹' {s_lt}) ∩ (stepFn s_lt ⁻¹' s) := by
      ext ω_lt
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ⟨prevFn ω_lt, rfl, h⟩, ?_⟩; rintro ⟨_, rfl, hmem⟩; exact hmem
    rw [hpre]
    refine MeasurableSet.iUnion fun s_lt ↦ (hprev (measurableSet_singleton s_lt)).inter ?_
    let idx_top : {a : Fin N // a.1 < k + 1} := ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
    exact (((measurable_of_finite_dom (prefixSnoc hk s_lt)).comp
      (measurable_twoStageQuery _ _ _ _)).comp (measurable_pi_apply idx_top)) hs

/-- Measurability of `ks.samplePrefix k hk`. -/
theorem KRPSampler.measurable_samplePrefix {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (k : ℕ) (hk : k ≤ N) : Measurable (ks.samplePrefix k hk) := by
  have heq : ks.samplePrefix k hk = prefixOnCoords ks k hk ∘ projCoordsLt k :=
    funext (samplePrefix_eq_prefixOnCoords ks k hk)
  rw [heq]
  exact (measurable_prefixOnCoords ks k hk).comp
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1)

private lemma krpSampleMeasure_inter_coord_eq_mul {N : ℕ} {k : ℕ} (hk : k < N)
    {A : Set ({a : Fin N // a.1 < k} → ℝ × ℝ)} (hA : MeasurableSet A)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    krpSampleMeasure N (projCoordsLt k ⁻¹' A ∩ (fun ω ↦ ω ⟨k, hk⟩) ⁻¹' B) =
      krpSampleMeasure N (projCoordsLt k ⁻¹' A) * krpPairMeasure B := by
  let μ_lt : Measure ({a : Fin N // a.1 < k} → ℝ × ℝ) :=
    Measure.pi fun _ : {a : Fin N // a.1 < k} ↦ krpPairMeasure
  let μ_ge : Measure ({a : Fin N // ¬ a.1 < k} → ℝ × ℝ) :=
    Measure.pi fun _ : {a : Fin N // ¬ a.1 < k} ↦ krpPairMeasure
  have : IsProbabilityMeasure μ_ge := by dsimp [μ_ge]; infer_instance
  have hmp_split : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ × ℝ) (fun a ↦ a.1 < k))
      (krpSampleMeasure N) (μ_lt.prod μ_ge) := by
    rw [krpSampleMeasure_def]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ krpPairMeasure) (fun a ↦ a.1 < k)
  let idx_k : {a : Fin N // ¬ a.1 < k} := ⟨⟨k, hk⟩, Nat.lt_irrefl k⟩
  have hmp_eval : MeasurePreserving (Function.eval idx_k) μ_ge krpPairMeasure :=
    measurePreserving_eval (fun _ : {a : Fin N // ¬ a.1 < k} ↦ krpPairMeasure) idx_k
  have hmp_pair : MeasurePreserving (fun ω : Fin N → ℝ × ℝ ↦ (projCoordsLt k ω, ω ⟨k, hk⟩))
      (krpSampleMeasure N) (μ_lt.prod krpPairMeasure) :=
    (MeasurePreserving.id μ_lt |>.prod hmp_eval).comp hmp_split
  have hmp_fst : MeasurePreserving (projCoordsLt (N := N) k) (krpSampleMeasure N) μ_lt :=
    measurePreserving_fst.comp hmp_pair
  have hrect : projCoordsLt k ⁻¹' A ∩ (fun ω : Fin N → ℝ × ℝ ↦ ω ⟨k, hk⟩) ⁻¹' B =
      (fun ω : Fin N → ℝ × ℝ ↦ (projCoordsLt k ω, ω ⟨k, hk⟩)) ⁻¹' (A ×ˢ B) := rfl
  rw [hrect, hmp_pair.measure_preimage (hA.prod hB).nullMeasurableSet, Measure.prod_prod,
    ← hmp_fst.measure_preimage hA.nullMeasurableSet]

private lemma prefixSnoc_surj {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s : KRPPrefix I (k + 1)) :
    ∃ (s_lt : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)), s = prefixSnoc hk s_lt s_k := by
  let s_lt : KRPPrefix I k := fun a ↦ s ⟨a.1, Nat.lt_succ_of_lt a.2⟩
  let s_k : Fin (I ⟨k, hk⟩) := s ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
  refine ⟨s_lt, s_k, funext fun a_sub ↦ ?_⟩
  rcases a_sub with ⟨a, ha⟩
  by_cases hlt : a.1 < k
  · exact (prefixSnoc_lt hk s_lt s_k a hlt).symm
  · have hk_eq : k = a.1 := by omega
    have heq : (⟨k, hk⟩ : Fin N) = a := Fin.ext hk_eq
    subst heq; exact (prefixSnoc_self hk s_lt s_k).symm

private lemma prefixSnoc_inj_iff {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s₁ s₂ : KRPPrefix I k) (x₁ x₂ : Fin (I ⟨k, hk⟩)) :
    prefixSnoc hk s₁ x₁ = prefixSnoc hk s₂ x₂ ↔ s₁ = s₂ ∧ x₁ = x₂ := by
  refine ⟨fun h ↦ ⟨funext fun ⟨a, ha⟩ ↦ ?_, ?_⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  · have h1 := congrFun h ⟨a, Nat.lt_succ_of_lt ha⟩
    rw [prefixSnoc_lt hk s₁ x₁ a ha, prefixSnoc_lt hk s₂ x₂ a ha] at h1; exact h1
  · have h2 := congrFun h ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
    rw [prefixSnoc_self hk s₁ x₁, prefixSnoc_self hk s₂ x₂] at h2; exact h2

/-- Prefix pushforward correctness: `(krpSampleMeasure N).map (ks.samplePrefix k hk) =
(krpPrefixPMF hA k hk).toMeasure`. -/
theorem KRPSampler.map_samplePrefix_eq_krpPrefixPMF {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hA : krpFin ks.U ≠ 0) (k : ℕ) (hk : k ≤ N) :
    (krpSampleMeasure N).map (ks.samplePrefix k hk) = (krpPrefixPMF hA k hk).toMeasure := by
  induction k with
  | zero =>
    apply MeasureTheory.Measure.ext_of_singleton; intro s_lt
    rw [Measure.map_apply (ks.measurable_samplePrefix 0 hk) (measurableSet_singleton s_lt),
      PMF.toMeasure_apply_singleton _ s_lt (measurableSet_singleton s_lt),
      eq_prefixZero s_lt, krpPrefixPMF_zero, PMF.pure_apply_self]
    have hpre : ks.samplePrefix 0 hk ⁻¹' {prefixZero} = Set.univ := by
      ext ω; simp [KRPSampler.samplePrefix_def, KRPSampler.sampleState]
    rw [hpre, measure_univ]
  | succ k ih =>
    have hk_lt : k < N := hk
    apply MeasureTheory.Measure.ext_of_singleton; intro s_next
    obtain ⟨s_lt, s_k, rfl⟩ := prefixSnoc_surj hk_lt s_next
    rw [Measure.map_apply (ks.measurable_samplePrefix (k + 1) hk) (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    let A : Set ({a : Fin N // a.1 < k} → ℝ × ℝ) := prefixOnCoords ks k hk_lt.le ⁻¹' {s_lt}
    let qfun := twoStageQuery (ks.buildStage1Sampler ⟨k, hk_lt⟩) (ks.Z ⟨k, hk_lt⟩)
      (krpFutureGram_posSemidef ks.U ⟨k, hk_lt⟩) (krpHistory ks.U s_lt)
    let B : Set (ℝ × ℝ) := qfun ⁻¹' {s_k}
    have hA_meas : MeasurableSet A :=
      measurable_prefixOnCoords ks k hk_lt.le (measurableSet_singleton s_lt)
    have hB_meas : MeasurableSet B := measurable_twoStageQuery _ _ _ _ (measurableSet_singleton s_k)
    have hpre : ks.samplePrefix (k + 1) hk ⁻¹' {prefixSnoc hk_lt s_lt s_k} =
        projCoordsLt k ⁻¹' A ∩ (fun ω ↦ ω ⟨k, hk_lt⟩) ⁻¹' B := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, A, B, qfun]
      rw [samplePrefix_eq_prefixOnCoords ks (k + 1) hk ω]; dsimp only [prefixOnCoords, projCoordsLt]
      rw [prefixSnoc_inj_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
    have hprev_pre : projCoordsLt k ⁻¹' A = ks.samplePrefix k hk_lt.le ⁻¹' {s_lt} := by
      ext ω; simp [A, samplePrefix_eq_prefixOnCoords]
    have hprev_val : krpSampleMeasure N (projCoordsLt k ⁻¹' A) =
        krpPrefixPMF hA k hk_lt.le s_lt := by
      have hmap_prev := congrArg (fun μ ↦ μ {s_lt}) (ih hk_lt.le)
      rw [Measure.map_apply (ks.measurable_samplePrefix k hk_lt.le) (measurableSet_singleton s_lt),
        PMF.toMeasure_apply_singleton _ s_lt (measurableSet_singleton s_lt)] at hmap_prev
      rwa [hprev_pre]
    rw [hpre, krpSampleMeasure_inter_coord_eq_mul hk_lt hA_meas hB_meas, hprev_val]
    rw [krpPrefixPMF_succ hA hk, PMF.bindOnSupport_apply, tsum_eq_single s_lt]
    · split_ifs with hs0
      · simp [hs0]
      · congr 1
        have hC_pos := krpPrefixPMF_rowNormConst_pos hA hk_lt
          ((PMF.mem_support_iff _ s_lt).mpr hs0)
        have h2stage := map_krpPairMeasure_twoStageQuery
          (ks.buildStage1Sampler ⟨k, hk_lt⟩) (ks.Z ⟨k, hk_lt⟩)
          (krpFutureGram_posSemidef ks.U ⟨k, hk_lt⟩) (krpHistory ks.U s_lt)
          (ks.buildStage1Sampler_U ⟨k, hk_lt⟩)
          ((ks.buildStage1Sampler_Y ⟨k, hk_lt⟩).trans (ks.factorGram_eq ⟨k, hk_lt⟩))
          (ks.hZ_U ⟨k, hk_lt⟩) (ks.hZ_Y ⟨k, hk_lt⟩) hC_pos
        have hB_val : krpPairMeasure B =
            (rowDistPMF (krpFutureGram_posSemidef ks.U ⟨k, hk_lt⟩) hC_pos) s_k := by
          have heval := congrArg (fun μ ↦ μ {s_k}) h2stage
          rw [Measure.map_apply (measurable_twoStageQuery _ _ _ _) (measurableSet_singleton s_k),
            rowDistPMF_toMeasure_singleton] at heval
          simpa only [B, qfun, rowDistPMF_apply] using heval
        rw [hB_val, PMF.map_apply, tsum_eq_single s_k]
        · simp
        · intro b hb; split_ifs with heq
          · exact absurd ((prefixSnoc_inj_iff hk_lt _ _ _ _).mp heq.symm).2 hb
          · rfl
    · intro a ha; split_ifs with ha0
      · exact mul_zero _
      · rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
        split_ifs with heq
        · exact absurd ((prefixSnoc_inj_iff hk_lt _ _ _ _).mp heq.symm).1 ha
        · rfl

/-- Draws a single full Khatri-Rao row multi-index `∀ k : Fin N, Fin (I k)` via Algorithm 2. -/
noncomputable def KRPSampler.sampleOne {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (ω : Fin N → ℝ × ℝ) : ∀ k : Fin N, Fin (I k) :=
  prefixFullEquiv (ks.samplePrefix N le_rfl ω)

/-- Definitional expansion of `KRPSampler.sampleOne`. -/
theorem KRPSampler.sampleOne_def {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (ω : Fin N → ℝ × ℝ) : ks.sampleOne ω = prefixFullEquiv (ks.samplePrefix N le_rfl ω) := by rfl

/-- Measurability of `ks.sampleOne`. -/
theorem KRPSampler.measurable_sampleOne {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) :
    Measurable ks.sampleOne :=
  (measurable_of_finite_dom prefixFullEquiv).comp (ks.measurable_samplePrefix N le_rfl)

/-- **Single-draw distributional exactness**: for `krpFin ks.U ≠ 0`, pushing forward
`krpSampleMeasure N` under `ks.sampleOne` yields `(rowLeveragePMF hA).toMeasure`. -/
theorem KRPSampler.map_sampleOne_eq_rowLeveragePMF {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hA : krpFin ks.U ≠ 0) :
    (krpSampleMeasure N).map ks.sampleOne = (rowLeveragePMF hA).toMeasure := by
  have hcomp : ks.sampleOne = prefixFullEquiv ∘ ks.samplePrefix N le_rfl := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite_dom prefixFullEquiv)
    (ks.measurable_samplePrefix N le_rfl), ks.map_samplePrefix_eq_krpPrefixPMF hA N le_rfl,
    PMF.toMeasure_map prefixFullEquiv (krpPrefixPMF hA N le_rfl)
      (measurable_of_finite_dom prefixFullEquiv),
    ← krpSequentialPMF_def, krpSequentialPMF_eq_rowLeveragePMF]

/-- Draws a batch of `J` Khatri-Rao row multi-indices via Algorithm 2 (`KRPSample`). -/
noncomputable def KRPSampler.sampleBatch {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) : Fin J → ∀ k : Fin N, Fin (I k) :=
  fun d ↦ ks.sampleOne (ω d)

/-- Sample `d` of `ks.sampleBatch J ω` equals `ks.sampleOne (ω d)`. -/
@[simp, grind =]
theorem KRPSampler.sampleBatch_apply {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (d : Fin J) :
    ks.sampleBatch J ω d = ks.sampleOne (ω d) := by rfl

/-- Measurability of `ks.sampleBatch J`. -/
theorem KRPSampler.measurable_sampleBatch {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (J : ℕ) : Measurable (ks.sampleBatch J) :=
  measurable_pi_iff.mpr fun d ↦ ks.measurable_sampleOne.comp (measurable_pi_apply d)

/-- **Batch distributional exactness (Theorem 1.1 part 2)**: pushing forward `krpBatchMeasure J N`
under `ks.sampleBatch J` produces `J` i.i.d. draws from `(rowLeveragePMF hA).toMeasure`. -/
theorem KRPSampler.map_sampleBatch_eq_productMeasure {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hA : krpFin ks.U ≠ 0) (J : ℕ) :
    (krpBatchMeasure J N).map (ks.sampleBatch J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure := by
  have : ∀ _ : Fin J, SigmaFinite ((krpSampleMeasure N).map ks.sampleOne) := fun _ ↦ by
    rw [ks.map_sampleOne_eq_rowLeveragePMF hA]; infer_instance
  have hfn : ks.sampleBatch J = fun ω d ↦ ks.sampleOne (ω d) := rfl
  rw [krpBatchMeasure_def, hfn]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin J ↦ krpSampleMeasure N)
    (f := fun _ : Fin J ↦ ks.sampleOne) (fun _ ↦ ks.measurable_sampleOne.aemeasurable)
  simpa only [ks.map_sampleOne_eq_rowLeveragePMF hA] using hpi

/-! ### 5. Low-Memory Loop-Interchanged Execution (`O(R^3)` Scratch Space) -/

/-- Outer-mode loop-interchanged recursion (Appendix A.6 lines 1457–1476): at mode `k`, builds a
single stage-1 sampler `E_k` (`O(R^3)` scratch), updates all `J` history vectors `(s_{<k, d}, h_d)`,
and discards `E_k` before advancing to `k + 1`. -/
noncomputable def KRPSampler.sampleBatchLowMemAux {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    ∀ (k : ℕ), k ≤ N → (Fin J → KRPPrefix I k × (Fin R → ℝ))
  | 0, _ => fun _ ↦ (prefixZero, 1)
  | k + 1, hk1 =>
    let prev := ks.sampleBatchLowMemAux J ω k (Nat.le_of_succ_le hk1)
    let E_k := ks.buildStage1Sampler ⟨k, hk1⟩
    fun d ↦ ks.krpStepUpdate hk1 E_k (prev d) (ω d ⟨k, hk1⟩)

/-- Low-memory `J`-sample Khatri-Rao batch query using `O(R^3)` stage-1 scratch space. -/
noncomputable def KRPSampler.sampleBatchLowMem {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    Fin J → ∀ k : Fin N, Fin (I k) :=
  fun d ↦ prefixFullEquiv (ks.sampleBatchLowMemAux J ω N le_rfl d).1

/-- Zero-step equation for `KRPSampler.sampleBatchLowMemAux`. -/
@[simp]
theorem KRPSampler.sampleBatchLowMemAux_zero {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (h0 : 0 ≤ N) :
    ks.sampleBatchLowMemAux J ω 0 h0 = fun _ ↦ (prefixZero, 1) := by rfl

/-- Step equation for `KRPSampler.sampleBatchLowMemAux`. -/
@[simp]
theorem KRPSampler.sampleBatchLowMemAux_succ {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (k : ℕ) (hk1 : k + 1 ≤ N) :
    ks.sampleBatchLowMemAux J ω (k + 1) hk1 =
      fun d ↦ ks.krpStepUpdate hk1 (ks.buildStage1Sampler ⟨k, hk1⟩)
        (ks.sampleBatchLowMemAux J ω k (Nat.le_of_succ_le hk1) d) (ω d ⟨k, hk1⟩) := by rfl

/-- Definitional expansion of `KRPSampler.sampleBatchLowMem`. -/
theorem KRPSampler.sampleBatchLowMem_def {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    ks.sampleBatchLowMem J ω =
      fun d ↦ prefixFullEquiv (ks.sampleBatchLowMemAux J ω N le_rfl d).1 := by rfl

private lemma sampleBatchLowMemAux_eq_sampleState {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ)
    (k : ℕ) (hk : k ≤ N) (d : Fin J) :
    ks.sampleBatchLowMemAux J ω k hk d = ks.sampleState k hk (ω d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [KRPSampler.sampleBatchLowMemAux, KRPSampler.sampleState]
    rw [ih (Nat.le_of_succ_le hk)]

/-- **Exact loop-interchange equivalence**: `ks.sampleBatchLowMem J` produces the identical output
as `ks.sampleBatch J` on every randomness realization `ω`. -/
theorem KRPSampler.sampleBatchLowMem_eq_sampleBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) : ks.sampleBatchLowMem J = ks.sampleBatch J := by
  funext ω d
  change prefixFullEquiv (ks.sampleBatchLowMemAux J ω N le_rfl d).1 =
    prefixFullEquiv (ks.sampleState N le_rfl (ω d)).1
  rw [sampleBatchLowMemAux_eq_sampleState]

/-- Distributional exactness of `ks.sampleBatchLowMem J`. -/
theorem KRPSampler.map_sampleBatchLowMem_eq_productMeasure {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hA : krpFin ks.U ≠ 0) (J : ℕ) :
    (krpBatchMeasure J N).map (ks.sampleBatchLowMem J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure := by
  rw [ks.sampleBatchLowMem_eq_sampleBatch]; exact ks.map_sampleBatch_eq_productMeasure hA J

section LeastSquaresGuarantee

open scoped Matrix.Norms.Frobenius

local instance instIsProbabilityMeasureKrpBatchDense (J N : ℕ) :
    IsProbabilityMeasure (krpBatchMeasure J N) :=
  isProbabilityMeasure_krpBatchMeasure J N

/-- **End-to-end dense KRP sketched least-squares Frobenius guarantee** (combining Theorem 1.1
with Theorem 2.1 on `A = U_1 ⊙ ... ⊙ U_N`): drawing `J` row samples via `ks.sampleBatch J` from
`krpBatchMeasure J N` achieves `(1 + ε)` Frobenius residual optimality with probability at least
`1 - δ`. -/
theorem KRPSampler.sampleBatch_least_squares_guarantee {N R : ℕ} {I : Fin N → ℕ}
    {k_col : Type*} [Fintype k_col] (ks : KRPSampler I R)
    (hA : krpFin ks.U ≠ 0) (B : Matrix (∀ k : Fin N, Fin (I k)) k_col ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let q : (∀ k : Fin N, Fin (I k)) → ℝ := fun i ↦ (rowLeveragePMF hA i).toReal
    1 - δ ≤ (krpBatchMeasure J N).real
      {d : Fin J → Fin N → ℝ × ℝ | ∀ X_hat : Matrix (Fin R) k_col ℝ,
        (leverageSamplingMatrix q (ks.sampleBatch J d) * krpFin ks.U).IsMatrixLeastSquaresSol
          (leverageSamplingMatrix q (ks.sampleBatch J d) * B) X_hat →
        ∀ X : Matrix (Fin R) k_col ℝ,
          ‖krpFin ks.U * X_hat - B‖ ≤ (1 + ε) * ‖krpFin ks.U * X - B‖} := by
  intro q
  have hJ' : 36 * (Fintype.card (Fin R) : ℝ) *
      max (Real.log ((Fintype.card (Fin R) : ℝ) / δ)) (1 / (ε * δ)) ≤ J := by
    simpa only [Fintype.card_fin] using hJ
  have hls := leverage_score_least_squares_guarantee hA B hε0 hε1 hδ0 hδ1 hJ'
  let S : Set (Fin J → ∀ k : Fin N, Fin (I k)) :=
    {x | ∀ X_hat : Matrix (Fin R) k_col ℝ,
      (leverageSamplingMatrix q x * krpFin ks.U).IsMatrixLeastSquaresSol
        (leverageSamplingMatrix q x * B) X_hat →
      ∀ X : Matrix (Fin R) k_col ℝ,
        ‖krpFin ks.U * X_hat - B‖ ≤ (1 + ε) * ‖krpFin ks.U * X - B‖}
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have heq : (Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure).real S =
      (krpBatchMeasure J N).real (ks.sampleBatch J ⁻¹' S) := by
    rw [← ks.map_sampleBatch_eq_productMeasure hA J, Measure.real_def, Measure.real_def,
      Measure.map_apply (ks.measurable_sampleBatch J) hS_meas]
  exact le_trans hls (le_of_eq heq)

/-- **Low-memory end-to-end dense KRP sketched least-squares Frobenius guarantee**: drawing `J`
samples via `ks.sampleBatchLowMem J` (`O(R^3)` scratch) achieves the identical `(1 + ε)` Frobenius
residual optimality with probability at least `1 - δ`. -/
theorem KRPSampler.sampleBatchLowMem_least_squares_guarantee {N R : ℕ} {I : Fin N → ℕ}
    {k_col : Type*} [Fintype k_col] (ks : KRPSampler I R)
    (hA : krpFin ks.U ≠ 0) (B : Matrix (∀ k : Fin N, Fin (I k)) k_col ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let q : (∀ k : Fin N, Fin (I k)) → ℝ := fun i ↦ (rowLeveragePMF hA i).toReal
    1 - δ ≤ (krpBatchMeasure J N).real
      {d : Fin J → Fin N → ℝ × ℝ | ∀ X_hat : Matrix (Fin R) k_col ℝ,
        (leverageSamplingMatrix q (ks.sampleBatchLowMem J d) * krpFin ks.U).IsMatrixLeastSquaresSol
          (leverageSamplingMatrix q (ks.sampleBatchLowMem J d) * B) X_hat →
        ∀ X : Matrix (Fin R) k_col ℝ,
          ‖krpFin ks.U * X_hat - B‖ ≤ (1 + ε) * ‖krpFin ks.U * X - B‖} := by
  simpa only [ks.sampleBatchLowMem_eq_sampleBatch J] using
    ks.sampleBatch_least_squares_guarantee hA B hε0 hε1 hδ0 hδ1 hJ

end LeastSquaresGuarantee

/-! ### 6. Arbitrary-Subset and Leave-One-Out Khatri-Rao Sampling -/

/-- Restricts `ks : KRPSampler I R` to any injected mode subfamily `e : Fin M ↪ Fin N` in `O(1)`
by reusing the already-constructed `ks.Z (e m)` and `ks.G (e m)` without rebuilding any tree. -/
def KRPSampler.restrictSubfamily {M N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (e : Fin M ↪ Fin N) : KRPSampler (fun m ↦ I (e m)) R where
  U := subfamilyFactors ks.U e
  hR := ks.hR
  hI m := ks.hI (e m)
  Z m := ks.Z (e m)
  G m := ks.G (e m)
  hZ_U m := (ks.hZ_U (e m)).trans (subfamilyFactors_apply ks.U e m).symm
  hZ_Y m := ks.hZ_Y (e m)
  hG_none_iff m := ks.hG_none_iff (e m)
  hG_some_eq m M0 hM := (ks.hG_some_eq (e m) M0 hM).trans (by rw [subfamilyFactors_apply])

/-- Factor matrices of `ks.restrictSubfamily e`. -/
@[simp, grind =]
theorem KRPSampler.restrictSubfamily_U {M N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (e : Fin M ↪ Fin N) : (ks.restrictSubfamily e).U = subfamilyFactors ks.U e := by rfl

/-- Draws one row multi-index from the Khatri-Rao product of the subfamily `e : Fin M ↪ Fin N`. -/
noncomputable def KRPSampler.sampleSubfamilyOne {M N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (e : Fin M ↪ Fin N) (ω : Fin M → ℝ × ℝ) :
    ∀ m : Fin M, Fin (I (e m)) := (ks.restrictSubfamily e).sampleOne ω

/-- Measurability of `ks.sampleSubfamilyOne e`. -/
theorem KRPSampler.measurable_sampleSubfamilyOne {M N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (e : Fin M ↪ Fin N) : Measurable (ks.sampleSubfamilyOne e) :=
  (ks.restrictSubfamily e).measurable_sampleOne

/-- Single-draw distributional exactness on any Khatri-Rao subfamily `e : Fin M ↪ Fin N`. -/
theorem KRPSampler.map_sampleSubfamilyOne_eq_rowLeveragePMF {M N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (e : Fin M ↪ Fin N) (hSub : krpFin (subfamilyFactors ks.U e) ≠ 0) :
    (krpSampleMeasure M).map (ks.sampleSubfamilyOne e) = (rowLeveragePMF hSub).toMeasure :=
  (ks.restrictSubfamily e).map_sampleOne_eq_rowLeveragePMF hSub

/-- Draws `J` samples from the Khatri-Rao product of the subfamily `e : Fin M ↪ Fin N` in
low-memory `O(R^3)`-scratch mode. -/
noncomputable def KRPSampler.sampleSubfamilyBatch {M N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (e : Fin M ↪ Fin N) (J : ℕ) (ω : Fin J → Fin M → ℝ × ℝ) :
    Fin J → ∀ m : Fin M, Fin (I (e m)) := (ks.restrictSubfamily e).sampleBatchLowMem J ω

/-- Measurability of `ks.sampleSubfamilyBatch e J`. -/
theorem KRPSampler.measurable_sampleSubfamilyBatch {M N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (e : Fin M ↪ Fin N) (J : ℕ) :
    Measurable (ks.sampleSubfamilyBatch e J) := by
  have heq : ks.sampleSubfamilyBatch e J = (ks.restrictSubfamily e).sampleBatch J :=
    (ks.restrictSubfamily e).sampleBatchLowMem_eq_sampleBatch J
  rw [heq]; exact (ks.restrictSubfamily e).measurable_sampleBatch J

/-- **Arbitrary-subfamily batch exactness (Theorem 1.1 part 2)**: `ks.sampleSubfamilyBatch e J`
pushes forward `krpBatchMeasure J M` to `J` i.i.d. draws from `(rowLeveragePMF hSub).toMeasure`. -/
theorem KRPSampler.map_sampleSubfamilyBatch_eq_productMeasure {M N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (e : Fin M ↪ Fin N) (hSub : krpFin (subfamilyFactors ks.U e) ≠ 0)
    (J : ℕ) :
    (krpBatchMeasure J M).map (ks.sampleSubfamilyBatch e J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hSub).toMeasure :=
  (ks.restrictSubfamily e).map_sampleBatchLowMem_eq_productMeasure hSub J

/-- Draws one mixed-radix row index of `krpLeaveOneOut ks.U j` excluding mode `j`. -/
noncomputable def KRPSampler.sampleLeaveOneOutOne {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) (ω : Fin (N - 1) → ℝ × ℝ) :
    Fin (∏ k ∈ Finset.univ.erase j, I k) :=
  leaveOneOutRowEquiv I j (ks.sampleSubfamilyOne (otherModesEmbedding j) ω)

/-- Measurability of `ks.sampleLeaveOneOutOne j`. -/
theorem KRPSampler.measurable_sampleLeaveOneOutOne {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) : Measurable (ks.sampleLeaveOneOutOne j) :=
  (measurable_of_finite_dom (leaveOneOutRowEquiv I j)).comp
    (ks.measurable_sampleSubfamilyOne (otherModesEmbedding j))

/-- Single-draw leave-one-out pushforward exactness for `krpLeaveOneOut ks.U j ≠ 0`. -/
theorem KRPSampler.map_sampleLeaveOneOutOne_eq_rowLeveragePMF {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) (hU : krpLeaveOneOut ks.U j ≠ 0) :
    (krpSampleMeasure (N - 1)).map (ks.sampleLeaveOneOutOne j) =
      (rowLeveragePMF hU).toMeasure := by
  have hSub : krpFin (subfamilyFactors ks.U (otherModesEmbedding j)) ≠ 0 :=
    (krpLeaveOneOut_ne_zero_iff ks.U j).mp hU
  have hcomp : ks.sampleLeaveOneOutOne j =
      leaveOneOutRowEquiv I j ∘ ks.sampleSubfamilyOne (otherModesEmbedding j) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite_dom (leaveOneOutRowEquiv I j))
    (ks.measurable_sampleSubfamilyOne (otherModesEmbedding j)),
    ks.map_sampleSubfamilyOne_eq_rowLeveragePMF (otherModesEmbedding j) hSub,
    PMF.toMeasure_map (leaveOneOutRowEquiv I j) (rowLeveragePMF hSub)
      (measurable_of_finite_dom (leaveOneOutRowEquiv I j)),
    map_leaveOneOutRowEquiv_rowLeveragePMF ks.U j hU]

/-- Draws a batch of `J` leave-one-out row indices of `krpLeaveOneOut ks.U j` via low-memory
Algorithm 2 (`KRPSample(j, J)`). -/
noncomputable def KRPSampler.sampleLeaveOneOutBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) (J : ℕ) (ω : Fin J → Fin (N - 1) → ℝ × ℝ) :
    Fin J → Fin (∏ k ∈ Finset.univ.erase j, I k) :=
  fun d ↦ leaveOneOutRowEquiv I j (ks.sampleSubfamilyBatch (otherModesEmbedding j) J ω d)

/-- Sample `d` of `ks.sampleLeaveOneOutBatch j J ω` equals `ks.sampleLeaveOneOutOne j (ω d)`. -/
@[simp, grind =]
theorem KRPSampler.sampleLeaveOneOutBatch_apply {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) (J : ℕ) (ω : Fin J → Fin (N - 1) → ℝ × ℝ) (d : Fin J) :
    ks.sampleLeaveOneOutBatch j J ω d = ks.sampleLeaveOneOutOne j (ω d) := by
  dsimp only [KRPSampler.sampleLeaveOneOutBatch, KRPSampler.sampleSubfamilyBatch]
  have heq := congrFun (congrFun
    ((ks.restrictSubfamily (otherModesEmbedding j)).sampleBatchLowMem_eq_sampleBatch J) ω) d
  rw [heq]; rfl

/-- Measurability of `ks.sampleLeaveOneOutBatch j J`. -/
theorem KRPSampler.measurable_sampleLeaveOneOutBatch {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) (J : ℕ) :
    Measurable (ks.sampleLeaveOneOutBatch j J) := by
  have heq : ks.sampleLeaveOneOutBatch j J = fun ω d ↦ ks.sampleLeaveOneOutOne j (ω d) :=
    funext fun ω ↦ funext fun d ↦ ks.sampleLeaveOneOutBatch_apply j J ω d
  rw [heq]
  exact measurable_pi_iff.mpr fun d ↦
    (ks.measurable_sampleLeaveOneOutOne j).comp (measurable_pi_apply d)

/-- **Leave-one-out batch pushforward exactness**: for `hU : krpLeaveOneOut ks.U j ≠ 0`, pushing
forward `krpBatchMeasure J (N - 1)` under `ks.sampleLeaveOneOutBatch j J` yields `J` i.i.d. draws
from `(rowLeveragePMF hU).toMeasure`, matching `sketched_cpAls_mode_guarantee`. -/
theorem KRPSampler.map_sampleLeaveOneOutBatch_eq_productMeasure {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (j : Fin N) (hU : krpLeaveOneOut ks.U j ≠ 0) (J : ℕ) :
    (krpBatchMeasure J (N - 1)).map (ks.sampleLeaveOneOutBatch j J) =
      Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hU).toMeasure := by
  have heq : ks.sampleLeaveOneOutBatch j J = fun ω d ↦ ks.sampleLeaveOneOutOne j (ω d) :=
    funext fun ω ↦ funext fun d ↦ ks.sampleLeaveOneOutBatch_apply j J ω d
  have : ∀ _ : Fin J, SigmaFinite ((krpSampleMeasure (N - 1)).map (ks.sampleLeaveOneOutOne j)) :=
    fun _ ↦ by rw [ks.map_sampleLeaveOneOutOne_eq_rowLeveragePMF j hU]; infer_instance
  rw [heq, krpBatchMeasure_def]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin J ↦ krpSampleMeasure (N - 1))
    (f := fun _ : Fin J ↦ ks.sampleLeaveOneOutOne j)
    (fun _ ↦ (ks.measurable_sampleLeaveOneOutOne j).aemeasurable)
  simpa only [ks.map_sampleLeaveOneOutOne_eq_rowLeveragePMF j hU] using hpi

/-! ### 7. Balanced Tree Depth Invariant (`depthBound`) -/

/-- Tree depth invariant ensuring every second-stage tree `Z j` of `ks : KRPSampler I R` has
balanced depth `≤ Nat.clog 2 ⌈I j / R⌉`. -/
def KRPSampler.depthBound {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R) : Prop :=
  ∀ (j : Fin N) (t : SegTree R),
    (ks.Z j).tree = some t → t.depth ≤ Nat.clog 2 ((I j + R - 1) / R)

/-- Eliminator for `KRPSampler.depthBound` across module boundaries. -/
theorem KRPSampler.depthBound_apply {N R : ℕ} {I : Fin N → ℕ} {ks : KRPSampler I R}
    (hdb : ks.depthBound) (j : Fin N) {t : SegTree R} (ht : (ks.Z j).tree = some t) :
    t.depth ≤ Nat.clog 2 ((I j + R - 1) / R) :=
  hdb j t ht

/-- `constructKRPSampler` satisfies `depthBound`. -/
theorem constructKRPSampler_depthBound {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) :
    (constructKRPSampler U hR hI).depthBound := fun j _ ht ↦
  buildRowSampler_tree_depth_le (U j) (Matrix.of 1) allOnes_posSemidef hR (hI j) ht

/-- `KRPSampler.updateEntry` preserves `depthBound`. -/
theorem KRPSampler.updateEntry_depthBound {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (hdb : ks.depthBound) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntry j r c u_hat).depthBound := by
  intro j' t' ht'
  rcases eq_or_ne j' j with rfl | hj
  · simp only [KRPSampler.updateEntry, Function.update_self, RowSampler.updateEntry_tree,
      Option.map_eq_some_iff] at ht'
    rcases ht' with ⟨t, ht, rfl⟩
    rw [SegTree.updateEntry_depth]
    exact hdb j' t ht
  · simp only [KRPSampler.updateEntry, Function.update_of_ne hj] at ht'
    exact hdb j' t' ht'

/-- `KRPSampler.updateMatrix` preserves `depthBound`. -/
theorem KRPSampler.updateMatrix_depthBound {N R : ℕ} {I : Fin N → ℕ} (ks : KRPSampler I R)
    (hdb : ks.depthBound) (j : Fin N) (U_new : Matrix (Fin (I j)) (Fin R) ℝ) :
    (ks.updateMatrix j U_new).depthBound := by
  intro j' t' ht'
  rcases eq_or_ne j' j with rfl | hj
  · simp only [KRPSampler.updateMatrix, Function.update_self] at ht'
    exact buildRowSampler_tree_depth_le U_new (Matrix.of 1) allOnes_posSemidef ks.hR (ks.hI j') ht'
  · simp only [KRPSampler.updateMatrix, Function.update_of_ne hj] at ht'
    exact hdb j' t' ht'

/-- `KRPSampler.restrictSubfamily` preserves `depthBound`. -/
theorem KRPSampler.restrictSubfamily_depthBound {M N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hdb : ks.depthBound) (e : Fin M ↪ Fin N) :
    (ks.restrictSubfamily e).depthBound := by
  intro m t ht
  rw [show (ks.restrictSubfamily e).Z m = ks.Z (e m) from rfl] at ht
  exact hdb (e m) t ht

end Papers.arxiv_2301_12584
