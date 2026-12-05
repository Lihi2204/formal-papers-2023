module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Clenet, François Massol, Jamal
   Najim, "Impact of a block structure on the Lotka-Volterra model", arXiv:2311.09470 (v1),
   https://arxiv.org/abs/2311.09470. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Core Definitions for the Block-Structured Lotka-Volterra Model

Canonical definitions and basic algebraic/norm identities for the Lotka-Volterra dynamical system
with block-structured interaction networks: contiguous community partitions, membership and scaled
Hadamard interaction matrices, variance-profile and reduced community strength matrices, `L^∞`
vector and induced matrix operator norms, Lotka-Volterra and LCP equilibria, surviving-species
observables and Gaussian tail heuristics, co-feasibility thresholds, Stieltjes transforms, and full
and community-reduced quadratic vector equations.

## Main declarations
* `Papers.arxiv_2311_09470.blockInteractionMatrix`, `Papers.arxiv_2311_09470.qveProfileMatrix`
* `Papers.arxiv_2311_09470.IsLVEquilibrium`, `Papers.arxiv_2311_09470.IsFeasibleLVEquilibrium`,
  `Papers.arxiv_2311_09470.IsNonInvadableEquilibrium`
* `Papers.arxiv_2311_09470.IsSurvivingHeuristicsSolution`, `Papers.arxiv_2311_09470.heurMean`,
  `Papers.arxiv_2311_09470.survivingTruncGaussianDensity`
* `Papers.arxiv_2311_09470.critFeasThreshold`, `Papers.arxiv_2311_09470.strengthSqBetaVec`,
  `Papers.arxiv_2311_09470.coFeasKappaMatrix`, `Papers.arxiv_2311_09470.stieltjesTransform`,
  `Papers.arxiv_2311_09470.IsQVESolution`, `Papers.arxiv_2311_09470.IsReducedBlockQVESolution`

## Source correspondence
* `arXiv:2311.09470v1` (`Review2_main_maths.tex`): `\label{eq:LV}`,
  `\label{eq:fea_fixed_b_blocks}`.

## Formalization Notes
None.

All definitions and theorems in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_09470

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

/-! ### 1. Block Partition, Community Proportions, and Membership Matrix -/

/-- Block-size vector `![n₁, n₂]` for a two-community ecosystem. -/
def twoBlockSizes (n₁ n₂ : ℕ) : Fin 2 → ℕ := ![n₁, n₂]
theorem twoBlockSizes_def (n₁ n₂ : ℕ) : twoBlockSizes n₁ n₂ = ![n₁, n₂] := by rfl
@[simp] theorem twoBlockSizes_zero (n₁ n₂ : ℕ) : twoBlockSizes n₁ n₂ 0 = n₁ := by rfl
@[simp] theorem twoBlockSizes_one (n₁ n₂ : ℕ) : twoBlockSizes n₁ n₂ 1 = n₂ := by rfl

/-- Starting index offset `∑_{j < i} n_j` of community `i` in the contiguous species ordering. -/
def blockOffset {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), blockSize j
theorem blockOffset_def {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) :
    blockOffset blockSize i = ∑ j ∈ Finset.univ.filter (· < i), blockSize j := by rfl
@[simp] theorem blockOffset_twoBlockSizes_zero (n₁ n₂ : ℕ) :
    blockOffset (twoBlockSizes n₁ n₂) 0 = 0 := by simp [blockOffset]
@[simp] theorem blockOffset_twoBlockSizes_one (n₁ n₂ : ℕ) :
    blockOffset (twoBlockSizes n₁ n₂) 1 = n₁ := by
  rw [blockOffset_def, show Finset.univ.filter (· < (1 : Fin 2)) = {0} by decide]; simp

/-- Total number of species `n = ∑_i n_i` across all `b` communities. -/
def totalSpecies {b : ℕ} (blockSize : Fin b → ℕ) : ℕ := ∑ i : Fin b, blockSize i
theorem totalSpecies_def {b : ℕ} (blockSize : Fin b → ℕ) :
    totalSpecies blockSize = ∑ i : Fin b, blockSize i := by rfl
@[simp] theorem totalSpecies_twoBlockSizes (n₁ n₂ : ℕ) :
    totalSpecies (twoBlockSizes n₁ n₂) = n₁ + n₂ := by simp [totalSpecies, Fin.sum_univ_two]

private lemma blockOffset_add_le_of_lt {b : ℕ} (blockSize : Fin b → ℕ) {i₁ i₂ : Fin b}
    (h : i₁ < i₂) : blockOffset blockSize i₁ + blockSize i₁ ≤ blockOffset blockSize i₂ := by
  have hnotmem : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
  calc blockOffset blockSize i₁ + blockSize i₁
      = ∑ j ∈ insert i₁ (Finset.univ.filter (· < i₁)), blockSize j := by
        rw [Finset.sum_insert hnotmem, add_comm, blockOffset]
    _ ≤ ∑ j ∈ Finset.univ.filter (· < i₂), blockSize j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.elim (fun h1 ↦ h1 ▸ h) (fun h1 ↦ h1.trans h)
    _ = blockOffset blockSize i₂ := rfl
/-- Each community interval `[blockOffset i, blockOffset i + blockSize i)` lies below `n`. -/
theorem blockOffset_add_le_totalSpecies {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) :
    blockOffset blockSize i + blockSize i ≤ totalSpecies blockSize := by
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  calc blockOffset blockSize i + blockSize i
      = ∑ j ∈ insert i (Finset.univ.filter (· < i)), blockSize j := by
        rw [Finset.sum_insert hnotmem, add_comm, blockOffset]
    _ ≤ ∑ j ∈ Finset.univ, blockSize j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    _ = totalSpecies blockSize := rfl

private def blockSigmaToFin {b : ℕ} (blockSize : Fin b → ℕ)
    (p : Σ i : Fin b, Fin (blockSize i)) : Fin (totalSpecies blockSize) :=
  ⟨blockOffset blockSize p.1 + p.2.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _)
    (blockOffset_add_le_totalSpecies blockSize p.1)⟩
private lemma bijective_blockSigmaToFin {b : ℕ} (blockSize : Fin b → ℕ) :
    Function.Bijective (blockSigmaToFin blockSize) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_, by rw [totalSpecies_def, Fintype.card_fin]; simp⟩
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
  have hval : blockOffset blockSize i₁ + r₁.val = blockOffset blockSize i₂ + r₂.val :=
    congrArg Fin.val h
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := blockOffset_add_le_of_lt blockSize hlt; have := r₁.isLt; omega
  · congr; exact Fin.ext (by omega)
  · have := blockOffset_add_le_of_lt blockSize hgt; have := r₂.isLt; omega

/-- Canonical order-preserving bijection between `(i : Fin b) × Fin (blockSize i)` and the global
species index set `Fin (totalSpecies blockSize)` via contiguous intervals. -/
def blockSigmaEquiv {b : ℕ} (blockSize : Fin b → ℕ) :
    (Σ i : Fin b, Fin (blockSize i)) ≃ Fin (totalSpecies blockSize) :=
  Equiv.ofBijective (blockSigmaToFin blockSize) (bijective_blockSigmaToFin blockSize)
theorem blockSigmaEquiv_def {b : ℕ} (blockSize : Fin b → ℕ) (p : Σ i : Fin b, Fin (blockSize i)) :
    (blockSigmaEquiv blockSize p).val = blockOffset blockSize p.1 + p.2.val := by rfl
@[simp] theorem val_blockSigmaEquiv_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (p : Σ i : Fin b, Fin (blockSize i)) :
    (blockSigmaEquiv blockSize p).val = blockOffset blockSize p.1 + p.2.val := by rfl

/-- Community index assigned to global species index `k`. -/
def communityOf {b : ℕ} (blockSize : Fin b → ℕ) (k : Fin (totalSpecies blockSize)) : Fin b :=
  ((blockSigmaEquiv blockSize).symm k).1
theorem communityOf_def {b : ℕ} (blockSize : Fin b → ℕ) (k : Fin (totalSpecies blockSize)) :
    communityOf blockSize k = ((blockSigmaEquiv blockSize).symm k).1 := by rfl
@[simp] theorem communityOf_blockSigmaEquiv {b : ℕ} (blockSize : Fin b → ℕ)
    (p : Σ i : Fin b, Fin (blockSize i)) :
    communityOf blockSize (blockSigmaEquiv blockSize p) = p.1 := by simp [communityOf]
/-- Characterization of `communityOf blockSize k = i` by contiguous index bounds. -/
theorem communityOf_eq_iff {b : ℕ} (blockSize : Fin b → ℕ)
    (k : Fin (totalSpecies blockSize)) (i : Fin b) :
    communityOf blockSize k = i ↔
      blockOffset blockSize i ≤ k.val ∧ k.val < blockOffset blockSize i + blockSize i := by
  constructor
  · intro hi; set p := (blockSigmaEquiv blockSize).symm k
    have hp : blockSigmaEquiv blockSize p = k := (blockSigmaEquiv blockSize).apply_symm_apply k
    have hk : k.val = blockOffset blockSize p.1 + p.2.val := by
      rw [← hp, val_blockSigmaEquiv_apply]
    have hp1 : p.1 = i := hi; subst hp1; have := p.2.isLt; omega
  · rintro ⟨hle, hlt⟩
    let r : Fin (blockSize i) := ⟨k.val - blockOffset blockSize i, by omega⟩
    have hk : blockSigmaEquiv blockSize ⟨i, r⟩ = k := Fin.ext (by simp [r, Nat.add_sub_of_le hle])
    rw [← hk, communityOf_blockSigmaEquiv]
/-- Species with index `k < n₁` belong to the first community `0` in the two-block model. -/
theorem communityOf_twoBlockSizes_of_lt {n₁ n₂ : ℕ}
    {k : Fin (totalSpecies (twoBlockSizes n₁ n₂))} (hk : k.val < n₁) :
    communityOf (twoBlockSizes n₁ n₂) k = 0 := by rw [communityOf_eq_iff]; simp [hk]
/-- Species with index `n₁ ≤ k` belong to the second community `1` in the two-block model. -/
theorem communityOf_twoBlockSizes_of_le {n₁ n₂ : ℕ}
    {k : Fin (totalSpecies (twoBlockSizes n₁ n₂))} (hk : n₁ ≤ k.val) :
    communityOf (twoBlockSizes n₁ n₂) k = 1 := by
  rw [communityOf_eq_iff]; simp [hk, show k.val < n₁ + n₂ by simpa using k.isLt]

/-- Finite set of global species indices belonging to community `i`. -/
def communityFinset {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) :
    Finset (Fin (totalSpecies blockSize)) :=
  Finset.univ.filter (fun k ↦ communityOf blockSize k = i)
theorem communityFinset_def {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) :
    communityFinset blockSize i = Finset.univ.filter (fun k ↦ communityOf blockSize k = i) := by rfl
@[simp] theorem mem_communityFinset_iff {b : ℕ} {blockSize : Fin b → ℕ} {i : Fin b}
    {k : Fin (totalSpecies blockSize)} :
    k ∈ communityFinset blockSize i ↔ communityOf blockSize k = i := by simp [communityFinset]
/-- The cardinality of `communityFinset blockSize i` equals `blockSize i`. -/
@[simp] theorem card_communityFinset {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) :
    (communityFinset blockSize i).card = blockSize i := by
  rw [← Fintype.card_fin (blockSize i), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun (r : Fin (blockSize i)) _ ↦ blockSigmaEquiv blockSize ⟨i, r⟩)
    (fun r _ ↦ by simp) (fun r₁ _ r₂ _ h ↦ ?_) (fun k hk ↦ ?_)
  · exact eq_of_heq (Sigma.ext_iff.mp ((blockSigmaEquiv blockSize).injective h)).2
  · rw [mem_communityFinset_iff] at hk
    obtain ⟨⟨j, r⟩, rfl⟩ := (blockSigmaEquiv blockSize).surjective k
    simp only [communityOf_blockSigmaEquiv] at hk; subst hk; exact ⟨r, Finset.mem_univ r, rfl⟩
/-- Distinct communities form pairwise disjoint subsets of the global species index set. -/
theorem pairwiseDisjoint_communityFinset {b : ℕ} (blockSize : Fin b → ℕ) :
    (Set.univ : Set (Fin b)).PairwiseDisjoint (communityFinset blockSize) := by
  intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left, mem_communityFinset_iff]
  exact fun _ hki hkj ↦ hij (hki.symm.trans hkj)
/-- The disjoint union of all community index sets covers the global species index set. -/
theorem biUnion_communityFinset_eq_univ {b : ℕ} (blockSize : Fin b → ℕ) :
    Finset.univ.biUnion (communityFinset blockSize) = Finset.univ := by ext k; simp
/-- Decomposition of a global species sum into sums over the `b` communities. -/
theorem sum_univ_eq_sum_communityFinset {b : ℕ} {M : Type*} [AddCommMonoid M]
    (blockSize : Fin b → ℕ) (f : Fin (totalSpecies blockSize) → M) :
    (∑ k : Fin (totalSpecies blockSize), f k) =
      ∑ i : Fin b, ∑ k ∈ communityFinset blockSize i, f k := by
  rw [← biUnion_communityFinset_eq_univ blockSize, Finset.sum_biUnion]
  simpa using pairwiseDisjoint_communityFinset blockSize

/-- Relative size `β_i = n_i / n` of each community `i`. -/
def communityProportions {b : ℕ} (blockSize : Fin b → ℕ) : Fin b → ℝ :=
  fun i ↦ (blockSize i : ℝ) / (totalSpecies blockSize : ℝ)
theorem communityProportions_def {b : ℕ} (blockSize : Fin b → ℕ) :
    communityProportions blockSize =
      fun i ↦ (blockSize i : ℝ) / (totalSpecies blockSize : ℝ) := by rfl
@[simp] theorem communityProportions_apply {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) :
    communityProportions blockSize i = (blockSize i : ℝ) / (totalSpecies blockSize : ℝ) := by rfl
/-- Community proportions `β_i = n_i / n` are nonnegative. -/
theorem communityProportions_nonneg {b : ℕ} (blockSize : Fin b → ℕ) (i : Fin b) :
    0 ≤ communityProportions blockSize i := by rw [communityProportions_apply]; positivity
/-- When the ecosystem has at least one species, community proportions sum to `1`. -/
theorem sum_communityProportions_eq_one {b : ℕ} {blockSize : Fin b → ℕ}
    (hpos : 0 < totalSpecies blockSize) :
    ∑ i : Fin b, communityProportions blockSize i = 1 := by
  simp only [communityProportions_apply, ← Finset.sum_div]
  have hcast : (∑ i : Fin b, (blockSize i : ℝ)) = (totalSpecies blockSize : ℝ) := by
    simp [totalSpecies_def]
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Species-to-community indicator matrix `V ∈ ℝ^{n × b}` with `V_{k i} = 1` iff `k ∈ I_i`. -/
def membershipMatrix {b : ℕ} (blockSize : Fin b → ℕ) :
    Matrix (Fin (totalSpecies blockSize)) (Fin b) ℝ :=
  Matrix.of fun k i ↦ if communityOf blockSize k = i then 1 else 0
theorem membershipMatrix_def {b : ℕ} (blockSize : Fin b → ℕ) :
    membershipMatrix blockSize =
      Matrix.of fun k i ↦ if communityOf blockSize k = i then 1 else 0 := by rfl
@[simp] theorem membershipMatrix_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (k : Fin (totalSpecies blockSize)) (i : Fin b) :
    membershipMatrix blockSize k i = if communityOf blockSize k = i then 1 else 0 := by rfl
@[simp] theorem membershipMatrix_mul_mul_transpose_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ) (k ℓ : Fin (totalSpecies blockSize)) :
    (membershipMatrix blockSize * s * (membershipMatrix blockSize)ᵀ) k ℓ =
      s (communityOf blockSize k) (communityOf blockSize ℓ) := by simp [Matrix.mul_apply]

/-- Scaled block-structured interaction matrix `B = n^{-1/2} • ((V * s * Vᵀ) ⊙ A)`. -/
def blockInteractionMatrix {b : ℕ} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    (A : Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ) :
    Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ :=
  (Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ •
    ((membershipMatrix blockSize * s * (membershipMatrix blockSize)ᵀ) ⊙ A)
theorem blockInteractionMatrix_def {b : ℕ} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    (A : Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ) :
    blockInteractionMatrix blockSize s A = (Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ •
      ((membershipMatrix blockSize * s * (membershipMatrix blockSize)ᵀ) ⊙ A) := by rfl
@[simp] theorem blockInteractionMatrix_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ)
    (A : Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ)
    (k ℓ : Fin (totalSpecies blockSize)) :
    blockInteractionMatrix blockSize s A k ℓ = (Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ *
      s (communityOf blockSize k) (communityOf blockSize ℓ) * A k ℓ := by
  simp [blockInteractionMatrix, mul_assoc]

private def twoBlockSumToFin (n₁ n₂ : ℕ) :
    Fin n₁ ⊕ Fin n₂ → Fin (totalSpecies (twoBlockSizes n₁ n₂))
  | Sum.inl r => blockSigmaEquiv (twoBlockSizes n₁ n₂) ⟨0, r⟩
  | Sum.inr r => blockSigmaEquiv (twoBlockSizes n₁ n₂) ⟨1, r⟩
private lemma bijective_twoBlockSumToFin (n₁ n₂ : ℕ) :
    Function.Bijective (twoBlockSumToFin n₁ n₂) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  rintro (r₁ | r₁) (r₂ | r₂) h <;>
    have h' := (blockSigmaEquiv (twoBlockSizes n₁ n₂)).injective h
  · congr; exact eq_of_heq (Sigma.ext_iff.mp h').2
  · cases (Sigma.ext_iff.mp h').1
  · cases (Sigma.ext_iff.mp h').1
  · congr; exact eq_of_heq (Sigma.ext_iff.mp h').2

/-- Canonical equivalence between `Fin n₁ ⊕ Fin n₂` and the two-block species index set. -/
def twoBlockSumEquiv (n₁ n₂ : ℕ) : Fin n₁ ⊕ Fin n₂ ≃ Fin (totalSpecies (twoBlockSizes n₁ n₂)) :=
  Equiv.ofBijective (twoBlockSumToFin n₁ n₂) (bijective_twoBlockSumToFin n₁ n₂)
@[simp] theorem communityOf_twoBlockSumEquiv_inl (n₁ n₂ : ℕ) (r : Fin n₁) :
    communityOf (twoBlockSizes n₁ n₂) (twoBlockSumEquiv n₁ n₂ (Sum.inl r)) = 0 := by
  simp [twoBlockSumEquiv, twoBlockSumToFin]
@[simp] theorem communityOf_twoBlockSumEquiv_inr (n₁ n₂ : ℕ) (r : Fin n₂) :
    communityOf (twoBlockSizes n₁ n₂) (twoBlockSumEquiv n₁ n₂ (Sum.inr r)) = 1 := by
  simp [twoBlockSumEquiv, twoBlockSumToFin]
/-- Block decomposition of `blockInteractionMatrix` for two communities via `Matrix.fromBlocks`. -/
theorem twoBlockInteractionMatrix_fromBlocks (n₁ n₂ : ℕ) (s : Matrix (Fin 2) (Fin 2) ℝ)
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    blockInteractionMatrix (twoBlockSizes n₁ n₂) s
      (Matrix.reindex (twoBlockSumEquiv n₁ n₂) (twoBlockSumEquiv n₁ n₂)
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)) =
      Matrix.reindex (twoBlockSumEquiv n₁ n₂) (twoBlockSumEquiv n₁ n₂)
        ((Real.sqrt ((n₁ + n₂ : ℕ) : ℝ))⁻¹ •
          Matrix.fromBlocks (s 0 0 • A₁₁) (s 0 1 • A₁₂) (s 1 0 • A₂₁) (s 1 1 • A₂₂)) := by
  ext k ℓ; obtain ⟨k, rfl⟩ := (twoBlockSumEquiv n₁ n₂).surjective k
  obtain ⟨ℓ, rfl⟩ := (twoBlockSumEquiv n₁ n₂).surjective ℓ
  cases k <;> cases ℓ <;> simp [mul_assoc]

/-! ### 2. Symmetric Part, QVE Profile Matrix, and L∞ Operator Norm Identities -/

/-- Supremum norm `‖x‖_∞ = max_k |x_k|` on finite-dimensional real vectors `ι → ℝ`. -/
def linftyVecNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ‖x‖
theorem linftyVecNorm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) : linftyVecNorm x = ‖x‖ := by rfl
/-- The `L^∞` vector norm is nonnegative. -/
theorem linftyVecNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ linftyVecNorm x :=
  norm_nonneg x
/-- Entrywise bound characterization of `linftyVecNorm x ≤ r` for `r ≥ 0`. -/
theorem linftyVecNorm_le_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    linftyVecNorm x ≤ r ↔ ∀ k : ι, |x k| ≤ r := by
  rw [linftyVecNorm_def, pi_norm_le_iff_of_nonneg hr]; simp_rw [Real.norm_eq_abs]
/-- On a nonempty finite index set, `linftyVecNorm x` equals `max_k |x_k|`. -/
theorem linftyVecNorm_eq_sup {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    linftyVecNorm x = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |x k|) := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |x k|) :=
    (abs_nonneg (x k₀)).trans (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ k₀))
  exact le_antisymm ((linftyVecNorm_le_iff hsup).mpr fun k ↦
      Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ k))
    (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
      (linftyVecNorm_le_iff (linftyVecNorm_nonneg x)).mp le_rfl k)

section LinftyMatNorm
open scoped Matrix.Norms.Operator
/-- Induced `L^∞` matrix operator norm `‖X‖_∞ = max_k ∑_ℓ |X_{k ℓ}|`. -/
def linftyMatNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ := ‖X‖
theorem linftyMatNorm_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    linftyMatNorm X = ((Finset.univ : Finset m).sup fun k : m ↦ ∑ ℓ : n, ‖X k ℓ‖₊ : ℝ≥0) :=
  Matrix.linfty_opNorm_def X
/-- The induced `L^∞` matrix operator norm is nonnegative. -/
theorem linftyMatNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ linftyMatNorm X := norm_nonneg X
/-- Submultiplicativity of `linftyMatNorm` on matrix-vector products `X *ᵥ v`. -/
theorem linftyMatNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (v : n → ℝ) :
    linftyVecNorm (X *ᵥ v) ≤ linftyMatNorm X * linftyVecNorm v := Matrix.linfty_opNorm_mulVec X v
/-- Submultiplicativity of `linftyMatNorm` on matrix products `X * Y`. -/
theorem linftyMatNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) :
    linftyMatNorm (X * Y) ≤ linftyMatNorm X * linftyMatNorm Y := Matrix.linfty_opNorm_mul X Y
end LinftyMatNorm

/-- Row-sum characterization of `linftyMatNorm X ≤ r` for `r ≥ 0`. -/
theorem linftyMatNorm_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} {r : ℝ} (hr : 0 ≤ r) :
    linftyMatNorm X ≤ r ↔ ∀ k : m, ∑ ℓ : n, |X k ℓ| ≤ r := by
  rw [linftyMatNorm_def]; nth_rw 1 [← NNReal.coe_mk r hr]; rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · simpa [NNReal.coe_sum, Real.norm_eq_abs] using (NNReal.coe_le_coe).mpr (h k (Finset.mem_univ k))
  · rw [← NNReal.coe_le_coe]; simpa [NNReal.coe_sum, Real.norm_eq_abs] using h k
/-- On a nonempty row index set, `linftyMatNorm X` equals `max_k ∑_ℓ |X_{k ℓ}|`. -/
theorem linftyMatNorm_fin_eq_sup_sum_abs {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (X : Matrix m n ℝ) :
    linftyMatNorm X = Finset.univ.sup' Finset.univ_nonempty (fun k : m ↦ ∑ ℓ : n, |X k ℓ|) := by
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : m ↦ ∑ ℓ : n, |X k ℓ|) :=
    (Finset.sum_nonneg fun ℓ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun k : m ↦ ∑ ℓ : n, |X k ℓ|) (Finset.mem_univ k₀))
  exact le_antisymm ((linftyMatNorm_le_iff hsup).mpr fun k ↦
      Finset.le_sup' (fun i : m ↦ ∑ ℓ : n, |X i ℓ|) (Finset.mem_univ k))
    (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
      (linftyMatNorm_le_iff (linftyMatNorm_nonneg X)).mp le_rfl k)
/-- Indexed supremum formula `linftyMatNorm X = ⨆ k, ∑ ℓ, |X_{k ℓ}|` on a nonempty row type. -/
theorem linftyMatNorm_eq_ciSup_sum_abs {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (X : Matrix m n ℝ) : linftyMatNorm X = ⨆ k : m, ∑ ℓ : n, |X k ℓ| := by
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hbdd : BddAbove (Set.range fun k : m ↦ ∑ ℓ : n, |X k ℓ|) := (Set.finite_range _).bddAbove
  have hsup : 0 ≤ ⨆ k : m, ∑ ℓ : n, |X k ℓ| :=
    (Finset.sum_nonneg fun ℓ _ ↦ abs_nonneg _).trans (le_ciSup hbdd k₀)
  exact le_antisymm ((linftyMatNorm_le_iff hsup).mpr fun k ↦ le_ciSup hbdd k)
    (ciSup_le fun k ↦ (linftyMatNorm_le_iff (linftyMatNorm_nonneg X)).mp le_rfl k)
/-- Strict row-sum bound characterization of `linftyMatNorm X < r` for `r > 0`. -/
theorem linftyMatNorm_lt_iff {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} {r : ℝ} (hr : 0 < r) :
    linftyMatNorm X < r ↔ ∀ k : m, ∑ ℓ : n, |X k ℓ| < r := by
  cases isEmpty_or_nonempty m with
  | inl _ => simp [show linftyMatNorm X = 0 by rw [linftyMatNorm_def]; simp, hr]
  | inr _ => rw [linftyMatNorm_fin_eq_sup_sum_abs, Finset.sup'_lt_iff]; simp

/-- Symmetric interaction matrix `H = B + Bᵀ`. -/
def symmInteractionMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B + Bᵀ
theorem symmInteractionMatrix_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    symmInteractionMatrix B = B + Bᵀ := by rfl
theorem symmInteractionMatrix_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k ℓ : Fin n) :
    symmInteractionMatrix B k ℓ = B k ℓ + B ℓ k := by rfl
/-- The symmetrized interaction matrix `B + Bᵀ` is symmetric. -/
theorem isSymm_symmInteractionMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (symmInteractionMatrix B).IsSymm := by ext k ℓ; simp [symmInteractionMatrix, add_comm]
@[simp] theorem symmInteractionMatrix_blockInteractionMatrix_apply {b : ℕ}
    (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    (A : Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ)
    (k ℓ : Fin (totalSpecies blockSize)) :
    symmInteractionMatrix (blockInteractionMatrix blockSize s A) k ℓ =
      (Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ *
        (s (communityOf blockSize k) (communityOf blockSize ℓ) * A k ℓ +
          s (communityOf blockSize ℓ) (communityOf blockSize k) * A ℓ k) := by
  simp [symmInteractionMatrix]; ring

/-- Symmetrized entrywise-squared interaction strength matrix `(s ⊙ s) + (s ⊙ s)ᵀ`. -/
def symmStrengthSq {b : ℕ} (s : Matrix (Fin b) (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  (s ⊙ s) + (s ⊙ s)ᵀ
theorem symmStrengthSq_def {b : ℕ} (s : Matrix (Fin b) (Fin b) ℝ) :
    symmStrengthSq s = (s ⊙ s) + (s ⊙ s)ᵀ := by rfl
@[simp] theorem symmStrengthSq_apply {b : ℕ} (s : Matrix (Fin b) (Fin b) ℝ) (i j : Fin b) :
    symmStrengthSq s i j = s i j ^ 2 + s j i ^ 2 := by simp [symmStrengthSq, sq]
/-- Diagonal entries of `symmStrengthSq s` equal `2 * s_{i i}^2`. -/
theorem symmStrengthSq_diag {b : ℕ} (s : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) :
    symmStrengthSq s i i = 2 * s i i ^ 2 := by rw [symmStrengthSq_apply, two_mul]

/-- Variance-profile matrix `S = n⁻¹ • (V * ((s ⊙ s) + (s ⊙ s)ᵀ) * Vᵀ)`. -/
def qveProfileMatrix {b : ℕ} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ :=
  ((totalSpecies blockSize : ℝ))⁻¹ •
    (membershipMatrix blockSize * symmStrengthSq s * (membershipMatrix blockSize)ᵀ)
theorem qveProfileMatrix_def {b : ℕ} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ) :
    qveProfileMatrix blockSize s = ((totalSpecies blockSize : ℝ))⁻¹ •
      (membershipMatrix blockSize * symmStrengthSq s * (membershipMatrix blockSize)ᵀ) := by rfl
@[simp] theorem qveProfileMatrix_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ) (k ℓ : Fin (totalSpecies blockSize)) :
    qveProfileMatrix blockSize s k ℓ =
      (s (communityOf blockSize k) (communityOf blockSize ℓ) ^ 2 +
        s (communityOf blockSize ℓ) (communityOf blockSize k) ^ 2) /
        (totalSpecies blockSize : ℝ) := by simp [qveProfileMatrix, div_eq_inv_mul]

/-- Left-scaled `b × b` community matrix `diag(β) * ((s ⊙ s) + (s ⊙ s)ᵀ)`. -/
def paperDiagBetaSymmSq {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b) (Fin b) ℝ := Matrix.diagonal β * symmStrengthSq s
theorem paperDiagBetaSymmSq_def {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) :
    paperDiagBetaSymmSq β s = Matrix.diagonal β * symmStrengthSq s := by rfl
@[simp] theorem paperDiagBetaSymmSq_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) : paperDiagBetaSymmSq β s i j = β i * (s i j ^ 2 + s j i ^ 2) := by
  simp [paperDiagBetaSymmSq]

/-- Right-scaled `b × b` community matrix `((s ⊙ s) + (s ⊙ s)ᵀ) * diag(β)` giving the exact
row-sum reduction of the variance-profile matrix `S`. -/
def rightDiagBetaSymmSq {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b) (Fin b) ℝ := symmStrengthSq s * Matrix.diagonal β
theorem rightDiagBetaSymmSq_def {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) :
    rightDiagBetaSymmSq β s = symmStrengthSq s * Matrix.diagonal β := by rfl
@[simp] theorem rightDiagBetaSymmSq_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) : rightDiagBetaSymmSq β s i j = (s i j ^ 2 + s j i ^ 2) * β j := by
  simp [rightDiagBetaSymmSq]

/-- Absolute row sum of `qveProfileMatrix` for any species `k` belonging to community `i`. -/
theorem rowSum_qveProfileMatrix {b : ℕ} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    {i : Fin b} {k : Fin (totalSpecies blockSize)} (hk : k ∈ communityFinset blockSize i) :
    ∑ ℓ : Fin (totalSpecies blockSize), |qveProfileMatrix blockSize s k ℓ| =
      ∑ j : Fin b, (s i j ^ 2 + s j i ^ 2) * communityProportions blockSize j := by
  rw [mem_communityFinset_iff] at hk; rw [sum_univ_eq_sum_communityFinset blockSize]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ ℓ ∈ communityFinset blockSize j, |qveProfileMatrix blockSize s k ℓ| =
      (s i j ^ 2 + s j i ^ 2) / (totalSpecies blockSize : ℝ) := fun ℓ hℓ ↦ by
    rw [mem_communityFinset_iff] at hℓ
    rw [qveProfileMatrix_apply, hk, hℓ, abs_of_nonneg (by positivity)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_communityFinset, nsmul_eq_mul,
    communityProportions_apply]; ring
/-- For nonempty communities, `‖S‖_∞` equals the `b × b` norm of `rightDiagBetaSymmSq`. -/
theorem linftyMatNorm_qveProfileMatrix_eq_rightDiagBetaSymmSq {b : ℕ} {blockSize : Fin b → ℕ}
    (hpos : ∀ i, 0 < blockSize i) (s : Matrix (Fin b) (Fin b) ℝ) :
    linftyMatNorm (qveProfileMatrix blockSize s) =
      linftyMatNorm (rightDiagBetaSymmSq (communityProportions blockSize) s) := by
  have hright_abs : ∀ i j : Fin b,
      |rightDiagBetaSymmSq (communityProportions blockSize) s i j| =
        (s i j ^ 2 + s j i ^ 2) * communityProportions blockSize j := fun i j ↦ by
    rw [rightDiagBetaSymmSq_apply, abs_of_nonneg]
    exact mul_nonneg (by positivity) (communityProportions_nonneg blockSize j)
  refine le_antisymm ?_ ?_
  · rw [linftyMatNorm_le_iff (linftyMatNorm_nonneg _)]; intro k
    have hk : k ∈ communityFinset blockSize (communityOf blockSize k) := by simp
    rw [rowSum_qveProfileMatrix blockSize s hk]
    have hle := (linftyMatNorm_le_iff
      (linftyMatNorm_nonneg (rightDiagBetaSymmSq (communityProportions blockSize) s))).mp
      le_rfl (communityOf blockSize k)
    simp_rw [hright_abs] at hle; exact hle
  · rw [linftyMatNorm_le_iff (linftyMatNorm_nonneg _)]; intro i
    let k : Fin (totalSpecies blockSize) := blockSigmaEquiv blockSize ⟨i, ⟨0, hpos i⟩⟩
    have hle := (linftyMatNorm_le_iff
      (linftyMatNorm_nonneg (qveProfileMatrix blockSize s))).mp le_rfl k
    rw [rowSum_qveProfileMatrix blockSize s (by simp [k] : k ∈ communityFinset blockSize i)] at hle
    simp_rw [hright_abs]; exact hle
/-- Left and right diagonal scalings by `β` coincide when `β` is constant across communities. -/
theorem paperDiagBetaSymmSq_eq_right_of_const_beta {b : ℕ} {β : Fin b → ℝ}
    (hβ : ∀ i j, β i = β j) (s : Matrix (Fin b) (Fin b) ℝ) :
    paperDiagBetaSymmSq β s = rightDiagBetaSymmSq β s := by ext i j; simp [hβ i j, mul_comm]
/-- Equal `L^∞` norms of left- and right-scaled strength matrices for equal community sizes. -/
theorem linftyMatNorm_paperDiagBetaSymmSq_eq_right_of_const_beta {b : ℕ} {β : Fin b → ℝ}
    (hβ : ∀ i j, β i = β j) (s : Matrix (Fin b) (Fin b) ℝ) :
    linftyMatNorm (paperDiagBetaSymmSq β s) = linftyMatNorm (rightDiagBetaSymmSq β s) := by
  rw [paperDiagBetaSymmSq_eq_right_of_const_beta hβ]

/-! ### 3. Lotka-Volterra Dynamics, LCP Equilibria, and Feasibility -/

/-- Generic Lotka-Volterra vector field `y_k (r_k - y_k + (B y)_k)` with growth rates `r`. -/
def genericLVField {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ := fun k ↦ y k * (r k - y k + (B *ᵥ y) k)
theorem genericLVField_def {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    genericLVField r B y = fun k ↦ y k * (r k - y k + (B *ᵥ y) k) := by rfl
@[simp] theorem genericLVField_apply {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) (k : Fin n) :
    genericLVField r B y k = y k * (r k - y k + (B *ᵥ y) k) := by rfl
/-- Dimensionless Lotka-Volterra vector field `x_k (1 - x_k + (B x)_k)` with unit growth rates. -/
def unitGrowthLVField {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  genericLVField 1 B x
theorem unitGrowthLVField_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    unitGrowthLVField B x = genericLVField 1 B x := by rfl
@[simp] theorem unitGrowthLVField_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (k : Fin n) : unitGrowthLVField B x k = x k * (1 - x k + (B *ᵥ x) k) := by rfl

/-- Nonnegative equilibrium `y ≥ 0` of the Lotka-Volterra system `y_k (r_k - y_k + (B y)_k) = 0`. -/
def IsLVEquilibrium {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ k, 0 ≤ y k) ∧ ∀ k, y k * (r k - y k + (B *ᵥ y) k) = 0
theorem isLVEquilibrium_def {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    IsLVEquilibrium r B y ↔ (∀ k, 0 ≤ y k) ∧ ∀ k, y k * (r k - y k + (B *ᵥ y) k) = 0 := by rfl
@[simp] theorem isLVEquilibrium_iff {n : ℕ} {r : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} :
    IsLVEquilibrium r B y ↔ (∀ k, 0 ≤ y k) ∧ ∀ k, y k * (r k - y k + (B *ᵥ y) k) = 0 := by rfl
/-- Strictly positive (feasible) Lotka-Volterra equilibrium where all species survive. -/
def IsFeasibleLVEquilibrium {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Prop := (∀ k, 0 < y k) ∧ IsLVEquilibrium r B y
theorem isFeasibleLVEquilibrium_def {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    IsFeasibleLVEquilibrium r B y ↔ (∀ k, 0 < y k) ∧ IsLVEquilibrium r B y := by rfl
@[simp] theorem isFeasibleLVEquilibrium_iff {n : ℕ} {r : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    IsFeasibleLVEquilibrium r B y ↔ (∀ k, 0 < y k) ∧ IsLVEquilibrium r B y := by rfl
/-- A strictly positive vector `y > 0` is a feasible equilibrium iff `y = r + B *ᵥ y`. -/
theorem isFeasibleLVEquilibrium_iff_linear {n : ℕ} {r : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    IsFeasibleLVEquilibrium r B y ↔ (∀ k, 0 < y k) ∧ y = r + B *ᵥ y := by
  constructor
  · rintro ⟨hpos, _, heq⟩; refine ⟨hpos, funext fun k ↦ ?_⟩
    have hzero : r k - y k + (B *ᵥ y) k = 0 := (mul_eq_zero.mp (heq k)).resolve_left (hpos k).ne'
    simp only [Pi.add_apply]; linarith
  · rintro ⟨hpos, hlin⟩; refine ⟨hpos, fun k ↦ (hpos k).le, fun k ↦ ?_⟩
    have hk : y k = r k + (B *ᵥ y) k := congrFun hlin k
    rw [show r k - y k + (B *ᵥ y) k = 0 by linarith, mul_zero]

/-- Non-invadable Lotka-Volterra equilibrium, formulated via `LCP(1 - B, -r)`. -/
def IsNonInvadableEquilibrium {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Prop := Complementarity.IsLCPSolution (1 - B) (-r) y
theorem isNonInvadableEquilibrium_def {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    IsNonInvadableEquilibrium r B y ↔ Complementarity.IsLCPSolution (1 - B) (-r) y := by rfl
@[simp] theorem isNonInvadableEquilibrium_iff {n : ℕ} {r : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    IsNonInvadableEquilibrium r B y ↔ (∀ k, 0 ≤ y k) ∧ (∀ k, r k - y k + (B *ᵥ y) k ≤ 0) ∧
      ∀ k, y k * (r k - y k + (B *ᵥ y) k) = 0 := by
  rw [IsNonInvadableEquilibrium, Complementarity.isLCPSolution_iff]
  have hvec : ∀ k, (((1 - B : Matrix (Fin n) (Fin n) ℝ) *ᵥ y + -r : Fin n → ℝ)) k =
      -(r k - y k + (B *ᵥ y) k) := fun k ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.sub_mulVec, Matrix.one_mulVec]; ring
  simp_rw [hvec, Left.nonneg_neg_iff, mul_neg, neg_eq_zero]
/-- Every non-invadable equilibrium is a nonnegative Lotka-Volterra equilibrium. -/
theorem IsNonInvadableEquilibrium.isLVEquilibrium {n : ℕ} {r : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} (h : IsNonInvadableEquilibrium r B y) :
    IsLVEquilibrium r B y := by rw [isNonInvadableEquilibrium_iff] at h; exact ⟨h.1, h.2.2⟩
/-- Fixed-point reformulation `y_k = max (r_k + (B y)_k) 0` of a non-invadable equilibrium. -/
theorem isNonInvadableEquilibrium_iff_max_general {n : ℕ} {r : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    IsNonInvadableEquilibrium r B y ↔ ∀ k, y k = max (r k + (B *ᵥ y) k) 0 := by
  rw [IsNonInvadableEquilibrium, Complementarity.isLCPSolution_def,
    Complementarity.isNCPSolution_iff_max_smul_eq zero_lt_one]
  refine forall_congr' fun k ↦ ?_
  have hsub : y k - 1 * (((1 - B : Matrix (Fin n) (Fin n) ℝ) *ᵥ y + -r : Fin n → ℝ)) k =
      r k + (B *ᵥ y) k := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.sub_mulVec, Matrix.one_mulVec]; ring
  rw [hsub, eq_comm]
/-- Fixed-point reformulation `x_k = max (1 + (B x)_k) 0` for unit growth rates `r = 1`. -/
theorem isNonInvadableEquilibrium_iff_max {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} :
    IsNonInvadableEquilibrium 1 B x ↔ ∀ k, x k = max (1 + (B *ᵥ x) k) 0 :=
  isNonInvadableEquilibrium_iff_max_general

/-! ### 4. Surviving Species Observables, Gaussian Moments, and Heuristics -/

/-- Set `S_i = {k ∈ I_i | x_k > 0}` of surviving species in community `i`. -/
def survivingFinset {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) (i : Fin b) : Finset (Fin (totalSpecies blockSize)) := by
  classical exact (communityFinset blockSize i).filter (fun k ↦ 0 < x k)
theorem survivingFinset_def {b : ℕ} (blockSize : Fin b → ℕ) (x : Fin (totalSpecies blockSize) → ℝ)
    (i : Fin b) [DecidablePred fun k : Fin (totalSpecies blockSize) ↦ 0 < x k] :
    survivingFinset blockSize x i = (communityFinset blockSize i).filter (fun k ↦ 0 < x k) := by
  rw [survivingFinset]; convert rfl
@[simp] theorem mem_survivingFinset_iff {b : ℕ} {blockSize : Fin b → ℕ}
    {x : Fin (totalSpecies blockSize) → ℝ} {i : Fin b} {k : Fin (totalSpecies blockSize)} :
    k ∈ survivingFinset blockSize x i ↔ communityOf blockSize k = i ∧ 0 < x k := by
  classical simp [survivingFinset]
/-- Empirical proportion `p̂_i = |S_i| / |I_i|` of surviving species in community `i`. -/
def empiricalSurvivingProp {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) (i : Fin b) : ℝ :=
  ((survivingFinset blockSize x i).card : ℝ) / (blockSize i : ℝ)
theorem empiricalSurvivingProp_def {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) : empiricalSurvivingProp blockSize x =
      fun i ↦ ((survivingFinset blockSize x i).card : ℝ) / (blockSize i : ℝ) := by rfl
@[simp] theorem empiricalSurvivingProp_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) (i : Fin b) : empiricalSurvivingProp blockSize x i =
      ((survivingFinset blockSize x i).card : ℝ) / (blockSize i : ℝ) := by rfl
/-- Empirical mean abundance `m̂_i = |S_i|⁻¹ ∑_{k ∈ I_i} x_k` in community `i`. -/
def empiricalSurvivingMean {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) (i : Fin b) : ℝ :=
  ((survivingFinset blockSize x i).card : ℝ)⁻¹ * ∑ k ∈ communityFinset blockSize i, x k
theorem empiricalSurvivingMean_def {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) : empiricalSurvivingMean blockSize x =
      fun i ↦ ((survivingFinset blockSize x i).card : ℝ)⁻¹ *
        ∑ k ∈ communityFinset blockSize i, x k := by rfl
@[simp] theorem empiricalSurvivingMean_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) (i : Fin b) : empiricalSurvivingMean blockSize x i =
      ((survivingFinset blockSize x i).card : ℝ)⁻¹ * ∑ k ∈ communityFinset blockSize i, x k := by
  rfl
/-- For `x ≥ 0`, summing abundances over `I_i` equals summing over surviving species `S_i`. -/
theorem sum_communityFinset_eq_sum_survivingFinset {b : ℕ} (blockSize : Fin b → ℕ)
    {x : Fin (totalSpecies blockSize) → ℝ} (hx : ∀ k, 0 ≤ x k) (i : Fin b) :
    ∑ k ∈ communityFinset blockSize i, x k = ∑ k ∈ survivingFinset blockSize x i, x k := by
  classical
  symm; refine Finset.sum_subset (by rw [survivingFinset_def]; exact Finset.filter_subset _ _) ?_
  intro k hk hnot; rw [mem_survivingFinset_iff] at hnot; rw [mem_communityFinset_iff] at hk
  exact le_antisymm (not_lt.mp fun hpos ↦ hnot ⟨hk, hpos⟩) (hx k)
/-- For `x ≥ 0`, `empiricalSurvivingMean` averages `x_k` over `survivingFinset`. -/
theorem empiricalSurvivingMean_eq_sum_survivingFinset {b : ℕ} (blockSize : Fin b → ℕ)
    {x : Fin (totalSpecies blockSize) → ℝ} (hx : ∀ k, 0 ≤ x k) (i : Fin b) :
    empiricalSurvivingMean blockSize x i =
      ((survivingFinset blockSize x i).card : ℝ)⁻¹ * ∑ k ∈ survivingFinset blockSize x i, x k := by
  rw [empiricalSurvivingMean_apply, sum_communityFinset_eq_sum_survivingFinset blockSize hx]
/-- Empirical mean square abundance `σ̂_i^2 = |S_i|⁻¹ ∑_{k ∈ I_i} x_k^2` in community `i`. -/
def empiricalSurvivingSqMean {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) (i : Fin b) : ℝ :=
  ((survivingFinset blockSize x i).card : ℝ)⁻¹ * ∑ k ∈ communityFinset blockSize i, (x k) ^ 2
theorem empiricalSurvivingSqMean_def {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) : empiricalSurvivingSqMean blockSize x =
      fun i ↦ ((survivingFinset blockSize x i).card : ℝ)⁻¹ *
        ∑ k ∈ communityFinset blockSize i, (x k) ^ 2 := by rfl
@[simp] theorem empiricalSurvivingSqMean_apply {b : ℕ} (blockSize : Fin b → ℕ)
    (x : Fin (totalSpecies blockSize) → ℝ) (i : Fin b) :
    empiricalSurvivingSqMean blockSize x i = ((survivingFinset blockSize x i).card : ℝ)⁻¹ *
      ∑ k ∈ communityFinset blockSize i, (x k) ^ 2 := by rfl
/-- For `x ≥ 0`, summing squared abundances over `I_i` equals summing over `S_i`. -/
theorem sum_sq_communityFinset_eq_sum_survivingFinset {b : ℕ} (blockSize : Fin b → ℕ)
    {x : Fin (totalSpecies blockSize) → ℝ} (hx : ∀ k, 0 ≤ x k) (i : Fin b) :
    ∑ k ∈ communityFinset blockSize i, (x k) ^ 2 =
      ∑ k ∈ survivingFinset blockSize x i, (x k) ^ 2 := by
  classical
  symm; refine Finset.sum_subset (by rw [survivingFinset_def]; exact Finset.filter_subset _ _) ?_
  intro k hk hnot; rw [mem_survivingFinset_iff] at hnot; rw [mem_communityFinset_iff] at hk
  simp [le_antisymm (not_lt.mp fun hpos ↦ hnot ⟨hk, hpos⟩) (hx k)]
/-- For `x ≥ 0`, `empiricalSurvivingSqMean` averages `x_k^2` over `survivingFinset`. -/
theorem empiricalSurvivingSqMean_eq_sum_survivingFinset {b : ℕ} (blockSize : Fin b → ℕ)
    {x : Fin (totalSpecies blockSize) → ℝ} (hx : ∀ k, 0 ≤ x k) (i : Fin b) :
    empiricalSurvivingSqMean blockSize x i = ((survivingFinset blockSize x i).card : ℝ)⁻¹ *
      ∑ k ∈ survivingFinset blockSize x i, (x k) ^ 2 := by
  rw [empiricalSurvivingSqMean_apply, sum_sq_communityFinset_eq_sum_survivingFinset blockSize hx]

/-- Standard Gaussian cumulative distribution function `Φ(x)`. -/
def stdNormalCDF (x : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x
theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl
/-- Upper tail identity `1 - Φ(x) = Q(x)` for the standard Gaussian distribution. -/
theorem one_sub_stdNormalCDF_eq_gaussianQ (x : ℝ) :
    1 - stdNormalCDF x = ProbabilityTheory.gaussianQ x :=
  (ProbabilityTheory.gaussianQ_eq_one_sub_cdf x).symm
/-- Symmetry identity `Φ(-x) = Q(x)` for the standard Gaussian distribution. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = ProbabilityTheory.gaussianQ x :=
  (ProbabilityTheory.gaussianQ_eq_cdf_neg x).symm
/-- Conditional first moment `E[Z | Z > δ]` of a standard Gaussian random variable above `δ`. -/
def condStdNormalMean (δ : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianQ δ)⁻¹ * ∫ u in Set.Ioi δ, u * ProbabilityTheory.gaussianPDFReal 0 1 u
theorem condStdNormalMean_def (δ : ℝ) : condStdNormalMean δ = (ProbabilityTheory.gaussianQ δ)⁻¹ *
    ∫ u in Set.Ioi δ, u * ProbabilityTheory.gaussianPDFReal 0 1 u := by rfl
/-- Conditional second moment `E[Z^2 | Z > δ]` of a standard Gaussian random variable above `δ`. -/
def condStdNormalSqMean (δ : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianQ δ)⁻¹ *
    ∫ u in Set.Ioi δ, u ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 u
theorem condStdNormalSqMean_def (δ : ℝ) :
    condStdNormalSqMean δ = (ProbabilityTheory.gaussianQ δ)⁻¹ *
      ∫ u in Set.Ioi δ, u ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 u := by rfl

/-- Effective interaction standard deviation `Δ_i = √(∑_j p_j σ_j^2 β_j s_{i j}^2)`. -/
def heurDelta {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) (i : Fin b) : ℝ :=
  Real.sqrt (∑ j : Fin b, p j * (σ j) ^ 2 * β j * (s i j) ^ 2)
theorem heurDelta_def {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (p σ : Fin b → ℝ) :
    heurDelta β s p σ =
      fun i ↦ Real.sqrt (∑ j : Fin b, p j * (σ j) ^ 2 * β j * (s i j) ^ 2) := by rfl
theorem heurDelta_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) (i : Fin b) :
    heurDelta β s p σ i = Real.sqrt (∑ j : Fin b, p j * (σ j) ^ 2 * β j * (s i j) ^ 2) := by rfl
/-- Normalized survival threshold `δ_i = -1 / Δ_i` on community `i`. -/
def heurThreshold {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) (i : Fin b) : ℝ := -(heurDelta β s p σ i)⁻¹
theorem heurThreshold_def {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) : heurThreshold β s p σ = fun i ↦ -(heurDelta β s p σ i)⁻¹ := by rfl
theorem heurThreshold_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) (i : Fin b) : heurThreshold β s p σ i = -(heurDelta β s p σ i)⁻¹ := by rfl
/-- Self-consistent fixed-point system characterizing the asymptotic surviving proportions `p` and
root-mean-square abundances `σ` across `b` communities. -/
def IsSurvivingHeuristicsSolution {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) : Prop :=
  (∀ i, 0 < p i ∧ 0 < σ i) ∧ (∀ i, p i = 1 - stdNormalCDF (heurThreshold β s p σ i)) ∧
    ∀ i, (σ i) ^ 2 = 1 + 2 * heurDelta β s p σ i * condStdNormalMean (heurThreshold β s p σ i) +
      (heurDelta β s p σ i) ^ 2 * condStdNormalSqMean (heurThreshold β s p σ i)
theorem isSurvivingHeuristicsSolution_def {b : ℕ} (β : Fin b → ℝ)
    (s : Matrix (Fin b) (Fin b) ℝ) (p σ : Fin b → ℝ) :
    IsSurvivingHeuristicsSolution β s p σ ↔ (∀ i, 0 < p i ∧ 0 < σ i) ∧
      (∀ i, p i = 1 - stdNormalCDF (heurThreshold β s p σ i)) ∧
      ∀ i, (σ i) ^ 2 = 1 + 2 * heurDelta β s p σ i * condStdNormalMean (heurThreshold β s p σ i) +
        (heurDelta β s p σ i) ^ 2 * condStdNormalSqMean (heurThreshold β s p σ i) := by rfl
@[simp] theorem isSurvivingHeuristicsSolution_iff {b : ℕ} {β : Fin b → ℝ}
    {s : Matrix (Fin b) (Fin b) ℝ} {p σ : Fin b → ℝ} :
    IsSurvivingHeuristicsSolution β s p σ ↔ (∀ i, 0 < p i ∧ 0 < σ i) ∧
      (∀ i, p i = 1 - stdNormalCDF (heurThreshold β s p σ i)) ∧
      ∀ i, (σ i) ^ 2 = 1 + 2 * heurDelta β s p σ i * condStdNormalMean (heurThreshold β s p σ i) +
        (heurDelta β s p σ i) ^ 2 * condStdNormalSqMean (heurThreshold β s p σ i) := by rfl
/-- Asymptotic mean abundance `m_i^* = 1 + Δ_i E[Z | Z > δ_i]` of surviving species in block `i`. -/
def heurMean {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) (i : Fin b) : ℝ :=
  1 + heurDelta β s p σ i * condStdNormalMean (heurThreshold β s p σ i)
theorem heurMean_def {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (p σ : Fin b → ℝ) :
    heurMean β s p σ =
      fun i ↦ 1 + heurDelta β s p σ i * condStdNormalMean (heurThreshold β s p σ i) := by rfl
@[simp] theorem heurMean_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (p σ : Fin b → ℝ) (i : Fin b) : heurMean β s p σ i =
      1 + heurDelta β s p σ i * condStdNormalMean (heurThreshold β s p σ i) := by rfl

/-- Ecosystem-wide surviving species proportion `p^* = ∑_i p_i β_i`. -/
def ecosystemSurvivingProp {b : ℕ} (β p : Fin b → ℝ) : ℝ := ∑ i, p i * β i
theorem ecosystemSurvivingProp_def {b : ℕ} (β : Fin b → ℝ) :
    ecosystemSurvivingProp β = fun p ↦ ∑ i, p i * β i := by rfl
@[simp] theorem ecosystemSurvivingProp_apply {b : ℕ} (β p : Fin b → ℝ) :
    ecosystemSurvivingProp β p = ∑ i, p i * β i := by rfl
/-- Ecosystem-wide mean square surviving abundance `(σ^*)^2 = ∑_i σ_i^2 β_i`. -/
def ecosystemSurvivingSqMean {b : ℕ} (β σ : Fin b → ℝ) : ℝ := ∑ i, (σ i) ^ 2 * β i
theorem ecosystemSurvivingSqMean_def {b : ℕ} (β : Fin b → ℝ) :
    ecosystemSurvivingSqMean β = fun σ ↦ ∑ i, (σ i) ^ 2 * β i := by rfl
@[simp] theorem ecosystemSurvivingSqMean_apply {b : ℕ} (β σ : Fin b → ℝ) :
    ecosystemSurvivingSqMean β σ = ∑ i, (σ i) ^ 2 * β i := by rfl
/-- Ecosystem-wide mean surviving abundance `m^* = ∑_i m_i β_i`. -/
def ecosystemSurvivingMean {b : ℕ} (β m : Fin b → ℝ) : ℝ := ∑ i, m i * β i
theorem ecosystemSurvivingMean_def {b : ℕ} (β : Fin b → ℝ) :
    ecosystemSurvivingMean β = fun m ↦ ∑ i, m i * β i := by rfl
@[simp] theorem ecosystemSurvivingMean_apply {b : ℕ} (β m : Fin b → ℝ) :
    ecosystemSurvivingMean β m = ∑ i, m i * β i := by rfl
/-- Truncated Gaussian probability density of surviving species abundances supported on `(0, ∞)`. -/
def survivingTruncGaussianDensity (Δ : ℝ) (y : ℝ) : ℝ :=
  if 0 < y then (stdNormalCDF (1 / Δ) * Δ * Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * (y / Δ + (-1 / Δ)) ^ 2) else 0
theorem survivingTruncGaussianDensity_def (Δ : ℝ) : survivingTruncGaussianDensity Δ = fun y ↦
    if 0 < y then (stdNormalCDF (1 / Δ) * Δ * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * (y / Δ + (-1 / Δ)) ^ 2) else 0 := by rfl
@[simp] theorem survivingTruncGaussianDensity_apply (Δ y : ℝ) :
    survivingTruncGaussianDensity Δ y =
      if 0 < y then (stdNormalCDF (1 / Δ) * Δ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (y / Δ + (-1 / Δ)) ^ 2) else 0 := by rfl

/-! ### 5. Feasibility Threshold, Stieltjes Transform, and Quadratic Vector Equations -/

/-- Critical interaction strength threshold `s_n^* = 1 / √(2 log n)` for co-feasibility. -/
def critFeasThreshold (n : ℕ) : ℝ := 1 / Real.sqrt (2 * Real.log (n : ℝ))
theorem critFeasThreshold_def :
    critFeasThreshold = fun n : ℕ ↦ 1 / Real.sqrt (2 * Real.log (n : ℝ)) := by rfl
@[simp] theorem critFeasThreshold_apply (n : ℕ) :
    critFeasThreshold n = 1 / Real.sqrt (2 * Real.log (n : ℝ)) := by rfl
/-- Community-weighted squared interaction strength vector `(s ⊙ s) *ᵥ β`. -/
def strengthSqBetaVec {b : ℕ} (s : Matrix (Fin b) (Fin b) ℝ) (β : Fin b → ℝ) : Fin b → ℝ :=
  (s ⊙ s) *ᵥ β
theorem strengthSqBetaVec_def {b : ℕ} (s : Matrix (Fin b) (Fin b) ℝ) (β : Fin b → ℝ) :
    strengthSqBetaVec s β = (s ⊙ s) *ᵥ β := by rfl
@[simp] theorem strengthSqBetaVec_apply {b : ℕ} (s : Matrix (Fin b) (Fin b) ℝ)
    (β : Fin b → ℝ) (i : Fin b) : strengthSqBetaVec s β i = ∑ j : Fin b, s i j ^ 2 * β j := by
  simp [strengthSqBetaVec, Matrix.mulVec, dotProduct, sq]
/-- The `L^∞` vector norm of `(s ⊙ s) *ᵥ β` equals the `L^∞` matrix norm of its `b × 1` column. -/
theorem linftyVecNorm_strengthSqBetaVec_eq_linftyMatNorm {b : ℕ}
    (s : Matrix (Fin b) (Fin b) ℝ) (β : Fin b → ℝ) :
    linftyVecNorm (strengthSqBetaVec s β) =
      linftyMatNorm (Matrix.of fun i (_ : Fin 1) ↦ ((s ⊙ s) *ᵥ β) i) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [linftyVecNorm_def, linftyMatNorm_def]; simp [Subsingleton.elim (strengthSqBetaVec s β) 0]
  · have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
    rw [linftyVecNorm_eq_sup, linftyMatNorm_fin_eq_sup_sum_abs]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by
      simp [Matrix.mulVec, dotProduct, sq]
/-- For `β ≥ 0` on a nonempty community set, `‖(s ⊙ s) *ᵥ β‖_∞ = max_i ∑_j s_{i j}^2 β_j`. -/
theorem linftyVecNorm_strengthSqBetaVec_eq_sup {b : ℕ} [Nonempty (Fin b)]
    (s : Matrix (Fin b) (Fin b) ℝ) {β : Fin b → ℝ} (hβ : ∀ j, 0 ≤ β j) :
    linftyVecNorm (strengthSqBetaVec s β) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin b ↦ ∑ j : Fin b, s i j ^ 2 * β j) := by
  rw [linftyVecNorm_eq_sup]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [strengthSqBetaVec_apply, abs_of_nonneg]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hβ j)
/-- Critical-regime inverse interaction matrix `κ_{i j} = (√(log n))⁻¹ s_{i j}⁻¹`. -/
def coFeasKappaMatrix {b : ℕ} (n : ℕ) (s : Matrix (Fin b) (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt (Real.log (n : ℝ)))⁻¹ * (s i j)⁻¹
theorem coFeasKappaMatrix_def {b : ℕ} (n : ℕ) (s : Matrix (Fin b) (Fin b) ℝ) :
    coFeasKappaMatrix n s =
      Matrix.of fun i j ↦ (Real.sqrt (Real.log (n : ℝ)))⁻¹ * (s i j)⁻¹ := by rfl
@[simp] theorem coFeasKappaMatrix_apply {b : ℕ} (n : ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) :
    coFeasKappaMatrix n s i j = (Real.sqrt (Real.log (n : ℝ)))⁻¹ * (s i j)⁻¹ := by rfl

/-- Stieltjes transform `g_ν(z) = ∫ (λ - z)⁻¹ dν(λ)` of a real measure `ν`. -/
def stieltjesTransform (ν : MeasureTheory.Measure ℝ) (z : ℂ) : ℂ :=
  MeasureTheory.resolventTransform ν z
theorem stieltjesTransform_def (ν : MeasureTheory.Measure ℝ) :
    stieltjesTransform ν = MeasureTheory.resolventTransform ν := by rfl
theorem stieltjesTransform_apply (ν : MeasureTheory.Measure ℝ) (z : ℂ) :
    stieltjesTransform ν z = MeasureTheory.resolventTransform ν z := by rfl
/-- Integral representation `g_ν(z) = ∫ (λ - z)⁻¹ dν(λ)` of the Stieltjes transform. -/
theorem stieltjesTransform_eq_integral (ν : MeasureTheory.Measure ℝ) (z : ℂ) :
    stieltjesTransform ν z = ∫ lam : ℝ, ((lam : ℂ) - z)⁻¹ ∂ν := by
  rw [stieltjesTransform_apply, MeasureTheory.resolventTransform_apply]
  congr 1 with lam; simp [resolvent, Ring.inverse_eq_inv']
/-- Normalized resolvent trace formula for the Stieltjes transform of a Hermitian matrix. -/
theorem stieltjesTransform_spectralMeasure {n : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) {z : ℂ} (hz : z ∉ spectrum ℂ X) :
    stieltjesTransform (X.spectralMeasure hX : MeasureTheory.Measure ℝ) z =
      (n : ℂ)⁻¹ * (X - z • 1)⁻¹.trace := by
  simpa [stieltjesTransform_apply] using Matrix.resolventTransform_spectralMeasure X hX hz

/-- Solution predicate for the Quadratic Vector Equation `-m_k⁻¹ = z + ∑_ℓ S_{k ℓ} m_ℓ` in `ℂ⁺`. -/
def IsQVESolution {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) (m : Fin n → ℂ) : Prop :=
  (∀ k, 0 < (m k).im) ∧ ∀ k, -(m k)⁻¹ = z + ∑ ℓ : Fin n, (S k ℓ : ℂ) * m ℓ
theorem isQVESolution_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) (m : Fin n → ℂ) :
    IsQVESolution S z m ↔
      (∀ k, 0 < (m k).im) ∧ ∀ k, -(m k)⁻¹ = z + ∑ ℓ : Fin n, (S k ℓ : ℂ) * m ℓ := by rfl
@[simp] theorem isQVESolution_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {z : ℂ} {m : Fin n → ℂ} :
    IsQVESolution S z m ↔
      (∀ k, 0 < (m k).im) ∧ ∀ k, -(m k)⁻¹ = z + ∑ ℓ : Fin n, (S k ℓ : ℂ) * m ℓ := by rfl
/-- Solution predicate for the community-reduced `b`-block Quadratic Vector Equation in `ℂ⁺`. -/
def IsReducedBlockQVESolution {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (z : ℂ) (m : Fin b → ℂ) : Prop :=
  (∀ i, 0 < (m i).im) ∧
    ∀ i, -(m i)⁻¹ = z + ∑ j : Fin b, (((s i j) ^ 2 + (s j i) ^ 2) * β j : ℂ) * m j
theorem isReducedBlockQVESolution_def {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (z : ℂ) (m : Fin b → ℂ) :
    IsReducedBlockQVESolution β s z m ↔ (∀ i, 0 < (m i).im) ∧
      ∀ i, -(m i)⁻¹ = z + ∑ j : Fin b, (((s i j) ^ 2 + (s j i) ^ 2) * β j : ℂ) * m j := by rfl
@[simp] theorem isReducedBlockQVESolution_iff {b : ℕ} {β : Fin b → ℝ}
    {s : Matrix (Fin b) (Fin b) ℝ} {z : ℂ} {m : Fin b → ℂ} :
    IsReducedBlockQVESolution β s z m ↔ (∀ i, 0 < (m i).im) ∧
      ∀ i, -(m i)⁻¹ = z + ∑ j : Fin b, (((s i j) ^ 2 + (s j i) ^ 2) * β j : ℂ) * m j := by rfl

end

end Papers.arxiv_2311_09470

end
