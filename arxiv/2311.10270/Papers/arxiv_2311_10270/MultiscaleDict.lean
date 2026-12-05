module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Saito, Stefan C. Schonsheck, Eugene
   Shvarts, "Multiscale Hodge Scattering Networks for Data Analysis", arXiv:2311.10270 (v6),
   https://arxiv.org/abs/2311.10270, DOI: https://doi.org/10.1016/j.acha.2026.101876. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10270.SimplicialHodge
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Hierarchical Bipartition Trees, Multiscale Dictionaries, and Approximation Power

Formalizes Sections 2.3–2.4 and Appendices A–B (`\label{app:HBT}`, `\label{app:HGLET-GHWT}`)
of Saito, Schonsheck, and Shvarts (`arXiv:2311.10270v6`):
- Hierarchical bipartition trees of finite simplicial complexes / vertex sets (`\label{app:HBT}`),
  properties (i)–(iv), tree distance `d(σ, τ)`, and tree Hölder semi-norm `C_H(f)`.
- Multiscale basis dictionaries (`\kappa`-HGLET and `\kappa`-GHWT), including orthonormal bases
  at every level and scale, shared support structure, scaling/Haar/Walsh constructions, and
  C2F/F2C organizations.
- Theorem 3 (Fast Decay of Dictionary Coefficients as Scale Decreases) for both `\kappa`-HGLET and
  `\kappa`-GHWT coefficients with `l ≥ 1`, and its exponential decay Remark (`main.tex:875-892`).
- Theorem 4 (Approximation Power of Multiscale Bases, Stechkin / nonlinear `m`-term
  approximation inequality in any ONB, via Stechkin's inequality).

## Main declarations

- `Papers.«arxiv-2311.10270».HierarchicalBipartitionTree`: hierarchical bipartition tree satisfying
  conditions (i)–(iv) of Appendix A (`\label{app:HBT}`).
- `Papers.«arxiv-2311.10270».treeDist`, `Papers.«arxiv-2311.10270».treeHolderSeminorm`:
  hierarchical tree metric/distance `d(σ, τ)` and Hölder semi-norm `C_H(f)` (`main.tex:854-856`).
- `Papers.«arxiv-2311.10270».MultiscaleONBDictionary`,
  `Papers.«arxiv-2311.10270».hgletRegionEigenbasis`,
  `Papers.«arxiv-2311.10270».regionScalingVec`, `Papers.«arxiv-2311.10270».regionHaarVec`:
  multiscale dictionaries, spectral `\kappa`-HGLET eigenvector ONBs (constructed via
  `LinearMap.IsSymmetric.eigenvectorBasis`), and bottom-up `\kappa`-GHWT scaling and Haar
  orthonormal vectors.
- `Papers.«arxiv-2311.10270».fast_decay_multiscale_coeff`,
  `Papers.«arxiv-2311.10270».fast_decay_hglet_and_ghwt`: Theorem 3 (`main.tex:866-871`).
- `Papers.«arxiv-2311.10270».bestNonlinearApproxError`,
  `Papers.«arxiv-2311.10270».approximation_power_multiscale_basis`: Theorem 4 (`main.tex:896-904`).

## Source correspondence

- `main.tex`, Appendix A (`\label{app:HBT}`, `L771-L786`):
  `HierarchicalBipartitionTree`, `HierarchicalBipartitionTree.sum_regionCard_eq_card`.
- `main.tex`, Section 2.3–2.4 (`L190-L210`) and Appendix B
  (`\label{app:HGLET-GHWT}`, `L788-L907`): `MultiscaleONBDictionary`, `hgletRegionEigenbasis`,
  `regionScalingVec`, `regionHaarVec`, `treeDist`, `treeHolderSeminorm`,
  `fast_decay_multiscale_coeff`, `fast_decay_hglet_and_ghwt`,
  `approximation_power_multiscale_basis`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

universe u

namespace Papers.arxiv_2311_10270

/-! ### 1. Hierarchical Bipartition Trees (Appendix A, `\label{app:HBT}`) -/

section HierarchicalBipartition

/-- A hierarchical bipartition tree of a finite set `α` (e.g., `K.RealizationCell κ`)
satisfying properties (i)–(iv) of Appendix A (`\label{app:HBT}`):
- (i) at level `p = 0`, `numRegions 0 = 1` and `region 0 0 = Finset.univ`;
- (ii) at finest level `pmax`, `region pmax k` has cardinality `1` for every `k < numRegions pmax`;
- (iii) all regions on a given level `p` are pairwise disjoint;
- (iv) each region on level `p < pmax` with cardinality `≥ 2` splits into two disjoint child
  regions at level `p + 1` whose union is the parent region. -/
structure HierarchicalBipartitionTree (α : Type u) [Fintype α] [DecidableEq α] where
  /-- Maximum partition level `p_max` (also equal to `j_max`). -/
  pmax : ℕ
  /-- Number `K^p` of regions at partition level `p ≤ pmax`. -/
  numRegions : (p : ℕ) → ℕ
  /-- The `k`-th region `C^p_k ⊆ α` at level `p` (`0 ≤ k < numRegions p`). -/
  region : (p k : ℕ) → Finset α
  /-- Every region in range is nonempty. -/
  region_nonempty : ∀ p ≤ pmax, ∀ k < numRegions p, (region p k).Nonempty
  /-- (i) Coarsest level `p = 0` consists of a single region equal to all of `α`. -/
  numRegions_zero : numRegions 0 = 1
  /-- (i) `C^0_0 = univ`. -/
  region_zero : region 0 0 = Finset.univ
  /-- (ii) Finest level `pmax` consists of `Fintype.card α` singleton regions. -/
  numRegions_pmax : numRegions pmax = Fintype.card α
  /-- (ii) Every region at `pmax` has cardinality `1`. -/
  card_region_pmax : ∀ k < numRegions pmax, (region pmax k).card = 1
  /-- (iii) Regions at the same level `p ≤ pmax` are pairwise disjoint. -/
  pairwise_disjoint : ∀ p ≤ pmax, ∀ k₁ < numRegions p, ∀ k₂ < numRegions p,
    k₁ ≠ k₂ → Disjoint (region p k₁) (region p k₂)
  /-- Regions at each level `p ≤ pmax` cover `Finset.univ`. -/
  biUnion_eq_univ : ∀ p ≤ pmax,
    (Finset.range (numRegions p)).biUnion (region p) = Finset.univ
  /-- (iv) Parent-to-child refinement: every region `C^{p+1}_{k'}` at level `p + 1 ≤ pmax` is a
  subset of a parent region `C^p_k` at level `p`. -/
  child_subset_parent : ∀ p < pmax, ∀ k' < numRegions (p + 1),
    ∃ k < numRegions p, region (p + 1) k' ⊆ region p k
  /-- (iv) Binary splitting of non-singleton regions at level `p < pmax`. -/
  split_of_card_ge_two : ∀ p < pmax, ∀ k < numRegions p, 2 ≤ (region p k).card →
    ∃ k₁ < numRegions (p + 1), ∃ k₂ < numRegions (p + 1),
      k₁ ≠ k₂ ∧ region p k = region (p + 1) k₁ ∪ region (p + 1) k₂

/-- Every region size `n^p_k = |C^p_k|` is strictly positive for `p ≤ pmax`, `k < K^p`. -/
theorem HierarchicalBipartitionTree.regionCard_pos {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {p k : ℕ} (hp : p ≤ T.pmax) (hk : k < T.numRegions p) :
    0 < (T.region p k).card :=
  Finset.card_pos.mpr (T.region_nonempty p hp k hk)

/-- The region cardinalities at any level `p ≤ pmax` sum to `Fintype.card α`. -/
theorem HierarchicalBipartitionTree.sum_regionCard_eq_card {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {p : ℕ} (hp : p ≤ T.pmax) :
    ∑ k ∈ Finset.range (T.numRegions p), (T.region p k).card = Fintype.card α := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (T.numRegions p) : Set ℕ) (T.region p) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact T.pairwise_disjoint p hp k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) hne
  rw [← Finset.card_biUnion hdisj, T.biUnion_eq_univ p hp, Finset.card_univ]

/-- Conversion from scale parameter `j` to partition level `p = pmax - j`. -/
def HierarchicalBipartitionTree.levelOfScale {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (j : ℕ) : ℕ :=
  T.pmax - j

/-- Definitional formula for `HierarchicalBipartitionTree.levelOfScale`. -/
@[simp, grind =]
theorem HierarchicalBipartitionTree.levelOfScale_eq {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (j : ℕ) :
    T.levelOfScale j = T.pmax - j := by
  rfl

/-- Every element `σ : α` belongs to the root region at level `p = 0`. -/
theorem HierarchicalBipartitionTree.mem_region_zero {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (σ : α) :
    σ ∈ T.region 0 0 := by
  rw [T.region_zero]
  exact Finset.mem_univ σ

/-- Hierarchical tree distance `d(σ, τ) = min {n^p_k | σ, τ ∈ C^p_k}` of Appendix B
(`main.tex:854-856`): the cardinality of the smallest tree region containing both `σ` and `τ`. -/
def treeDist {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (σ τ : α) : ℕ :=
  sInf {m : ℕ | ∃ p ≤ T.pmax, ∃ k < T.numRegions p,
    σ ∈ T.region p k ∧ τ ∈ T.region p k ∧ (T.region p k).card = m}

/-- The set of region cardinalities containing `σ` and `τ` is nonempty (witnessed at `p = 0`). -/
theorem treeDist_set_nonempty {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (σ τ : α) :
    {m : ℕ | ∃ p ≤ T.pmax, ∃ k < T.numRegions p,
      σ ∈ T.region p k ∧ τ ∈ T.region p k ∧ (T.region p k).card = m}.Nonempty :=
  ⟨(T.region 0 0).card, 0, Nat.zero_le _, 0, by rw [T.numRegions_zero]; exact Nat.zero_lt_one,
    T.mem_region_zero σ, T.mem_region_zero τ, rfl⟩

/-- `treeDist T σ τ` is always realized by some region `C^p_k` containing `σ` and `τ`. -/
theorem treeDist_mem {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (σ τ : α) :
    ∃ p ≤ T.pmax, ∃ k < T.numRegions p,
      σ ∈ T.region p k ∧ τ ∈ T.region p k ∧ (T.region p k).card = treeDist T σ τ :=
  Nat.sInf_mem (treeDist_set_nonempty T σ τ)

/-- `treeDist T σ τ ≤ (T.region p k).card` whenever `σ, τ ∈ T.region p k`. -/
theorem treeDist_le_card_of_mem {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {p k : ℕ} (hp : p ≤ T.pmax) (hk : k < T.numRegions p)
    {σ τ : α} (hσ : σ ∈ T.region p k) (hτ : τ ∈ T.region p k) :
    treeDist T σ τ ≤ (T.region p k).card :=
  Nat.sInf_le ⟨p, hp, k, hk, hσ, hτ, rfl⟩

/-- `treeDist T σ τ` is strictly positive for all `σ, τ`. -/
theorem treeDist_pos {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (σ τ : α) :
    0 < treeDist T σ τ := by
  obtain ⟨p, hp, k, hk, _, _, hcard⟩ := treeDist_mem T σ τ
  rw [← hcard]
  exact T.regionCard_pos hp hk

/-- `treeDist T σ σ = 1` on the diagonal (since at `pmax`, regions are singletons). -/
theorem treeDist_self {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (σ : α) :
    treeDist T σ σ = 1 := by
  have huniv : σ ∈ (Finset.range (T.numRegions T.pmax)).biUnion (T.region T.pmax) := by
    rw [T.biUnion_eq_univ T.pmax le_rfl]
    exact Finset.mem_univ σ
  rw [Finset.mem_biUnion] at huniv
  obtain ⟨k, hk, hmem⟩ := huniv
  have hk_lt : k < T.numRegions T.pmax := Finset.mem_range.mp hk
  have hle : treeDist T σ σ ≤ 1 := by
    calc treeDist T σ σ ≤ (T.region T.pmax k).card :=
          treeDist_le_card_of_mem T le_rfl hk_lt hmem hmem
      _ = 1 := T.card_region_pmax k hk_lt
  have hpos := treeDist_pos T σ σ
  omega

/-- `treeDist` is symmetric: `d(σ, τ) = d(τ, σ)`. -/
theorem treeDist_symm {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (σ τ : α) :
    treeDist T σ τ = treeDist T τ σ := by
  unfold treeDist
  congr 1
  ext m
  constructor <;> rintro ⟨p, hp, k, hk, h1, h2, hc⟩ <;> exact ⟨p, hp, k, hk, h2, h1, hc⟩

/-- The tree Hölder semi-norm `C_H(f) = sup_{σ ≠ τ} |f(σ) - f(τ)| / d(σ, τ)^β` (`main.tex:855`). -/
def treeHolderSeminorm {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (β : ℝ) (f : α → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ σ τ : α, σ ≠ τ ∧ r = |f σ - f τ| / (treeDist T σ τ : ℝ) ^ β}

/-- Discrete tree-Hölder bound: `f` is `β`-Hölder with constant `C` on `T`. -/
def IsTreeHolder {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (β C : ℝ) (f : α → ℝ) : Prop :=
  0 ≤ C ∧ ∀ σ τ : α, |f σ - f τ| ≤ C * (treeDist T σ τ : ℝ) ^ β

/-- If `f` is `β`-Hölder with constant `C ≥ 0` on `T`, then `treeHolderSeminorm T β f ≤ C`. -/
theorem treeHolderSeminorm_le {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {β C : ℝ} (hC : 0 ≤ C) {f : α → ℝ}
    (hf : IsTreeHolder T β C f) :
    treeHolderSeminorm T β f ≤ C := by
  by_cases hsub : ∃ σ τ : α, σ ≠ τ
  · refine csSup_le (let ⟨σ, τ, hne⟩ := hsub; ⟨_, σ, τ, hne, rfl⟩) ?_
    rintro r ⟨σ, τ, _, rfl⟩
    have hpos : (0 : ℝ) < (treeDist T σ τ : ℝ) ^ β :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (treeDist_pos T σ τ)) β
    exact (div_le_iff₀ hpos).mpr (hf.2 σ τ)
  · have hemp : {r : ℝ | ∃ σ τ : α, σ ≠ τ ∧
        r = |f σ - f τ| / (treeDist T σ τ : ℝ) ^ β} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro σ τ hne
      exact False.elim (hsub ⟨σ, τ, hne⟩)
    rw [treeHolderSeminorm, hemp, Real.sSup_empty]
    exact hC

/-- Every function `f : α → ℝ` satisfies `IsTreeHolder T β (treeHolderSeminorm T β f) f`. -/
theorem isTreeHolder_treeHolderSeminorm {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (β : ℝ) (f : α → ℝ) :
    IsTreeHolder T β (treeHolderSeminorm T β f) f := by
  have hbnd : BddAbove {r : ℝ | ∃ σ τ : α, σ ≠ τ ∧
      r = |f σ - f τ| / (treeDist T σ τ : ℝ) ^ β} := by
    let M : ℝ := ∑ σ : α, ∑ τ : α, |f σ - f τ| / (treeDist T σ τ : ℝ) ^ β
    refine ⟨M, ?_⟩
    rintro r ⟨σ, τ, _, rfl⟩
    have hterm : ∀ x y : α, 0 ≤ |f x - f y| / (treeDist T x y : ℝ) ^ β := fun x y ↦
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hle1 : |f σ - f τ| / (treeDist T σ τ : ℝ) ^ β ≤
        ∑ y : α, |f σ - f y| / (treeDist T σ y : ℝ) ^ β :=
      Finset.single_le_sum (fun y _ ↦ hterm σ y) (Finset.mem_univ τ)
    have hle2 : ∑ y : α, |f σ - f y| / (treeDist T σ y : ℝ) ^ β ≤ M :=
      Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm x y) (Finset.mem_univ σ)
    exact hle1.trans hle2
  refine ⟨?_, fun σ τ ↦ ?_⟩
  · by_cases hsub : ∃ σ τ : α, σ ≠ τ
    · obtain ⟨σ, τ, hne⟩ := hsub
      have h0 : 0 ≤ |f σ - f τ| / (treeDist T σ τ : ℝ) ^ β :=
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact h0.trans (le_csSup hbnd ⟨σ, τ, hne, rfl⟩)
    · have hemp : {r : ℝ | ∃ σ τ : α, σ ≠ τ ∧
          r = |f σ - f τ| / (treeDist T σ τ : ℝ) ^ β} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x y hxy; exact False.elim (hsub ⟨x, y, hxy⟩)
      rw [treeHolderSeminorm, hemp, Real.sSup_empty]
  · by_cases heq : σ = τ
    · subst heq; simp only [sub_self, abs_zero]
      by_cases hsub : ∃ x y : α, x ≠ y
      · obtain ⟨x, y, hxy⟩ := hsub
        have h0 : 0 ≤ |f x - f y| / (treeDist T x y : ℝ) ^ β :=
          div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        exact mul_nonneg (h0.trans (le_csSup hbnd ⟨x, y, hxy, rfl⟩))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · have hemp : {r : ℝ | ∃ x y : α, x ≠ y ∧
            r = |f x - f y| / (treeDist T x y : ℝ) ^ β} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro x y hxy; exact False.elim (hsub ⟨x, y, hxy⟩)
        rw [treeHolderSeminorm, hemp, Real.sSup_empty, zero_mul]
    · have hpos : (0 : ℝ) < (treeDist T σ τ : ℝ) ^ β :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (treeDist_pos T σ τ)) β
      exact (div_le_iff₀ hpos).mp (le_csSup hbnd ⟨σ, τ, heq, rfl⟩)

end HierarchicalBipartition

/-! ### 2. Multiscale Dictionaries, `\kappa`-HGLET, and `\kappa`-GHWT -/

section MultiscaleDictionaries

/-- A multiscale orthonormal-basis dictionary on `EuclideanSpace ℝ α` indexed by scale
`j ∈ {0, ..., J}` (equivalently level `p = jmax - j`), where each scale `j` provides an
orthonormal basis `basis j : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)`. -/
structure MultiscaleONBDictionary (α : Type u) [Fintype α] [DecidableEq α] where
  /-- Maximum scale index `J` (`0 ≤ J ≤ jmax`). -/
  maxScale : ℕ
  /-- The orthonormal basis `Φ^j` at each scale `j ≤ maxScale`. -/
  basis : (j : ℕ) → OrthonormalBasis α ℝ (EuclideanSpace ℝ α)
  /-- At the finest scale `j = 0`, the basis coincides with the standard delta basis. -/
  basis_zero : ∀ i : α, basis 0 i = EuclideanSpace.single i 1

/-- Expansion coefficient vector `Φ^j f` (`i ↦ ⟪basis j i, f⟫`). -/
def dictTransform {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (j : ℕ) (f : EuclideanSpace ℝ α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun i : α ↦ ⟪D.basis j i, f⟫_ℝ

/-- Coordinate evaluation of `dictTransform D j f`. -/
@[simp, grind =]
theorem dictTransform_apply {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (j : ℕ) (f : EuclideanSpace ℝ α) (i : α) :
    dictTransform D j f i = ⟪D.basis j i, f⟫_ℝ := by
  rfl

/-- `dictTransform D j` preserves the Euclidean norm (`‖dictTransform D j f‖ = ‖f‖`). -/
theorem norm_dictTransform {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (j : ℕ) (f : EuclideanSpace ℝ α) :
    ‖dictTransform D j f‖ = ‖f‖ := by
  have h1 : ‖dictTransform D j f‖ ^ 2 = ∑ i : α, ‖⟪D.basis j i, f⟫_ℝ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [dictTransform]
  have h2 : ∑ i : α, ‖⟪D.basis j i, f⟫_ℝ‖ ^ 2 = ‖f‖ ^ 2 :=
    (D.basis j).sum_sq_norm_inner_right f
  have hsq : ‖dictTransform D j f‖ ^ 2 = ‖f‖ ^ 2 := h1.trans h2
  nlinarith [norm_nonneg (dictTransform D j f), norm_nonneg f]

/-- Linearity of `dictTransform D j` on differences. -/
theorem dictTransform_sub {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (j : ℕ) (f g : EuclideanSpace ℝ α) :
    dictTransform D j (f - g) = dictTransform D j f - dictTransform D j g := by
  ext i
  simp [dictTransform_apply, inner_sub_right]

/-- `dictTransform D 0 f = f` at the finest scale `j = 0` (`main.tex:216, 271`). -/
@[simp, grind =]
theorem dictTransform_zero {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (f : EuclideanSpace ℝ α) :
    dictTransform D 0 f = f := by
  ext i
  rw [dictTransform_apply, D.basis_zero i, EuclideanSpace.inner_single_left]
  simp

/-- Tight-frame norm identity over scales `0 ≤ j ≤ J` (`main.tex:355`). -/
theorem sum_norm_sq_dictTransform {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (f : EuclideanSpace ℝ α) :
    ∑ j ∈ Finset.range (D.maxScale + 1), ‖dictTransform D j f‖ ^ 2 =
      ((D.maxScale + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 := by
  simp_rw [norm_dictTransform, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The support subspace of vectors in `EuclideanSpace ℝ α` vanishing outside region `R`. -/
def regionSupportSubmodule {α : Type u} (R : Finset α) :
    Submodule ℝ (EuclideanSpace ℝ α) where
  carrier := {x : EuclideanSpace ℝ α | ∀ i ∉ R, x i = 0}
  zero_mem' i _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- Orthogonal projection of a linear operator `L` onto `regionSupportSubmodule R`. -/
def regionRestrictedOp {α : Type u} [Fintype α]
    (L : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α) (R : Finset α) :
    regionSupportSubmodule R →ₗ[ℝ] regionSupportSubmodule R where
  toFun x := ⟨(regionSupportSubmodule R).starProjection (L x.1),
    Submodule.starProjection_apply_mem (regionSupportSubmodule R) _⟩
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Symmetry of `regionRestrictedOp L R` inherited from `L.IsSymmetric`. -/
theorem regionRestrictedOp_isSymmetric {α : Type u} [Fintype α]
    {L : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α} (hL : L.IsSymmetric)
    (R : Finset α) : (regionRestrictedOp L R).IsSymmetric := by
  let S := regionSupportSubmodule R
  intro x y
  change ⟪S.starProjection (L x.1), y.1⟫_ℝ = ⟪x.1, S.starProjection (L y.1)⟫_ℝ
  calc ⟪S.starProjection (L x.1), y.1⟫_ℝ
      = ⟪L x.1, S.starProjection y.1⟫_ℝ := Submodule.inner_starProjection_left_eq_right S _ _
    _ = ⟪L x.1, y.1⟫_ℝ := by rw [(Submodule.starProjection_eq_self_iff (K := S)).mpr y.2]
    _ = ⟪x.1, L y.1⟫_ℝ := hL x.1 y.1
    _ = ⟪S.starProjection x.1, L y.1⟫_ℝ := by
        rw [(Submodule.starProjection_eq_self_iff (K := S)).mpr x.2]
    _ = ⟪x.1, S.starProjection (L y.1)⟫_ℝ :=
        Submodule.inner_starProjection_left_eq_right S x.1 (L y.1)

/-- Dimension of `regionSupportSubmodule R` equals `R.card`. -/
theorem finrank_regionSupportSubmodule {α : Type u}
    (R : Finset α) : Module.finrank ℝ (regionSupportSubmodule R) = R.card := by
  classical
  let S := regionSupportSubmodule R
  let e : S ≃ₗ[ℝ] ({i : α // i ∈ R} → ℝ) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun g ↦ ⟨WithLp.toLp 2 fun i ↦ if hi : i ∈ R then g ⟨i, hi⟩ else 0,
        fun i hi ↦ by simp [hi]⟩
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i ∈ R
        · simp [hi]
        · simp [hi, x.2 i hi]
      right_inv := fun g ↦ by
        ext ⟨i, hi⟩
        simp [hi]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- The restriction of a symmetric operator `L` (e.g., Hodge Laplacian on a simplicial complex)
to `regionSupportSubmodule R` yields an orthonormal eigenbasis supported on `R` via the spectral
theorem (`LinearMap.IsSymmetric.eigenvectorBasis`), forming the `κ`-HGLET region basis vectors
`φ^p_{k, l}` (`main.tex:194-200`, `794-802`). -/
def hgletRegionEigenbasis {α : Type u} [Fintype α]
    (L : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α) (hL : L.IsSymmetric)
    (R : Finset α) :
    OrthonormalBasis (Fin R.card) ℝ (regionSupportSubmodule R) :=
  (regionRestrictedOp_isSymmetric hL R).eigenvectorBasis (finrank_regionSupportSubmodule R)

/-- Disjointness of region supports yields orthogonality between HGLET vectors on distinct regions
at the same level (`main.tex:198`). -/
theorem inner_eq_zero_of_disjoint_support {α : Type u} [Fintype α]
    {R₁ R₂ : Finset α} (hdisj : Disjoint R₁ R₂) {x y : EuclideanSpace ℝ α}
    (hx : ∀ i ∉ R₁, x i = 0) (hy : ∀ i ∉ R₂, y i = 0) :
    ⟪x, y⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ R₁
  · have hi2 : i ∉ R₂ := Finset.disjoint_left.mp hdisj hi
    rw [hy i hi2, zero_mul]
  · rw [hx i hi, mul_zero]

/-- On any region `R` of a partition, the constant vector `1_R / √|R|` is unit-norm and supported
on `R`, representing the `l = 0` scaling vector of the `κ`-GHWT (`main.tex:206, 824`). -/
def regionScalingVec {α : Type u} [DecidableEq α] (R : Finset α) :
    EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun i ↦ if i ∈ R then (Real.sqrt (R.card : ℝ))⁻¹ else 0

/-- Support condition for `regionScalingVec R`. -/
theorem regionScalingVec_apply_of_not_mem {α : Type u} [DecidableEq α]
    (R : Finset α) {i : α} (hi : i ∉ R) :
    regionScalingVec R i = 0 := by
  simp [regionScalingVec, hi]

/-- Unit norm of `regionScalingVec R` when `R` is nonempty. -/
theorem norm_regionScalingVec {α : Type u} [Fintype α] [DecidableEq α]
    {R : Finset α} (hR : R.Nonempty) :
    ‖regionScalingVec R‖ = 1 := by
  have hpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hsq : ‖regionScalingVec R‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [regionScalingVec, Real.norm_eq_abs, sq_abs]
    calc ∑ i : α, (if i ∈ R then (Real.sqrt (R.card : ℝ))⁻¹ else 0) ^ 2
        = ∑ i : α, (if i ∈ R then ((Real.sqrt (R.card : ℝ))⁻¹) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ i ∈ R, ((Real.sqrt (R.card : ℝ))⁻¹) ^ 2 := by
          rw [← Finset.sum_filter (p := (· ∈ R)), Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = (R.card : ℝ) * ((Real.sqrt (R.card : ℝ))⁻¹) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          rw [inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (regionScalingVec R)]

/-- When `L` is symmetric and annihilates the region constant vector `regionScalingVec R`, every
eigenvector `v : regionSupportSubmodule R` of `regionRestrictedOp L R` with nonzero eigenvalue
`μ ≠ 0` has zero sum `∑ i : α, v.1 i = 0`, discharging the zero-mean condition in Theorem 3 for
`κ`-HGLET (`main.tex:880-883`). -/
theorem hgletRegionEigenbasis_sum_eq_zero {α : Type u} [Fintype α] [DecidableEq α]
    {L : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α} (hL : L.IsSymmetric)
    {R : Finset α} (hR : R.Nonempty) (hL0 : L (regionScalingVec R) = 0)
    (v : regionSupportSubmodule R) {μ : ℝ} (hμ : μ ≠ 0)
    (hv : regionRestrictedOp L R v = μ • v) :
    ∑ i : α, v.1 i = 0 := by
  let S := regionSupportSubmodule R
  have hsc_mem : regionScalingVec R ∈ S := fun i hi ↦ regionScalingVec_apply_of_not_mem R hi
  have hinner_zero : ⟪v.1, regionScalingVec R⟫_ℝ = 0 := by
    have h1 : μ * ⟪v.1, regionScalingVec R⟫_ℝ = 0 := by
      calc μ * ⟪v.1, regionScalingVec R⟫_ℝ
          = ⟪(μ • v).1, regionScalingVec R⟫_ℝ := by
              rw [Submodule.coe_smul_of_tower, real_inner_smul_left]
        _ = ⟪(regionRestrictedOp L R v).1, regionScalingVec R⟫_ℝ := by rw [hv]
        _ = ⟪S.starProjection (L v.1), regionScalingVec R⟫_ℝ := rfl
        _ = ⟪L v.1, S.starProjection (regionScalingVec R)⟫_ℝ :=
              Submodule.inner_starProjection_left_eq_right S _ _
        _ = ⟪L v.1, regionScalingVec R⟫_ℝ := by
              rw [(Submodule.starProjection_eq_self_iff (K := S)).mpr hsc_mem]
        _ = ⟪v.1, L (regionScalingVec R)⟫_ℝ := hL v.1 (regionScalingVec R)
        _ = 0 := by rw [hL0, inner_zero_right]
    exact (mul_eq_zero.mp h1).resolve_left hμ
  have hpos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hscale_ne : (Real.sqrt (R.card : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  have hinner_eq : ⟪v.1, regionScalingVec R⟫_ℝ =
      (Real.sqrt (R.card : ℝ))⁻¹ * ∑ i : α, v.1 i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, regionScalingVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ R
    · simp [hi]
    · simp [hi, v.2 i hi]
  rw [hinner_eq] at hinner_zero
  exact (mul_eq_zero.mp hinner_zero).resolve_left hscale_ne

/-- The `κ`-GHWT Haar vector associated with a parent region `R = R₁ ⊔ R₂` split into two
nonempty disjoint child regions `R₁` and `R₂` (`main.tex:206`):
`ψ_{Haar} = √(|R₂| / |R|) · ψ_{R₁, 0} - √(|R₁| / |R|) · ψ_{R₂, 0}`. -/
def regionHaarVec {α : Type u} [DecidableEq α]
    (R₁ R₂ : Finset α) : EuclideanSpace ℝ α :=
  let n : ℝ := (R₁.card + R₂.card : ℝ)
  Real.sqrt ((R₂.card : ℝ) / n) • regionScalingVec R₁ -
    Real.sqrt ((R₁.card : ℝ) / n) • regionScalingVec R₂

/-- The `κ`-GHWT Haar vector is unit-norm, supported on `R₁ ∪ R₂`, and orthogonal to the parent
scaling vector `regionScalingVec (R₁ ∪ R₂)` (zero sum on `R₁ ∪ R₂`, `main.tex:206`). -/
theorem regionHaarVec_unit_and_ortho {α : Type u} [Fintype α] [DecidableEq α]
    {R₁ R₂ : Finset α} (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty) (hdisj : Disjoint R₁ R₂) :
    ‖regionHaarVec R₁ R₂‖ = 1 ∧
      ⟪regionHaarVec R₁ R₂, regionScalingVec (R₁ ∪ R₂)⟫_ℝ = 0 ∧
      (∀ i ∉ R₁ ∪ R₂, regionHaarVec R₁ R₂ i = 0) := by
  have h1pos : (0 : ℝ) < R₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₁)
  have h2pos : (0 : ℝ) < R₂.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₂)
  have hnpos : (0 : ℝ) < (R₁.card + R₂.card : ℝ) := add_pos h1pos h2pos
  have hortho_child : ⟪regionScalingVec R₁, regionScalingVec R₂⟫_ℝ = 0 :=
    inner_eq_zero_of_disjoint_support hdisj
      (fun _ hi ↦ regionScalingVec_apply_of_not_mem R₁ hi)
      (fun _ hi ↦ regionScalingVec_apply_of_not_mem R₂ hi)
  have hortho_child' : ⟪regionScalingVec R₂, regionScalingVec R₁⟫_ℝ = 0 := by
    rw [real_inner_comm, hortho_child]
  have hn1 : ‖regionScalingVec R₁‖ = 1 := norm_regionScalingVec hR₁
  have hn2 : ‖regionScalingVec R₂‖ = 1 := norm_regionScalingVec hR₂
  have hnorm : ‖regionHaarVec R₁ R₂‖ = 1 := by
    have hsq : ‖regionHaarVec R₁ R₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, regionHaarVec]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hortho_child, hortho_child', mul_zero, zero_sub]
      rw [norm_smul, norm_smul, hn1, hn2, mul_one, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg h2pos.le hnpos.le),
        Real.sq_sqrt (div_nonneg h1pos.le hnpos.le)]
      field_simp [hnpos.ne']
      ring
    nlinarith [norm_nonneg (regionHaarVec R₁ R₂)]
  have hinner_par : ⟪regionHaarVec R₁ R₂, regionScalingVec (R₁ ∪ R₂)⟫_ℝ = 0 := by
    have hcard_union : ((R₁ ∪ R₂).card : ℝ) = (R₁.card : ℝ) + (R₂.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hpar : ∀ {S : Finset α}, S.Nonempty → S ⊆ R₁ ∪ R₂ →
        ⟪regionScalingVec S, regionScalingVec (R₁ ∪ R₂)⟫_ℝ =
          Real.sqrt ((S.card : ℝ) / ((R₁.card : ℝ) + (R₂.card : ℝ))) := by
      intro S hS hsub
      have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, regionScalingVec]
      calc ∑ i : α, (if i ∈ R₁ ∪ R₂ then (Real.sqrt ((R₁ ∪ R₂).card : ℝ))⁻¹ else 0) *
              (if i ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ else 0)
          = ∑ i : α, (if i ∈ S then (Real.sqrt ((R₁ ∪ R₂).card : ℝ))⁻¹ *
              (Real.sqrt (S.card : ℝ))⁻¹ else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ S
            · simp [hi, hsub hi]
            · simp [hi]
        _ = ∑ i ∈ S, (Real.sqrt ((R₁ ∪ R₂).card : ℝ))⁻¹ *
              (Real.sqrt (S.card : ℝ))⁻¹ := by
            rw [← Finset.sum_filter (p := (· ∈ S)), Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = (S.card : ℝ) * ((Real.sqrt ((R₁ ∪ R₂).card : ℝ))⁻¹ *
              (Real.sqrt (S.card : ℝ))⁻¹) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = Real.sqrt ((S.card : ℝ) / ((R₁.card : ℝ) + (R₂.card : ℝ))) := by
            rw [hcard_union, Real.sqrt_div hSpos.le, div_eq_mul_inv]
            have hrS : Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ) = (S.card : ℝ) :=
              Real.mul_self_sqrt hSpos.le
            have hrS_ne : Real.sqrt (S.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
            calc (S.card : ℝ) * ((Real.sqrt ((R₁.card : ℝ) + (R₂.card : ℝ)))⁻¹ *
                  (Real.sqrt (S.card : ℝ))⁻¹)
                = (Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ)) *
                    ((Real.sqrt ((R₁.card : ℝ) + (R₂.card : ℝ)))⁻¹ *
                      (Real.sqrt (S.card : ℝ))⁻¹) := by rw [hrS]
              _ = Real.sqrt (S.card : ℝ) * (Real.sqrt ((R₁.card : ℝ) + (R₂.card : ℝ)))⁻¹ := by
                  field_simp [hrS_ne]
    have hi1 := hpar hR₁ Finset.subset_union_left
    have hi2 := hpar hR₂ Finset.subset_union_right
    rw [regionHaarVec, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hi1, hi2]
    ring
  refine ⟨hnorm, hinner_par, fun i hi ↦ ?_⟩
  rw [Finset.mem_union, not_or] at hi
  simp [regionHaarVec, regionScalingVec_apply_of_not_mem R₁ hi.1,
    regionScalingVec_apply_of_not_mem R₂ hi.2]

end MultiscaleDictionaries

/-! ### 3. Theorem 3: Fast Decay of Dictionary Coefficients (Appendix B, `main.tex:866-892`) -/

section FastDecay

/-- **Theorem 3** (Fast Decay of Dictionary Coefficients as Scale Decreases, `main.tex:866-871`):
For a finite set `α` equipped with a hierarchical bipartition tree `T`, suppose `f : α → ℝ` is
`β`-Hölder continuous (`0 ≤ β ≤ 1`) with constant `C_H` (i.e., `IsTreeHolder T β C_H f`).
Then for any unit-norm vector `φ` supported on region `C^p_k` (`p ≤ T.pmax`, `k < T.numRegions p`)
that is orthogonal to constant vectors on `C^p_k` (`∑ σ, φ σ = 0`), its inner product satisfies
`|∑ σ, f σ * φ σ| ≤ C_H * (n^p_k)^(β + 1/2)`. -/
theorem fast_decay_multiscale_coeff {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {β C_H : ℝ} (hβ_pos : 0 ≤ β)
    {f : α → ℝ} (hf : IsTreeHolder T β C_H f)
    {p k : ℕ} (hp : p ≤ T.pmax) (hk : k < T.numRegions p)
    {φ : α → ℝ} (hsupp : ∀ σ ∉ T.region p k, φ σ = 0)
    (hnorm : ∑ σ : α, φ σ ^ 2 = 1) (hmean : ∑ σ : α, φ σ = 0) :
    |∑ σ : α, f σ * φ σ| ≤ C_H * ((T.region p k).card : ℝ) ^ (β + (1 : ℝ) / 2) := by
  let R := T.region p k
  have hR_ne : R.Nonempty := T.region_nonempty p hp k hk
  obtain ⟨σ₀, hσ₀⟩ := hR_ne
  have hmean_R : ∑ σ ∈ R, φ σ = 0 := by
    calc ∑ σ ∈ R, φ σ
        = ∑ σ : α, (if σ ∈ R then φ σ else 0) := by
          rw [← Finset.sum_filter (p := (· ∈ R)), Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ σ : α, φ σ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          by_cases hσ : σ ∈ R
          · simp [hσ]
          · simp [hσ, hsupp σ hσ]
      _ = 0 := hmean
  have hsum_shift : ∑ σ : α, f σ * φ σ = ∑ σ ∈ R, (f σ - f σ₀) * φ σ := by
    calc ∑ σ : α, f σ * φ σ
        = ∑ σ : α, (if σ ∈ R then f σ * φ σ else 0) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          by_cases hσ : σ ∈ R
          · simp [hσ]
          · simp [hσ, hsupp σ hσ]
      _ = ∑ σ ∈ R, f σ * φ σ := by
          rw [← Finset.sum_filter (p := (· ∈ R)), Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ σ ∈ R, (f σ - f σ₀) * φ σ + f σ₀ * ∑ σ ∈ R, φ σ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          ring
      _ = ∑ σ ∈ R, (f σ - f σ₀) * φ σ := by rw [hmean_R, mul_zero, add_zero]
  have hpt : ∀ σ ∈ R, |f σ - f σ₀| ≤ C_H * (R.card : ℝ) ^ β := by
    intro σ hσ
    calc |f σ - f σ₀| ≤ C_H * (treeDist T σ σ₀ : ℝ) ^ β := hf.2 σ σ₀
      _ ≤ C_H * (R.card : ℝ) ^ β := by
          refine mul_le_mul_of_nonneg_left ?_ hf.1
          exact Real.rpow_le_rpow (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (treeDist_le_card_of_mem T hp hk hσ hσ₀)) hβ_pos
  have hl1 : ∑ σ ∈ R, |φ σ| ≤ Real.sqrt (R.card : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ)) (fun σ ↦ |φ σ|)
    have hsum_one : ∑ _σ ∈ R, (1 : ℝ) ^ 2 = (R.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_sq : ∑ σ ∈ R, |φ σ| ^ 2 = 1 := by
      simp_rw [sq_abs]
      calc ∑ σ ∈ R, φ σ ^ 2
          = ∑ σ : α, (if σ ∈ R then φ σ ^ 2 else 0) := by
            rw [← Finset.sum_filter (p := (· ∈ R)), Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ σ : α, φ σ ^ 2 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            by_cases hσ : σ ∈ R
            · simp [hσ]
            · simp [hσ, hsupp σ hσ]
        _ = 1 := hnorm
    rw [hsum_one, hsum_sq, mul_one] at hcs
    simp_rw [one_mul] at hcs
    have hnonneg : 0 ≤ ∑ σ ∈ R, |φ σ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hcs
  have hR_nonneg : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hR_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (T.regionCard_pos hp hk)
  have hrpow : (R.card : ℝ) ^ β * Real.sqrt (R.card : ℝ) =
      (R.card : ℝ) ^ (β + (1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR_pos]
  calc |∑ σ : α, f σ * φ σ|
      = |∑ σ ∈ R, (f σ - f σ₀) * φ σ| := by rw [hsum_shift]
    _ ≤ ∑ σ ∈ R, |(f σ - f σ₀) * φ σ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ ∈ R, |f σ - f σ₀| * |φ σ| := by simp_rw [abs_mul]
    _ ≤ ∑ σ ∈ R, (C_H * (R.card : ℝ) ^ β) * |φ σ| := by
        refine Finset.sum_le_sum fun σ hσ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hpt σ hσ) (abs_nonneg _)
    _ = C_H * (R.card : ℝ) ^ β * ∑ σ ∈ R, |φ σ| := by
        rw [← Finset.mul_sum]
    _ ≤ C_H * (R.card : ℝ) ^ β * Real.sqrt (R.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left hl1 ?_
        exact mul_nonneg hf.1 (Real.rpow_nonneg hR_nonneg _)
    _ = C_H * (R.card : ℝ) ^ (β + (1 : ℝ) / 2) := by
        rw [mul_assoc, hrpow]

/-- Specialized Corollary for Theorem 3 (`main.tex:866-871`) using the intrinsic tree Hölder
semi-norm `treeHolderSeminorm T β f`, simultaneously covering both the `κ`-HGLET coefficients
`c^p_{k, l}` and the `κ`-GHWT coefficients `d^p_{k, l}` (`l ≥ 1`). -/
theorem fast_decay_hglet_and_ghwt {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {β : ℝ} (hβ_pos : 0 < β) (f : α → ℝ)
    {p k : ℕ} (hp : p ≤ T.pmax) (hk : k < T.numRegions p)
    {φ ψ : α → ℝ}
    (hφ_supp : ∀ σ ∉ T.region p k, φ σ = 0) (hφ_norm : ∑ σ : α, φ σ ^ 2 = 1)
    (hφ_mean : ∑ σ : α, φ σ = 0)
    (hψ_supp : ∀ σ ∉ T.region p k, ψ σ = 0) (hψ_norm : ∑ σ : α, ψ σ ^ 2 = 1)
    (hψ_mean : ∑ σ : α, ψ σ = 0) :
    |∑ σ : α, f σ * φ σ| ≤
        treeHolderSeminorm T β f * ((T.region p k).card : ℝ) ^ (β + (1 : ℝ) / 2) ∧
      |∑ σ : α, f σ * ψ σ| ≤
        treeHolderSeminorm T β f * ((T.region p k).card : ℝ) ^ (β + (1 : ℝ) / 2) :=
  ⟨fast_decay_multiscale_coeff T hβ_pos.le (isTreeHolder_treeHolderSeminorm T β f)
      hp hk hφ_supp hφ_norm hφ_mean,
    fast_decay_multiscale_coeff T hβ_pos.le (isTreeHolder_treeHolderSeminorm T β f)
      hp hk hψ_supp hψ_norm hψ_mean⟩

/-- Concrete connection between Theorem 3 (`fast_decay_multiscale_coeff`) and the constructed
`κ`-GHWT Haar vectors `regionHaarVec`: whenever parent region `T.region p k` splits into disjoint
children `R₁, R₂`, the Haar coefficient `⟪WithLp.toLp 2 f, regionHaarVec R₁ R₂⟫` satisfies the
Theorem 3 decay bound `treeHolderSeminorm T β f * (n^p_k)^(β + 1/2)`. -/
theorem fast_decay_regionHaarVec {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {β : ℝ} (hβ_pos : 0 < β) (f : α → ℝ)
    {p k : ℕ} (hp : p ≤ T.pmax) (hk : k < T.numRegions p)
    {R₁ R₂ : Finset α} (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty) (hdisj : Disjoint R₁ R₂)
    (hsplit : T.region p k = R₁ ∪ R₂) :
    |∑ σ : α, f σ * regionHaarVec R₁ R₂ σ| ≤
      treeHolderSeminorm T β f * ((T.region p k).card : ℝ) ^ (β + (1 : ℝ) / 2) := by
  obtain ⟨hnorm, hortho, hsupp⟩ := regionHaarVec_unit_and_ortho hR₁ hR₂ hdisj
  have hnorm_sum : ∑ σ : α, regionHaarVec R₁ R₂ σ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq (regionHaarVec R₁ R₂)
    rw [hnorm, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hmean_sum : ∑ σ : α, regionHaarVec R₁ R₂ σ = 0 := by
    have hcard_pos : (0 : ℝ) < (T.region p k).card := Nat.cast_pos.mpr (T.regionCard_pos hp hk)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ((T.region p k).card : ℝ) := Real.sqrt_pos.mpr hcard_pos
    have hinner : ⟪regionHaarVec R₁ R₂, regionScalingVec (T.region p k)⟫_ℝ = 0 := by
      rw [hsplit]; exact hortho
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial, dotProduct] at hinner
    have hsum_R : ∑ σ : α, regionScalingVec (T.region p k) σ * regionHaarVec R₁ R₂ σ =
        (Real.sqrt ((T.region p k).card : ℝ))⁻¹ * ∑ σ : α, regionHaarVec R₁ R₂ σ := by
      calc ∑ σ : α, regionScalingVec (T.region p k) σ * regionHaarVec R₁ R₂ σ
          = ∑ σ : α, if σ ∈ T.region p k then
              (Real.sqrt ((T.region p k).card : ℝ))⁻¹ * regionHaarVec R₁ R₂ σ else 0 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            by_cases hσ : σ ∈ T.region p k
            · simp [regionScalingVec, hσ]
            · have hσ' : σ ∉ R₁ ∪ R₂ := hsplit ▸ hσ
              simp [regionScalingVec, hσ, hsupp σ hσ']
        _ = ∑ σ : α, (Real.sqrt ((T.region p k).card : ℝ))⁻¹ * regionHaarVec R₁ R₂ σ := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            by_cases hσ : σ ∈ T.region p k
            · simp [hσ]
            · have hσ' : σ ∉ R₁ ∪ R₂ := hsplit ▸ hσ
              simp [hσ, hsupp σ hσ']
        _ = (Real.sqrt ((T.region p k).card : ℝ))⁻¹ * ∑ σ : α, regionHaarVec R₁ R₂ σ := by
            rw [← Finset.mul_sum]
    rw [hsum_R] at hinner
    exact (mul_eq_zero.mp hinner).resolve_left (inv_ne_zero hsqrt_pos.ne')
  exact fast_decay_multiscale_coeff T hβ_pos.le (isTreeHolder_treeHolderSeminorm T β f)
    hp hk (fun σ hσ ↦ hsupp σ (hsplit ▸ hσ)) hnorm_sum hmean_sum

/-- Remark following Theorem 3 (`main.tex:875-882`): when a hierarchical bipartition tree `T`
has balanced region sizes `(T.region p k).card ≤ Fintype.card α / 2^p`, the dictionary
coefficient satisfies `|∑ σ, f σ * φ σ| ≤ C_H * (|α| / 2^p)^(β + 1/2)`. -/
theorem fast_decay_balanced_bound {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) {β C_H : ℝ} (hβ_pos : 0 ≤ β)
    {f : α → ℝ} (hf : IsTreeHolder T β C_H f)
    {p k : ℕ} (hp : p ≤ T.pmax) (hk : k < T.numRegions p)
    (hbal : ((T.region p k).card : ℝ) ≤ (Fintype.card α : ℝ) / (2 : ℝ) ^ p)
    {φ : α → ℝ} (hsupp : ∀ σ ∉ T.region p k, φ σ = 0)
    (hnorm : ∑ σ : α, φ σ ^ 2 = 1) (hmean : ∑ σ : α, φ σ = 0) :
    |∑ σ : α, f σ * φ σ| ≤ C_H * ((Fintype.card α : ℝ) / (2 : ℝ) ^ p) ^ (β + (1 : ℝ) / 2) := by
  have hc := fast_decay_multiscale_coeff T hβ_pos hf hp hk hsupp hnorm hmean
  refine hc.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hf.1
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hbal (by linarith)

end FastDecay

/-! ### 4. Theorem 4: Approximation Power of Multiscale Bases (Appendix B, `main.tex:896-907`) -/

section ApproximationPower

/-- Non-increasing rearrangement `β : ℕ → ℝ` of `{|⟨f, b_l⟩|}` padded by `0` for `j ≥ n`. -/
def sortedCoeffSeq {ι : Type u} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) (f : E) : ℕ → ℝ :=
  let n := Fintype.card ι
  let vals : Fin n → ℝ := fun r ↦
    |⟪f, b ((Fintype.equivFin ι).symm r)⟫_ℝ|
  let perm := Tuple.sort vals
  fun j ↦ if hj : j < n then vals (perm ⟨n - 1 - j, by omega⟩) else 0

/-- `sortedCoeffSeq` is nonnegative everywhere. -/
theorem sortedCoeffSeq_nonneg {ι : Type u} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) (f : E) (j : ℕ) :
    0 ≤ sortedCoeffSeq b f j := by
  unfold sortedCoeffSeq
  split_ifs with hj
  · exact abs_nonneg _
  · exact le_rfl

/-- `sortedCoeffSeq` is antitone (non-increasing) on `ℕ`. -/
theorem sortedCoeffSeq_antitone {ι : Type u} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) (f : E) :
    Antitone (sortedCoeffSeq b f) := by
  intro j₁ j₂ hle
  dsimp only [sortedCoeffSeq]
  set n := Fintype.card ι
  set vals : Fin n → ℝ := fun r ↦ |⟪f, b ((Fintype.equivFin ι).symm r)⟫_ℝ|
  set perm := Tuple.sort vals
  have hmono : Monotone (vals ∘ perm) := Tuple.monotone_sort vals
  by_cases h1 : j₁ < n
  · by_cases h2 : j₂ < n
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      have hidx : (⟨n - 1 - j₂, by omega⟩ : Fin n) ≤ ⟨n - 1 - j₁, by omega⟩ := by
        change n - 1 - j₂ ≤ n - 1 - j₁
        omega
      exact hmono hidx
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
      exact abs_nonneg _
  · by_cases h2 : j₂ < n
    · exfalso; omega
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- For any `p > 0`, the `p`-th power sum over `ℕ` of `sortedCoeffSeq b f` equals the finite sum
`∑ l, |⟨f, b_l⟩|^p`, hence `Summable (fun j ↦ sortedCoeffSeq b f j ^ p)`. -/
theorem summable_sortedCoeffSeq_rpow {ι : Type u} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) (f : E) {p : ℝ} (hp : 0 < p) :
    Summable (fun j : ℕ ↦ sortedCoeffSeq b f j ^ p) ∧
      ∑' j : ℕ, sortedCoeffSeq b f j ^ p = ∑ l : ι, |⟪f, b l⟫_ℝ| ^ p := by
  set n := Fintype.card ι
  set vals : Fin n → ℝ := fun r ↦ |⟪f, b ((Fintype.equivFin ι).symm r)⟫_ℝ|
  set perm := Tuple.sort vals
  have hzero : ∀ j ∉ Finset.range n, sortedCoeffSeq b f j ^ p = 0 := by
    intro j hj
    have hj_ge : ¬ j < n := by simpa [Finset.mem_range] using hj
    have hval : sortedCoeffSeq b f j = 0 := by
      unfold sortedCoeffSeq
      rw [dite_eq_right_of_eq_false (eq_false hj_ge)]
    rw [hval, Real.zero_rpow hp.ne']
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hrange : ∑ j ∈ Finset.range n, sortedCoeffSeq b f j ^ p =
      ∑ j : Fin n, vals (perm ⟨n - 1 - j.1, by omega⟩) ^ p := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < n := j.isLt
    have hval : sortedCoeffSeq b f j = vals (perm ⟨n - 1 - j.1, by omega⟩) := by
      unfold sortedCoeffSeq; rw [dite_eq_left_of_eq_true (eq_true hj)]
    rw [hval]
  rw [hrange]
  let rev : Fin n ≃ Fin n :=
    { toFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
      invFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  have hbij : ∑ j : Fin n, vals (perm (rev j)) ^ p = ∑ r : Fin n, vals r ^ p := by
    calc ∑ j : Fin n, vals (perm (rev j)) ^ p
        = ∑ k : Fin n, vals (perm k) ^ p := Equiv.sum_comp rev (fun k ↦ vals (perm k) ^ p)
      _ = ∑ r : Fin n, vals r ^ p := Equiv.sum_comp perm (fun r ↦ vals r ^ p)
  change (∑ j : Fin n, vals (perm (rev j)) ^ p) = _
  rw [hbij]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun l ↦ |⟪f, b l⟫_ℝ| ^ p)

/-- The index set `topCoeffSupport b m f ⊆ ι` of the `min m (card ι)` largest-magnitude
coefficients of `f` in orthonormal basis `b`. -/
def topCoeffSupport {ι : Type u} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) (f : E) : Finset ι :=
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let vals : Fin n → ℝ := fun r ↦ |⟪f, b (e.symm r)⟫_ℝ|
  let perm := Tuple.sort vals
  (Finset.range (min m n)).attach.image fun j ↦
    e.symm (perm ⟨n - 1 - j.1, by have hj := Finset.mem_range.mp j.2; omega⟩)

/-- `topCoeffSupport b m f` has cardinality at most `m` (exact `min m (card ι)`). -/
theorem card_topCoeffSupport_le {ι : Type u} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) (f : E) :
    (topCoeffSupport b m f).card ≤ m := by
  unfold topCoeffSupport
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_attach, Finset.card_range]
  exact min_le_left _ _

/-- The best nonlinear `m`-term approximation `P_m f = ∑ l ∈ S_m, ⟨f, b_l⟩ b_l` in `b`
(`main.tex:899-902`). -/
def bestNonlinearApprox {ι : Type u} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) (f : E) : E :=
  ∑ l ∈ topCoeffSupport b m f, ⟪b l, f⟫_ℝ • b l

/-- The squared `L²` residual `‖f - P_m f‖^2` equals `∑' j, sortedCoeffSeq b f (m + j)^2`,
and `P_m f` minimizes `‖f - g‖` over every `m`-sparse combination `g = ∑ l ∈ S, c_l b_l`
with `S.card ≤ m`. -/
theorem norm_sub_bestNonlinearApprox_eq_and_optimal {ι : Type u} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) (f : E) :
    ‖f - bestNonlinearApprox b m f‖ =
        Real.sqrt (∑' j : ℕ, sortedCoeffSeq b f (m + j) ^ 2) ∧
      ∀ (S : Finset ι) (_ : S.card ≤ m) (c : ι → ℝ),
        ‖f - bestNonlinearApprox b m f‖ ≤ ‖f - ∑ l ∈ S, c l • b l‖ := by
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let vals : Fin n → ℝ := fun r ↦ |⟪f, b (e.symm r)⟫_ℝ|
  let perm := Tuple.sort vals
  have hbij_idx :
      Function.Bijective (fun j : Fin n ↦ e.symm (perm ⟨n - 1 - j.1, by omega⟩)) := by
    let rev : Fin n ≃ Fin n :=
      { toFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
        invFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    exact e.symm.bijective.comp (perm.bijective.comp rev.bijective)
  have hnorm_diff : ∀ (S : Finset ι) (c : ι → ℝ),
      ‖f - ∑ l ∈ S, c l • b l‖ ^ 2 =
        ∑ l ∈ S, (⟪b l, f⟫_ℝ - c l) ^ 2 + ∑ l ∈ Sᶜ, ⟪b l, f⟫_ℝ ^ 2 := by
    intro S c
    have hexp : f - ∑ l ∈ S, c l • b l =
        ∑ l : ι, (⟪b l, f⟫_ℝ - if l ∈ S then c l else 0) • b l := by
      have hf : f = ∑ l : ι, ⟪b l, f⟫_ℝ • b l := (b.sum_repr' f).symm
      have hS_sum : ∑ l ∈ S, c l • b l = ∑ l : ι, (if l ∈ S then c l else 0) • b l := by
        calc ∑ l ∈ S, c l • b l
            = ∑ l ∈ Finset.univ.filter (· ∈ S), c l • b l := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ l : ι, if l ∈ S then c l • b l else 0 := Finset.sum_filter _ _
          _ = ∑ l : ι, (if l ∈ S then c l else 0) • b l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              split_ifs <;> simp
      calc f - ∑ l ∈ S, c l • b l
          = (∑ l : ι, ⟪b l, f⟫_ℝ • b l) -
              ∑ l : ι, (if l ∈ S then c l else 0) • b l := by rw [← hf, hS_sum]
        _ = ∑ l : ι, (⟪b l, f⟫_ℝ - if l ∈ S then c l else 0) • b l := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ (sub_smul _ _ _).symm
    have hsq : ‖∑ l : ι, (⟪b l, f⟫_ℝ - if l ∈ S then c l else 0) • b l‖ ^ 2 =
        ∑ l : ι, (⟪b l, f⟫_ℝ - if l ∈ S then c l else 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single l]
      · rw [real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, b.orthonormal.1 l, one_pow, mul_one, sq]
      · intro l' _ hne
        rw [real_inner_smul_left, real_inner_smul_right,
          b.orthonormal.2 hne.symm, mul_zero, mul_zero]
      · simp
    rw [hexp, hsq]
    have hsplit := Finset.sum_add_sum_compl S
      (fun l ↦ (⟪b l, f⟫_ℝ - if l ∈ S then c l else 0) ^ 2)
    rw [← hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ by simp [hl]
    · refine Finset.sum_congr rfl fun l hl ↦ by simp [Finset.mem_compl.mp hl]
  have hres_sq : ‖f - bestNonlinearApprox b m f‖ ^ 2 =
      ∑ l ∈ (topCoeffSupport b m f)ᶜ, ⟪b l, f⟫_ℝ ^ 2 := by
    rw [bestNonlinearApprox, hnorm_diff]
    simp
  have htail_eq : ∑' j : ℕ, sortedCoeffSeq b f (m + j) ^ 2 =
      ∑ l ∈ (topCoeffSupport b m f)ᶜ, ⟪b l, f⟫_ℝ ^ 2 := by
    have hzero : ∀ j ∉ Finset.range (n - min m n), sortedCoeffSeq b f (m + j) ^ 2 = 0 := by
      intro j hj
      have hj_ge : ¬ m + j < n := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      have hval : sortedCoeffSeq b f (m + j) = 0 := by
        unfold sortedCoeffSeq; rw [dite_eq_right_of_eq_false (eq_false hj_ge)]
      rw [hval, zero_pow two_ne_zero]
    rw [tsum_eq_sum hzero]
    have htot : ∑ l : ι, ⟪b l, f⟫_ℝ ^ 2 =
        ∑ j ∈ Finset.range n, sortedCoeffSeq b f j ^ 2 := by
      have hss := (summable_sortedCoeffSeq_rpow b f zero_lt_two).2
      have hzero' : ∀ j ∉ Finset.range n, sortedCoeffSeq b f j ^ (2 : ℝ) = 0 := by
        intro j hj
        have hj_ge : ¬ j < n := by simpa [Finset.mem_range] using hj
        have hval : sortedCoeffSeq b f j = 0 := by
          unfold sortedCoeffSeq; rw [dite_eq_right_of_eq_false (eq_false hj_ge)]
        rw [hval, Real.zero_rpow two_ne_zero]
      rw [tsum_eq_sum hzero'] at hss
      have hleft : ∑ l : ι, ⟪b l, f⟫_ℝ ^ 2 = ∑ l : ι, |⟪f, b l⟫_ℝ| ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Real.rpow_two, sq_abs, real_inner_comm]
      have hright : ∑ j ∈ Finset.range n, sortedCoeffSeq b f j ^ (2 : ℝ) =
          ∑ j ∈ Finset.range n, sortedCoeffSeq b f j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.rpow_two]
      linarith
    have hsplit_nat : ∑ j ∈ Finset.range n, sortedCoeffSeq b f j ^ 2 =
        ∑ j ∈ Finset.range (min m n), sortedCoeffSeq b f j ^ 2 +
          ∑ j ∈ Finset.range (n - min m n), sortedCoeffSeq b f (m + j) ^ 2 := by
      by_cases hm : m ≤ n
      · rw [min_eq_left hm]
        have heq_sum := Finset.sum_range_add (fun j ↦ sortedCoeffSeq b f j ^ 2) m (n - m)
        rw [Nat.add_sub_of_le hm] at heq_sum
        exact heq_sum
      · have hle : n ≤ m := Nat.le_of_not_le hm
        rw [min_eq_right hle, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
    have hhead : ∑ l ∈ topCoeffSupport b m f, ⟪b l, f⟫_ℝ ^ 2 =
        ∑ j ∈ Finset.range (min m n), sortedCoeffSeq b f j ^ 2 := by
      unfold topCoeffSupport
      rw [Finset.sum_image]
      · rw [← Finset.sum_coe_sort (Finset.range (min m n))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < n := by have := Finset.mem_range.mp j.2; omega
        have hval : sortedCoeffSeq b f j = vals (perm ⟨n - 1 - j.1, by omega⟩) := by
          unfold sortedCoeffSeq; rw [dite_eq_left_of_eq_true (eq_true hj)]
        rw [hval]
        dsimp only [vals, perm, e]
        rw [sq_abs, real_inner_comm]
      · intro x _ y _ hxy
        exact Subtype.ext (by
          have hinj' : Function.Injective (fun r : Fin n ↦ e.symm (perm r)) :=
            e.symm.injective.comp perm.injective
          have heq := hinj' hxy
          have hx := Finset.mem_range.mp x.2
          have hy := Finset.mem_range.mp y.2
          simp only [Fin.ext_iff] at heq
          omega)
    have hcompl := Finset.sum_add_sum_compl (topCoeffSupport b m f) (fun l ↦ ⟪b l, f⟫_ℝ ^ 2)
    linarith
  have h1 : ‖f - bestNonlinearApprox b m f‖ =
      Real.sqrt (∑' j : ℕ, sortedCoeffSeq b f (m + j) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hres_sq, htail_eq]
  refine ⟨h1, fun S hS c ↦ ?_⟩
  have hsq : ‖f - bestNonlinearApprox b m f‖ ^ 2 ≤ ‖f - ∑ l ∈ S, c l • b l‖ ^ 2 := by
    rw [hres_sq, hnorm_diff S c]
    have hge_compl : ∑ l ∈ (topCoeffSupport b m f)ᶜ, ⟪b l, f⟫_ℝ ^ 2 ≤
        ∑ l ∈ Sᶜ, ⟪b l, f⟫_ℝ ^ 2 := by
      have htot_top := Finset.sum_add_sum_compl (topCoeffSupport b m f) (fun l ↦ ⟪b l, f⟫_ℝ ^ 2)
      have htot_S := Finset.sum_add_sum_compl S (fun l ↦ ⟪b l, f⟫_ℝ ^ 2)
      suffices h : ∑ l ∈ S, ⟪b l, f⟫_ℝ ^ 2 ≤ ∑ l ∈ topCoeffSupport b m f, ⟪b l, f⟫_ℝ ^ 2 by
        linarith
      have hsub_sdiff : (S \ topCoeffSupport b m f).card ≤ (topCoeffSupport b m f \ S).card := by
        have htop_card : (topCoeffSupport b m f).card = min m n := by
          unfold topCoeffSupport
          rw [Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · intro x y hxy
            have hx := Finset.mem_range.mp x.2
            have hy := Finset.mem_range.mp y.2
            have h1 := e.symm.injective hxy
            have h2 := perm.injective h1
            simp only [Fin.ext_iff] at h2
            exact Subtype.ext (by omega)
        have hle_Scard : S.card ≤ (topCoeffSupport b m f).card := by
          rw [htop_card]
          exact le_min hS (by simpa [n] using Finset.card_le_univ S)
        have hd1 := Finset.card_sdiff_add_card_inter S (topCoeffSupport b m f)
        have hd2 := Finset.card_sdiff_add_card_inter (topCoeffSupport b m f) S
        rw [Finset.inter_comm] at hd2
        omega
      have hmono_rank : ∀ x ∈ topCoeffSupport b m f \ S, ∀ y ∈ S \ topCoeffSupport b m f,
          ⟪b y, f⟫_ℝ ^ 2 ≤ ⟪b x, f⟫_ℝ ^ 2 := by
        intro x hx y hy
        rw [Finset.mem_sdiff] at hx hy
        unfold topCoeffSupport at hx hy
        obtain ⟨jx, _, hxj⟩ := Finset.mem_image.mp hx.1
        obtain ⟨jx', hjx'⟩ := hbij_idx.2 x
        obtain ⟨jy', hjy'⟩ := hbij_idx.2 y
        have hjx'_lt : (jx' : ℕ) < min m n := by
          have hj1 := Finset.mem_range.mp jx.2
          have heq : jx' = ⟨jx.1, by omega⟩ := hbij_idx.1 (hjx'.trans hxj.symm)
          rw [heq]; exact hj1
        have hjy'_ge : min m n ≤ (jy' : ℕ) := by
          by_contra hlt
          push Not at hlt
          apply hy.2
          rw [Finset.mem_image]
          exact ⟨⟨jy'.1, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, hjy'⟩
        have hval_le : vals (perm ⟨n - 1 - jy'.1, by omega⟩) ≤
            vals (perm ⟨n - 1 - jx'.1, by omega⟩) := by
          exact Tuple.monotone_sort vals (by
            change n - 1 - jy'.1 ≤ n - 1 - jx'.1
            omega)
        have hx_val : |⟪f, b x⟫_ℝ| = vals (perm ⟨n - 1 - jx'.1, by omega⟩) := by
          rw [← hjx']
        have hy_val : |⟪f, b y⟫_ℝ| = vals (perm ⟨n - 1 - jy'.1, by omega⟩) := by
          rw [← hjy']
        have hcommy : ⟪b y, f⟫_ℝ = ⟪f, b y⟫_ℝ := real_inner_comm f (b y)
        have hcommx : ⟪b x, f⟫_ℝ = ⟪f, b x⟫_ℝ := real_inner_comm f (b x)
        rw [hcommy, hcommx, ← sq_abs ⟪f, b y⟫_ℝ, ← sq_abs ⟪f, b x⟫_ℝ, hx_val, hy_val]
        have hnn_jy : 0 ≤ vals (perm ⟨n - 1 - jy'.1, by omega⟩) := abs_nonneg _
        have hnn_jx : 0 ≤ vals (perm ⟨n - 1 - jx'.1, by omega⟩) := abs_nonneg _
        exact sq_le_sq' (by linarith) hval_le
      have hsplit_sdiff_inter : ∀ A B : Finset ι,
          ∑ l ∈ A, ⟪b l, f⟫_ℝ ^ 2 =
            ∑ l ∈ A \ B, ⟪b l, f⟫_ℝ ^ 2 + ∑ l ∈ A ∩ B, ⟪b l, f⟫_ℝ ^ 2 := by
        intro A B
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
      have hsplitS := hsplit_sdiff_inter S (topCoeffSupport b m f)
      have hsplitT := hsplit_sdiff_inter (topCoeffSupport b m f) S
      rw [hsplitS, hsplitT, Finset.inter_comm S (topCoeffSupport b m f)]
      suffices hs : ∑ l ∈ S \ topCoeffSupport b m f, ⟪b l, f⟫_ℝ ^ 2 ≤
          ∑ l ∈ topCoeffSupport b m f \ S, ⟪b l, f⟫_ℝ ^ 2 by linarith
      by_cases hne : (S \ topCoeffSupport b m f).Nonempty
      · have hneT : (topCoeffSupport b m f \ S).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hne) hsub_sdiff)
        obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image _ (fun y ↦ ⟪b y, f⟫_ℝ ^ 2) hne
        obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ (fun x ↦ ⟪b x, f⟫_ℝ ^ 2) hneT
        have hmid : ⟪b y₀, f⟫_ℝ ^ 2 ≤ ⟪b x₀, f⟫_ℝ ^ 2 := hmono_rank x₀ hx₀ y₀ hy₀
        calc ∑ l ∈ S \ topCoeffSupport b m f, ⟪b l, f⟫_ℝ ^ 2
            ≤ ∑ _l ∈ S \ topCoeffSupport b m f, ⟪b y₀, f⟫_ℝ ^ 2 := Finset.sum_le_sum hmax
          _ = ((S \ topCoeffSupport b m f).card : ℝ) * ⟪b y₀, f⟫_ℝ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((topCoeffSupport b m f \ S).card : ℝ) * ⟪b x₀, f⟫_ℝ ^ 2 := by
              refine mul_le_mul (Nat.cast_le.mpr hsub_sdiff) hmid (sq_nonneg _) (Nat.cast_nonneg _)
          _ = ∑ _l ∈ topCoeffSupport b m f \ S, ⟪b x₀, f⟫_ℝ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ l ∈ topCoeffSupport b m f \ S, ⟪b l, f⟫_ℝ ^ 2 := Finset.sum_le_sum hmin
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum1_nn : 0 ≤ ∑ l ∈ S, (⟪b l, f⟫_ℝ - c l) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  nlinarith [norm_nonneg (f - bestNonlinearApprox b m f), norm_nonneg (f - ∑ l ∈ S, c l • b l)]

/-- Best nonlinear `m`-term approximation error `‖f - P_m f‖₂` in an orthonormal basis `b`
(`main.tex:899-902`). -/
def bestNonlinearApproxError {ι : Type u} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) (f : E) : ℝ :=
  ‖f - bestNonlinearApprox b m f‖

/-- The `ρ`-norm `|f|_ρ = (∑ l, |⟨f, b_l⟩|^ρ)^(1 / ρ)` (`main.tex:903`). -/
def basisRpowNorm {ι : Type u} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) (ρ : ℝ) (f : E) : ℝ :=
  (∑ l : ι, |⟪f, b l⟫_ℝ| ^ ρ) ^ ((1 : ℝ) / ρ)

/-- **Theorem 4** (Approximation Power of Multiscale Bases, `main.tex:896-907`):
Let `{φ_l}_{l=0}^{n-1}` be a fixed orthonormal basis `b` and let `0 < ρ < 2` and `1 ≤ m`.
Then `‖f - P_m f‖₂ ≤ |f|_ρ / m^β`, where `P_m f = bestNonlinearApprox b m f` is the optimal
`m`-term approximation in `b`, `β = 1/ρ - 1/2`, and
`|f|_ρ = (∑ l, |⟨f, b_l⟩|^ρ)^(1/ρ)`. Proved unconditionally via Stechkin's inequality. -/
theorem approximation_power_multiscale_basis {ι : Type u} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 2)
    (f : E) {m : ℕ} (hm : 1 ≤ m) :
    bestNonlinearApproxError b m f ≤
      basisRpowNorm b ρ f / (m : ℝ) ^ ((1 : ℝ) / ρ - (1 : ℝ) / 2) := by
  classical
  have hsum := summable_sortedCoeffSeq_rpow b f hρ0
  set a : ℕ → ℝ := sortedCoeffSeq b f
  have ha_anti : Antitone a := sortedCoeffSeq_antitone b f
  have ha_nn : ∀ j, 0 ≤ a j := sortedCoeffSeq_nonneg b f
  set S : ℝ := ∑ l : ι, |⟪f, b l⟫_ℝ| ^ ρ
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2subρ_pos : 0 < 2 - ρ := sub_pos.mpr hρ2
  have hexp_nn : 0 ≤ (2 - ρ) / ρ := div_nonneg h2subρ_pos.le hρ0.le
  have hm_am : (m : ℝ) * a m ^ ρ ≤ S := by
    calc (m : ℝ) * a m ^ ρ
        = ∑ _j ∈ Finset.range m, a m ^ ρ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, a j ^ ρ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact Real.rpow_le_rpow (ha_nn m) (ha_anti (Finset.mem_range.mp hj).le) hρ0.le
      _ ≤ ∑' j : ℕ, a j ^ ρ :=
          Summable.sum_le_tsum (Finset.range m) (fun j _ ↦ Real.rpow_nonneg (ha_nn j) ρ) hsum.1
      _ = S := hsum.2
  have ham_le : a m ^ ρ ≤ S / (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by linarith)
  have ham_rpow : a m ^ (2 - ρ) ≤ (S / (m : ℝ)) ^ ((2 - ρ) / ρ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (ha_nn m) ρ) ham_le hexp_nn
    rw [← Real.rpow_mul (ha_nn m), mul_div_cancel₀ _ hρ0.ne'] at hpow
    exact hpow
  have htail_pt : ∀ j : ℕ, a (m + j) ^ 2 ≤ (S / (m : ℝ)) ^ ((2 - ρ) / ρ) * a (m + j) ^ ρ := by
    intro j
    have hj_rpow : a (m + j) ^ (2 - ρ) ≤ (S / (m : ℝ)) ^ ((2 - ρ) / ρ) :=
      (Real.rpow_le_rpow (ha_nn (m + j)) (ha_anti (Nat.le_add_right m j)) h2subρ_pos.le).trans
        ham_rpow
    have hsplit : a (m + j) ^ 2 = a (m + j) ^ (2 - ρ) * a (m + j) ^ ρ := by
      rcases (ha_nn (m + j)).eq_or_lt with h0 | hpos
      · rw [← h0, zero_pow two_ne_zero, Real.zero_rpow h2subρ_pos.ne', zero_mul]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_two]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hj_rpow (Real.rpow_nonneg (ha_nn (m + j)) ρ)
  have hsummable_tail_rpow : Summable (fun j : ℕ ↦ a (m + j) ^ ρ) :=
    hsum.1.comp_injective (fun _ _ ↦ Nat.add_left_cancel)
  have hsummable_tail_sq : Summable (fun j : ℕ ↦ a (m + j) ^ 2) := by
    have h2 : Summable (fun j : ℕ ↦ a j ^ (2 : ℝ)) :=
      (summable_sortedCoeffSeq_rpow b f zero_lt_two).1
    have h2' : Summable (fun j : ℕ ↦ a j ^ 2) := by
      simpa only [Real.rpow_two] using h2
    exact h2'.comp_injective (fun _ _ ↦ Nat.add_left_cancel)
  have htail_sum : ∑' j : ℕ, a (m + j) ^ 2 ≤
      (S / (m : ℝ)) ^ ((2 - ρ) / ρ) * ∑' j : ℕ, a (m + j) ^ ρ := by
    calc ∑' j : ℕ, a (m + j) ^ 2
        ≤ ∑' j : ℕ, (S / (m : ℝ)) ^ ((2 - ρ) / ρ) * a (m + j) ^ ρ :=
          hsummable_tail_sq.tsum_le_tsum htail_pt (hsummable_tail_rpow.mul_left _)
      _ = (S / (m : ℝ)) ^ ((2 - ρ) / ρ) * ∑' j : ℕ, a (m + j) ^ ρ :=
          tsum_mul_left
  have htail_rpow_le : ∑' j : ℕ, a (m + j) ^ ρ ≤ S := by
    calc ∑' j : ℕ, a (m + j) ^ ρ
        ≤ ∑' j : ℕ, a j ^ ρ :=
          hsummable_tail_rpow.tsum_le_tsum
            (fun j ↦ Real.rpow_le_rpow (ha_nn (m + j)) (ha_anti (Nat.le_add_left j m)) hρ0.le)
            hsum.1
      _ = S := hsum.2
  have hstech_nat : ∑' j : ℕ, sortedCoeffSeq b f (m + j) ^ 2 ≤
      S ^ ((2 : ℝ) / ρ) * (m : ℝ) ^ (-((2 : ℝ) / ρ) + 1) := by
    calc ∑' j : ℕ, a (m + j) ^ 2
        ≤ (S / (m : ℝ)) ^ ((2 - ρ) / ρ) * ∑' j : ℕ, a (m + j) ^ ρ := htail_sum
      _ ≤ (S / (m : ℝ)) ^ ((2 - ρ) / ρ) * S :=
          mul_le_mul_of_nonneg_left htail_rpow_le
            (Real.rpow_nonneg (div_nonneg hS_nonneg hm_pos.le) _)
      _ = S ^ ((2 : ℝ) / ρ) * (m : ℝ) ^ (-((2 : ℝ) / ρ) + 1) := by
          rw [Real.div_rpow hS_nonneg hm_pos.le, div_mul_eq_mul_div, div_eq_mul_inv]
          have hS_pow : S ^ ((2 - ρ) / ρ) * S = S ^ ((2 : ℝ) / ρ) := by
            rcases hS_nonneg.eq_or_lt with hS0 | hSpos
            · rw [← hS0, mul_zero, Real.zero_rpow (div_pos two_pos hρ0).ne']
            · conv_lhs => rhs; rw [← Real.rpow_one S]
              rw [← Real.rpow_add hSpos]
              congr 1
              field_simp [hρ0.ne']
              ring
          have hm_pow : ((m : ℝ) ^ ((2 - ρ) / ρ))⁻¹ = (m : ℝ) ^ (-((2 : ℝ) / ρ) + 1) := by
            rw [← Real.rpow_neg hm_pos.le]
            congr 1
            field_simp [hρ0.ne']
            ring
          rw [hS_pow, hm_pow]
  have hsq : Real.sqrt (∑' j : ℕ, sortedCoeffSeq b f (m + j) ^ 2) ≤
      Real.sqrt (S ^ ((2 : ℝ) / ρ) * (m : ℝ) ^ (-((2 : ℝ) / ρ) + 1)) :=
    Real.sqrt_le_sqrt hstech_nat
  have hrhs : Real.sqrt (S ^ ((2 : ℝ) / ρ) * (m : ℝ) ^ (-((2 : ℝ) / ρ) + 1)) =
      basisRpowNorm b ρ f / (m : ℝ) ^ ((1 : ℝ) / ρ - (1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hS_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hS_nonneg, ← Real.rpow_mul hm_pos.le, basisRpowNorm]
    have h1 : (2 : ℝ) / ρ * (1 / 2) = 1 / ρ := by ring
    have h2 : (-((2 : ℝ) / ρ) + 1) * (1 / 2) = -((1 : ℝ) / ρ - 1 / 2) := by ring
    rw [h1, h2, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    simp [S, div_eq_mul_inv]
  rw [bestNonlinearApproxError, (norm_sub_bestNonlinearApprox_eq_and_optimal b m f).1]
  exact hsq.trans_eq hrhs

end ApproximationPower

end Papers.arxiv_2311_10270
