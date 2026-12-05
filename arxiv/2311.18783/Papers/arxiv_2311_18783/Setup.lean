module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall Bootland, Victorita Dolean, Frédéric
   Nataf, Pierre-Henri Tournier, "A Robust and Adaptive GenEO-Type Domain Decomposition
   Preconditioner for $$\textbf{H}(\textbf{curl})$$ Problems in Three-Dimensional General
   Topologies", arXiv:2311.18783, https://arxiv.org/abs/2311.18783, DOI:
   https://doi.org/10.1007/s10915-025-03061-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.FictitiousSpace
public import PaperLib.NumericalAnalysis.LinearAlgebra.PencilThreshold

/-!
# Domain Decomposition Setup, Near-Kernel Spaces, and Local Orthogonal Complements

Discrete positive Maxwell system matrices, overlapping domain decomposition operators, algebraic
partitions of unity, interaction and intersection multiplicity bounds, one-level and two-level
additive Schwarz preconditioner inverses, split near-kernel (SNK) coarse spaces, and local
`Bᵢ`-orthogonal complements and projected Riesz inverses for `arXiv:2311.18783`.

## Main declarations

- **Discrete positive Maxwell & saddle-point system matrices**:
  `discretePositiveMaxwellMatrix`, `posDef_discretePositiveMaxwellMatrix`,
  `maxwellSaddlePointMatrix`, `isSymm_maxwellSaddlePointMatrix`,
  `maxwellBlockPrecondMatrix`, `posDef_maxwellBlockPrecondMatrix`.
- **Overlapping domain decomposition & algebraic partition of unity**:
  `subsetRestrictionMatrix`, `subsetRestrictionMatrix_mul_transpose`,
  `surjective_subsetRestrictionMatrix_mulVec`, `localDirichletMatrix`,
  `posDef_localDirichletMatrix`, `posDef_subsetRestriction_localDirichlet`,
  `IsAlgebraicPartitionOfUnity`, `sum_transpose_mul_diag_mul_mulVec`,
  `ddInteractionMultiplicity`, `one_le_ddInteractionMultiplicity`,
  `lemma_k0_quadratic_bound`, `subdomainIntersectionMultiplicity`,
  `lemma_k1_neumann_sum_bound`.
- **One-level & two-level additive Schwarz operators**:
  `oneLevelASInv`, `coarseGalerkinMatrix`, `posDef_coarseGalerkinMatrix`,
  `coarseOrthProj`, `coarseOrthProj_eq_bilinOrthProj`, `coarseOrthProj_mulVec_mem`,
  `one_sub_coarseOrthProj_mulVec_of_mem`, `coarseOrthProj_pythagorean`,
  `coarseOrthProj_energy_le`, `one_sub_coarseOrthProj_energy_le`, `twoLevelASInv`.
- **Split near-kernel coarse space & local `Bᵢ`-orthogonal complements**:
  `localNearKernel`, `splitNearKernelSpace`, `le_splitNearKernelSpace`,
  `transpose_mul_diag_mul_mem_splitNearKernelSpace`, `localBilinOrthogonal`,
  `localOrthProj`, `localRestrictedRiesz`, `localProjectedInv`,
  `localRestrictedRiesz_localProjectedInv`.

## Source correspondence

- `paper_arxiv.tex` (`arXiv:2311.18783`):
  - Section 1 (`\label{sec:motivation}`, `\eqref{eq:MaxwellSaddlePoint}`,
    `\eqref{eq:MaxwellBlockPrec}`, `\eqref{eq:discretemaxwell}`):
    `discretePositiveMaxwellMatrix`, `posDef_discretePositiveMaxwellMatrix`,
    `maxwellSaddlePointMatrix`, `isSymm_maxwellSaddlePointMatrix`,
    `maxwellBlockPrecondMatrix`, `posDef_maxwellBlockPrecondMatrix`.
  - Section 2 (`\label{sec:domain_decomposition_preliminaries}`, `\eqref{eq:PoU}`,
    `\eqref{eq:k0}`, `\eqref{eq:AS}`, `\eqref{eq:AS2}`):
    `subsetRestrictionMatrix`, `localDirichletMatrix`, `posDef_localDirichletMatrix`,
    `IsAlgebraicPartitionOfUnity`, `ddInteractionMultiplicity`,
    `one_le_ddInteractionMultiplicity`, `lemma_k0_quadratic_bound`,
    `subdomainIntersectionMultiplicity`, `lemma_k1_neumann_sum_bound`,
    `oneLevelASInv`, `coarseGalerkinMatrix`, `coarseOrthProj`,
    `coarseOrthProj_eq_bilinOrthProj`, `twoLevelASInv`.
  - `\label{def:near-kernelCS}`: `localNearKernel`, `splitNearKernelSpace`,
    `le_splitNearKernelSpace`.
  - `\label{def:OrthPandCs}`, `\eqref{eq:Giortho}`, `\eqref{eq:inverseBw}`,
    `\eqref{eq:inverseBwShow}`: `localBilinOrthogonal`, `localOrthProj`,
    `localRestrictedRiesz`, `localProjectedInv`, `localRestrictedRiesz_localProjectedInv`.

## Formalization Notes

- In `\label{Lemma_k0}` (line 220 of `paper_arxiv.tex`), the printed filter condition writes
  `Q_j A Q_i^T ≠ 0` for rectangular matrices `Q_i ∈ ℝ^{n × n_i}`; the dimensionally valid
  product matching `\eqref{eq:k0}` (with `Q_i = R_i^T`) and Lemma 7.9 of Dolean, Jolivet, and
  Nataf (2015) is `Q_j^T A Q_i ≠ 0`, formalized in `lemma_k0_quadratic_bound` (with a `2 × 2`
  counterexample to the transposed expression documented in `README.md#formalization-notes`).
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2311_18783

/-! ### 1. Discrete Positive Maxwell and Low-Frequency Saddle-Point Matrices -/

section DiscreteMaxwell

/-- The discrete positive Maxwell system matrix `A = K + γ • M` (`\eqref{eq:discretemaxwell}`,
`\eqref{eq:MaxwellBlockPrec}`), combining the curl--curl stiffness matrix `K` with `γ > 0` times
the weighted mass matrix `M`. -/
@[expose] def discretePositiveMaxwellMatrix {n : Type*} (K M : Matrix n n ℝ) (γ : ℝ) :
    Matrix n n ℝ :=
  K + γ • M

theorem discretePositiveMaxwellMatrix_def {n : Type*} (K M : Matrix n n ℝ) (γ : ℝ) :
    discretePositiveMaxwellMatrix K M γ = K + γ • M :=
  rfl

/-- When the curl--curl stiffness matrix `K` is symmetric positive semidefinite, the mass matrix
`M` is symmetric positive definite, and `γ > 0`, the discrete positive Maxwell matrix `K + γ • M`
is symmetric positive definite. -/
theorem posDef_discretePositiveMaxwellMatrix {n : Type*} {K M : Matrix n n ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    (discretePositiveMaxwellMatrix K M γ).PosDef := by
  rw [discretePositiveMaxwellMatrix_def]
  refine ⟨hK.1.add (hM.smul hγ).1, fun x hx ↦ ?_⟩
  have hsum :
      x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * (K + γ • M) i j * xj) =
        x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * K i j * xj) +
        x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * (γ • M) i j * xj) := by
    simp only [Matrix.add_apply, mul_add, add_mul]
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [← Finsupp.sum_add]
  rw [hsum]
  linarith [hK.2 x, (hM.smul hγ).2 hx]

/-- The symmetric indefinite saddle-point matrix `\mathcal{K}` (`\eqref{eq:MaxwellSaddlePoint}`)
for the mixed low-frequency Maxwell formulation. -/
@[expose] def maxwellSaddlePointMatrix {n m : Type*} (K M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (ω : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (K - ω ^ 2 • M) Bᵀ B 0

theorem maxwellSaddlePointMatrix_def {n m : Type*} (K M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (ω : ℝ) :
    maxwellSaddlePointMatrix K M B ω = Matrix.fromBlocks (K - ω ^ 2 • M) Bᵀ B 0 :=
  rfl

/-- Symmetry of the low-frequency Maxwell saddle-point matrix `\mathcal{K}` whenever `K` and `M`
are symmetric. -/
theorem isSymm_maxwellSaddlePointMatrix {n m : Type*} {K M : Matrix n n ℝ} (hK : K.IsSymm)
    (hM : M.IsSymm) (B : Matrix m n ℝ) (ω : ℝ) :
    (maxwellSaddlePointMatrix K M B ω).IsSymm := by
  rw [maxwellSaddlePointMatrix_def]
  refine Matrix.IsSymm.fromBlocks ?_ ?_ (by simp)
  · exact hK.sub (hM.smul _)
  · simp

/-- The block-diagonal preconditioner `\mathcal{P}_{M,L}` (`\eqref{eq:MaxwellBlockPrec}`)
pairing the positive Maxwell operator `K + γ • M` with the scalar Laplace operator `L`. -/
@[expose] def maxwellBlockPrecondMatrix {n m : Type*} (K M : Matrix n n ℝ) (L : Matrix m m ℝ)
    (γ : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (discretePositiveMaxwellMatrix K M γ) 0 0 L

theorem maxwellBlockPrecondMatrix_def {n m : Type*} (K M : Matrix n n ℝ) (L : Matrix m m ℝ)
    (γ : ℝ) :
    maxwellBlockPrecondMatrix K M L γ =
      Matrix.fromBlocks (discretePositiveMaxwellMatrix K M γ) 0 0 L :=
  rfl

/-- Positive definiteness of the block preconditioner `\mathcal{P}_{M,L}` when `K` is positive
semidefinite, `M` and `L` are positive definite, and `γ > 0`. -/
theorem posDef_maxwellBlockPrecondMatrix {n m : Type*} {K M : Matrix n n ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {L : Matrix m m ℝ} (hL : L.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    (maxwellBlockPrecondMatrix K M L γ).PosDef := by
  classical
  have hA := posDef_discretePositiveMaxwellMatrix hK hM hγ
  rw [maxwellBlockPrecondMatrix_def]
  refine ⟨Matrix.IsHermitian.fromBlocks hA.1 (by simp) hL.1, fun x hx ↦ ?_⟩
  have hsplit :
      x.sum (fun i xi ↦ x.sum fun j xj ↦
        star xi * Matrix.fromBlocks (discretePositiveMaxwellMatrix K M γ) 0 0 L i j * xj) =
        (x.comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun i xi ↦
          (x.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun j xj ↦
            star xi * discretePositiveMaxwellMatrix K M γ i j * xj) +
        (x.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun i xi ↦
          (x.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun j xj ↦
            star xi * L i j * xj) := by
    let S₁ : Finset n := x.support.preimage Sum.inl Sum.inl_injective.injOn
    let S₂ : Finset m := x.support.preimage Sum.inr Sum.inr_injective.injOn
    have hsupp : x.support ⊆ S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro z hz
      rcases z with i | j
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hz, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr hz, rfl⟩)
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨j, _, h⟩
      cases h
    have hcomap_l : (x.comapDomain Sum.inl Sum.inl_injective.injOn).support = S₁ := by
      ext i; simp [S₁]
    have hcomap_r : (x.comapDomain Sum.inr Sum.inr_injective.injOn).support = S₂ := by
      ext j; simp [S₂]
    have houter :
        x.sum (fun i xi ↦ x.sum fun j xj ↦
          star xi * Matrix.fromBlocks (discretePositiveMaxwellMatrix K M γ) 0 0 L i j * xj) =
        ∑ z ∈ S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩,
          ∑ w ∈ S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩,
            star (x z) * Matrix.fromBlocks (discretePositiveMaxwellMatrix K M γ) 0 0 L z w *
              x w := by
      rw [Finsupp.sum_of_support_subset x hsupp _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finsupp.sum_of_support_subset x hsupp _ (fun _ _ ↦ by simp)]
    rw [houter, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp_rw [Finset.sum_union hdisj, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finsupp.sum, Finsupp.sum, hcomap_l, hcomap_r]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum, hcomap_l]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum, hcomap_r]
      rfl
  rw [hsplit]
  set xl' := x.comapDomain Sum.inl Sum.inl_injective.injOn
  set xr' := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hxl_nonneg := hA.posSemidef.2 xl'
  have hxr_nonneg := hL.posSemidef.2 xr'
  by_cases hxl : xl' = 0
  · have hxr : xr' ≠ 0 := by
      intro hxr0
      apply hx
      ext (i | j)
      · exact DFunLike.congr_fun hxl i
      · exact DFunLike.congr_fun hxr0 j
    linarith [hL.2 hxr]
  · linarith [hA.2 hxl]

end DiscreteMaxwell

/-! ### 2. Overlapping Domain Decomposition, Partitions of Unity, and Multiplicities -/

section DomainDecomposition

/-- The canonical Boolean restriction matrix `Rᵢ ∈ ℝ^{mᵢ × n}` induced by an injective
local-to-global degree-of-freedom map `ιMap : mᵢ ↪ n`. -/
@[expose] def subsetRestrictionMatrix {mᵢ n : Type*} [DecidableEq n] (ιMap : mᵢ ↪ n) :
    Matrix mᵢ n ℝ :=
  Matrix.of fun k j ↦ if ιMap k = j then 1 else 0

@[simp]
theorem subsetRestrictionMatrix_apply {mᵢ n : Type*} [DecidableEq n] (ιMap : mᵢ ↪ n)
    (k : mᵢ) (j : n) :
    subsetRestrictionMatrix ιMap k j = if ιMap k = j then 1 else 0 :=
  rfl

/-- A subset restriction matrix `Rᵢ` satisfies `Rᵢ * Rᵢᵀ = I`. -/
theorem subsetRestrictionMatrix_mul_transpose {mᵢ n : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq mᵢ] (ιMap : mᵢ ↪ n) :
    subsetRestrictionMatrix ιMap * (subsetRestrictionMatrix ιMap)ᵀ = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, subsetRestrictionMatrix_apply]
  have hsum :
      (∑ j : n, (if ιMap k = j then (1 : ℝ) else 0) * (if ιMap l = j then 1 else 0)) =
        if ιMap k = ιMap l then 1 else 0 := by
    rw [Finset.sum_eq_single (ιMap k)]
    · simp only [↓reduceIte, one_mul, eq_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hne : ιMap k ≠ ιMap l := fun h ↦ hkl (ιMap.injective h)
    simp [hkl, hne]

/-- Every subset restriction operator `Rᵢ *ᵥ · : ℝⁿ → ℝ^{mᵢ}` is surjective. -/
theorem surjective_subsetRestrictionMatrix_mulVec {mᵢ n : Type*} [Fintype n]
    [DecidableEq n] (ιMap : mᵢ ↪ n) :
    Function.Surjective (subsetRestrictionMatrix ιMap).mulVecLin := by
  classical
  have : Finite mᵢ := Finite.of_injective ιMap ιMap.injective
  have : Fintype mᵢ := Fintype.ofFinite mᵢ
  intro y
  refine ⟨(subsetRestrictionMatrix ιMap)ᵀ *ᵥ y, ?_⟩
  change subsetRestrictionMatrix ιMap *ᵥ ((subsetRestrictionMatrix ιMap)ᵀ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, subsetRestrictionMatrix_mul_transpose, Matrix.one_mulVec]

/-- The local Dirichlet matrix `Aᵢ = Rᵢ A Rᵢᵀ` (`\eqref{eq:AS}`). -/
@[expose] def localDirichletMatrix {ι n : Type*} {m : ι → Type*} [Fintype n]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (i : ι) : Matrix (m i) (m i) ℝ :=
  R i * A * (R i)ᵀ

theorem localDirichletMatrix_def {ι n : Type*} {m : ι → Type*} [Fintype n]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (i : ι) :
    localDirichletMatrix A R i = R i * A * (R i)ᵀ :=
  rfl

/-- If `A` is symmetric positive definite and `Rᵢ *ᵥ ·` is surjective, then `Aᵢ = Rᵢ A Rᵢᵀ`
is symmetric positive definite. -/
theorem posDef_localDirichletMatrix {ι n : Type*} {m : ι → Type*} [Fintype n] [∀ i, Finite (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {R : ∀ i, Matrix (m i) n ℝ} {i : ι}
    (hR : Function.Surjective (R i).mulVecLin) :
    (localDirichletMatrix A R i).PosDef := by
  have := Fintype.ofFinite (m i)
  have hinj : Function.Injective (R i)ᵀ.mulVec := by
    intro x y hxy
    obtain ⟨u, hu⟩ := hR (x - y)
    have hdot : (x - y) ⬝ᵥ (x - y) = 0 := by
      calc
        (x - y) ⬝ᵥ (x - y) = (R i *ᵥ u) ⬝ᵥ (x - y) := by rw [← hu]; rfl
        _ = u ⬝ᵥ ((R i)ᵀ *ᵥ (x - y)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)
  rw [localDirichletMatrix_def,
    show R i * A * (R i)ᵀ = ((R i)ᵀ)ᴴ * A * (R i)ᵀ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]]
  exact hA.conjTranspose_mul_mul_same hinj

/-- For an injective degree-of-freedom restriction `Rᵢ = subsetRestrictionMatrix ιMap`, the local
Dirichlet matrix `Rᵢ A Rᵢᵀ` is automatically symmetric positive definite whenever `A` is. -/
theorem posDef_subsetRestriction_localDirichlet {ι n : Type*} {m : ι → Type*} [Fintype n]
    [DecidableEq n] [∀ i, Finite (m i)] {A : Matrix n n ℝ} (hA : A.PosDef)
    (ιMap : ∀ i, m i ↪ n) (i : ι) :
    (localDirichletMatrix A (fun j ↦ subsetRestrictionMatrix (ιMap j)) i).PosDef :=
  posDef_localDirichletMatrix hA (surjective_subsetRestrictionMatrix_mulVec (ιMap i))

/-- Algebraic partition of unity (`\eqref{eq:PoU}`): diagonal matrices `Dᵢ ∈ ℝ^{mᵢ × mᵢ}`
satisfying `∑ i, Rᵢᵀ Dᵢ Rᵢ = Iₙ`. -/
@[expose] def IsAlgebraicPartitionOfUnity {ι n : Type*} {m : ι → Type*} [Fintype ι]
    [DecidableEq n] [∀ i, Fintype (m i)]
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ) : Prop :=
  (∀ i a b, a ≠ b → D i a b = 0) ∧ ∑ i, (R i)ᵀ * D i * R i = 1

theorem isAlgebraicPartitionOfUnity_def {ι n : Type*} {m : ι → Type*} [Fintype ι]
    [DecidableEq n] [∀ i, Fintype (m i)]
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ) :
    IsAlgebraicPartitionOfUnity R D ↔
      (∀ i a b, a ≠ b → D i a b = 0) ∧ ∑ i, (R i)ᵀ * D i * R i = 1 :=
  Iff.rfl

/-- Applying an algebraic partition of unity reconstructs every global vector `u ∈ ℝⁿ`. -/
theorem sum_transpose_mul_diag_mul_mulVec {ι n : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [∀ i, Fintype (m i)]
    {R : ∀ i, Matrix (m i) n ℝ} {D : ∀ i, Matrix (m i) (m i) ℝ}
    (hpou : IsAlgebraicPartitionOfUnity R D) (u : n → ℝ) :
    ∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (R i *ᵥ u)) = u := by
  have hsum : (∑ i, (R i)ᵀ * D i * R i) *ᵥ u = u := by
    rw [hpou.2, Matrix.one_mulVec]
  simpa [Matrix.sum_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hsum

/-- Maximum subdomain interaction multiplicity `k₀ = max_i #{j | R_j A R_iᵀ ≠ 0}`
(`\eqref{eq:k0}`). -/
@[expose] noncomputable def ddInteractionMultiplicity {ι n : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) : ℕ :=
  Matrix.interactionMultiplicity A (fun i ↦ (R i)ᵀ)

theorem ddInteractionMultiplicity_def {ι n : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) :
    ddInteractionMultiplicity A R = Matrix.interactionMultiplicity A (fun i ↦ (R i)ᵀ) :=
  rfl

/-- Under an algebraic partition of unity on a nonempty global degree-of-freedom set `n` with
SPD matrix `A`, the interaction multiplicity satisfies `1 ≤ k₀`. -/
theorem one_le_ddInteractionMultiplicity {ι n : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Nonempty n] [∀ i, Fintype (m i)] {A : Matrix n n ℝ} (hA : A.PosDef)
    {R : ∀ i, Matrix (m i) n ℝ} {D : ∀ i, Matrix (m i) (m i) ℝ}
    (hpou : IsAlgebraicPartitionOfUnity R D) :
    1 ≤ ddInteractionMultiplicity A R :=
  Matrix.one_le_interactionMultiplicity_of_partition_of_unity hA hpou.2

/-- **Lemma 7.9 of Dolean, Jolivet, and Nataf**: quadratic sum estimate
for rectangular prolongation matrices `Q_i ∈ ℝ^{n × m_i}` with respect to `A`. -/
theorem lemma_k0_quadratic_bound {ι n : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [∀ i, Fintype (m i)] {A : Matrix n n ℝ}
    (hA : A.PosDef) (Q : ∀ i, Matrix n (m i) ℝ) (U : ∀ i, m i → ℝ) :
    (∑ i, Q i *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, Q i *ᵥ U i) ≤
      (Matrix.interactionMultiplicity A Q : ℝ) * ∑ i, U i ⬝ᵥ (((Q i)ᵀ * A * Q i) *ᵥ U i) :=
  hA.dotProduct_sum_mulVec_le_interactionMultiplicity Q U

/-- Maximum multiplicity `k₁` of subdomain element intersection across a finite element mesh
`\mathcal{T}_h`. -/
noncomputable def subdomainIntersectionMultiplicity {ι Elem : Type*} [Fintype ι]
    [Fintype Elem] (subElems : ι → Finset Elem) : ℕ :=
  Finset.univ.sup fun K : Elem ↦
    (@Finset.filter ι (fun i : ι ↦ K ∈ subElems i) (fun _ ↦ Classical.propDecidable _)
      Finset.univ).card

theorem subdomainIntersectionMultiplicity_def {ι Elem : Type*} [Fintype ι] [Fintype Elem]
    (subElems : ι → Finset Elem) :
    subdomainIntersectionMultiplicity subElems =
      Finset.univ.sup fun K : Elem ↦
        (@Finset.filter ι (fun i : ι ↦ K ∈ subElems i) (fun _ ↦ Classical.propDecidable _)
          Finset.univ).card := by
  rfl

/-- **Lemma 7.13 of Dolean, Jolivet, and Nataf**: when `A` and the local
Neumann matrices `A_i^{\mathrm{Neu}}` are assembled from positive-semidefinite element stiffness
matrices `elemMat K` over subdomain element subsets `subElems i`, the sum of local Neumann
energies is bounded by `k₁ (Uᵀ A U)`. -/
theorem lemma_k1_neumann_sum_bound {ι n Elem : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [Fintype Elem] [∀ i, Fintype (m i)] {A : Matrix n n ℝ}
    {R : ∀ i, Matrix (m i) n ℝ} {ANeu : ∀ i, Matrix (m i) (m i) ℝ}
    {elemMat : Elem → Matrix n n ℝ} (helem : ∀ K, (elemMat K).PosSemidef)
    (hA_asm : A = ∑ K : Elem, elemMat K) (subElems : ι → Finset Elem)
    (hANeu_asm : ∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K) (u : n → ℝ) :
    ∑ i, (R i *ᵥ u) ⬝ᵥ (ANeu i *ᵥ (R i *ᵥ u)) ≤
      (subdomainIntersectionMultiplicity subElems : ℝ) * (u ⬝ᵥ (A *ᵥ u)) := by
  classical
  have hterm : ∀ i : ι, (R i *ᵥ u) ⬝ᵥ (ANeu i *ᵥ (R i *ᵥ u)) =
      ∑ K : Elem, if K ∈ subElems i then u ⬝ᵥ (elemMat K *ᵥ u) else 0 := by
    intro i
    calc
      (R i *ᵥ u) ⬝ᵥ (ANeu i *ᵥ (R i *ᵥ u))
        = u ⬝ᵥ (((R i)ᵀ * ANeu i * R i) *ᵥ u) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = u ⬝ᵥ ((∑ K ∈ subElems i, elemMat K) *ᵥ u) := by rw [hANeu_asm i]
      _ = ∑ K ∈ subElems i, u ⬝ᵥ (elemMat K *ᵥ u) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
      _ = ∑ K : Elem, if K ∈ subElems i then u ⬝ᵥ (elemMat K *ᵥ u) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hterm]
  have hswap :
      (∑ i : ι, ∑ K : Elem, if K ∈ subElems i then u ⬝ᵥ (elemMat K *ᵥ u) else 0) =
        ∑ K : Elem, ((Finset.univ.filter fun i : ι ↦ K ∈ subElems i).card : ℝ) *
          (u ⬝ᵥ (elemMat K *ᵥ u)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, hA_asm, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  have hcard :
      ((Finset.univ.filter fun i : ι ↦ K ∈ subElems i).card : ℝ) ≤
        (subdomainIntersectionMultiplicity subElems : ℝ) := by
    rw [subdomainIntersectionMultiplicity_def]
    refine Nat.cast_le.mpr (le_trans ?_ (Finset.le_sup (f := fun K' : Elem ↦
      (@Finset.filter ι (fun i : ι ↦ K' ∈ subElems i) (fun _ ↦ Classical.propDecidable _)
        Finset.univ).card) (Finset.mem_univ K)))
    exact le_of_eq (congrArg Finset.card
      (Finset.filter_congr_decidable Finset.univ (fun i ↦ K ∈ subElems i)
        (fun _ ↦ Classical.propDecidable _)).symm)
  have hnonneg : 0 ≤ u ⬝ᵥ (elemMat K *ᵥ u) := (helem K).dotProduct_mulVec_nonneg u
  exact mul_le_mul_of_nonneg_right hcard hnonneg

end DomainDecomposition

/-! ### 3. One-Level and Two-Level Additive Schwarz Operators -/

section AdditiveSchwarzOps

/-- The one-level additive Schwarz preconditioner inverse `M_AS⁻¹ = ∑ i, Rᵢᵀ Aᵢ⁻¹ Rᵢ`
(`\eqref{eq:AS}`). -/
@[expose] noncomputable def oneLevelASInv {ι n : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) : Matrix n n ℝ :=
  ∑ i, (R i)ᵀ * (localDirichletMatrix A R i)⁻¹ * R i

theorem oneLevelASInv_def {ι n : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) :
    oneLevelASInv A R = ∑ i, (R i)ᵀ * (localDirichletMatrix A R i)⁻¹ * R i :=
  rfl

/-- The coarse-space Galerkin matrix `E = Zᵀ A Z`. -/
@[expose] def coarseGalerkinMatrix {n n₀ : Type*} [Fintype n]
    (A : Matrix n n ℝ) (Z : Matrix n n₀ ℝ) : Matrix n₀ n₀ ℝ :=
  Zᵀ * A * Z

theorem coarseGalerkinMatrix_def {n n₀ : Type*} [Fintype n]
    (A : Matrix n n ℝ) (Z : Matrix n n₀ ℝ) :
    coarseGalerkinMatrix A Z = Zᵀ * A * Z :=
  rfl

/-- When `A` is symmetric positive definite and `Z` has linearly independent columns, the coarse
Galerkin matrix `E = Zᵀ A Z` is symmetric positive definite. -/
theorem posDef_coarseGalerkinMatrix {n n₀ : Type*} [Fintype n] [Fintype n₀]
    {A : Matrix n n ℝ} (hA : A.PosDef) {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) :
    (coarseGalerkinMatrix A Z).PosDef := by
  have hinj : Function.Injective Z.mulVec := fun x y hxy ↦ hZ_inj hxy
  rw [coarseGalerkinMatrix_def,
    show Zᵀ * A * Z = Zᴴ * A * Z by rw [Matrix.conjTranspose_eq_transpose_of_trivial]]
  exact hA.conjTranspose_mul_mul_same hinj

/-- The `A`-orthogonal coarse-space projector `P₀ = Z E⁻¹ Zᵀ A` (`\eqref{eq:AS2}`). -/
@[expose] noncomputable def coarseOrthProj {n n₀ : Type*} [Fintype n] [Fintype n₀]
    [DecidableEq n₀] (A : Matrix n n ℝ) (Z : Matrix n n₀ ℝ) : Matrix n n ℝ :=
  Z * (coarseGalerkinMatrix A Z)⁻¹ * Zᵀ * A

theorem coarseOrthProj_def {n n₀ : Type*} [Fintype n] [Fintype n₀] [DecidableEq n₀]
    (A : Matrix n n ℝ) (Z : Matrix n n₀ ℝ) :
    coarseOrthProj A Z = Z * (coarseGalerkinMatrix A Z)⁻¹ * Zᵀ * A :=
  rfl

/-- Identification of `P₀ = Z (Zᵀ A Z)⁻¹ Zᵀ A` with the canonical `A`-orthogonal projector
`Matrix.bilinOrthProj hA V₀` whenever `Z` is a basis matrix for `V₀`. -/
theorem coarseOrthProj_eq_bilinOrthProj {n n₀ : Type*} [Fintype n] [DecidableEq n]
    [Fintype n₀] [DecidableEq n₀] {A : Matrix n n ℝ} (hA : A.PosDef)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀) :
    coarseOrthProj A Z = Matrix.bilinOrthProj hA V₀ := by
  rw [coarseOrthProj_def, coarseGalerkinMatrix_def,
    (Matrix.bilinOrthProj_eq_basis_formula hA hZ_inj hZ_range).2]

/-- For every `u ∈ ℝⁿ`, `P₀ u ∈ V₀`. -/
theorem coarseOrthProj_mulVec_mem {n n₀ : Type*} [Fintype n]
    [Fintype n₀] [DecidableEq n₀] {A : Matrix n n ℝ} (hA : A.PosDef)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    (u : n → ℝ) :
    coarseOrthProj A Z *ᵥ u ∈ V₀ := by
  classical
  rw [coarseOrthProj_eq_bilinOrthProj hA hZ_inj hZ_range]
  exact Matrix.bilinOrthProj_mulVec_mem hA V₀ u

/-- Every vector `w ∈ V₀` satisfies `P₀ w = w`, i.e., `(I - P₀) w = 0`. -/
theorem one_sub_coarseOrthProj_mulVec_of_mem {n n₀ : Type*} [Fintype n] [DecidableEq n]
    [Fintype n₀] [DecidableEq n₀] {A : Matrix n n ℝ} (hA : A.PosDef)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    {w : n → ℝ} (hw : w ∈ V₀) :
    (1 - coarseOrthProj A Z) *ᵥ w = 0 := by
  rw [coarseOrthProj_eq_bilinOrthProj hA hZ_inj hZ_range, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.bilinOrthProj_mulVec_of_mem hA hw, sub_self]

/-- `A`-Pythagorean decomposition `‖P₀ x + (I - P₀) y‖_A² = ‖P₀ x‖_A² + ‖(I - P₀) y‖_A²`. -/
theorem coarseOrthProj_pythagorean {n n₀ : Type*} [Fintype n] [DecidableEq n]
    [Fintype n₀] [DecidableEq n₀] {A : Matrix n n ℝ} (hA : A.PosDef)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    (x y : n → ℝ) :
    (coarseOrthProj A Z *ᵥ x + (1 - coarseOrthProj A Z) *ᵥ y) ⬝ᵥ
        (A *ᵥ (coarseOrthProj A Z *ᵥ x + (1 - coarseOrthProj A Z) *ᵥ y)) =
      (coarseOrthProj A Z *ᵥ x) ⬝ᵥ (A *ᵥ (coarseOrthProj A Z *ᵥ x)) +
        ((1 - coarseOrthProj A Z) *ᵥ y) ⬝ᵥ (A *ᵥ ((1 - coarseOrthProj A Z) *ᵥ y)) := by
  rw [coarseOrthProj_eq_bilinOrthProj hA hZ_inj hZ_range]
  set P := Matrix.bilinOrthProj hA V₀
  have hcross' : ((1 - P) *ᵥ y) ⬝ᵥ (A *ᵥ (P *ᵥ x)) = 0 := by
    have hmem : (1 - P) *ᵥ y ∈ Matrix.bilinOrthogonal A V₀ :=
      Matrix.one_sub_bilinOrthProj_mulVec_mem hA V₀ y
    exact (Matrix.mem_bilinOrthogonal_iff.mp hmem) (P *ᵥ x)
      (Matrix.bilinOrthProj_mulVec_mem hA V₀ x)
  have hcross : (P *ᵥ x) ⬝ᵥ (A *ᵥ ((1 - P) *ᵥ y)) = 0 := by
    have hsym : (P *ᵥ x) ⬝ᵥ (A *ᵥ ((1 - P) *ᵥ y)) = ((1 - P) *ᵥ y) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
      rw [hA.isHermitian.isSymm.dotProduct_mulVec_comm]
    rw [hsym, hcross']
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  linarith

/-- `A`-energy contraction `‖P₀ u‖_A² ≤ ‖u‖_A²`. -/
theorem coarseOrthProj_energy_le {n n₀ : Type*} [Fintype n]
    [Fintype n₀] [DecidableEq n₀] {A : Matrix n n ℝ} (hA : A.PosDef)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    (u : n → ℝ) :
    (coarseOrthProj A Z *ᵥ u) ⬝ᵥ (A *ᵥ (coarseOrthProj A Z *ᵥ u)) ≤ u ⬝ᵥ (A *ᵥ u) := by
  classical
  rw [coarseOrthProj_eq_bilinOrthProj hA hZ_inj hZ_range]
  exact Matrix.bilinOrthProj_energy_le hA V₀ u

/-- `A`-energy contraction `‖(I - P₀) u‖_A² ≤ ‖u‖_A²`. -/
theorem one_sub_coarseOrthProj_energy_le {n n₀ : Type*} [Fintype n] [DecidableEq n]
    [Fintype n₀] [DecidableEq n₀] {A : Matrix n n ℝ} (hA : A.PosDef)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    (u : n → ℝ) :
    ((1 - coarseOrthProj A Z) *ᵥ u) ⬝ᵥ (A *ᵥ ((1 - coarseOrthProj A Z) *ᵥ u)) ≤ u ⬝ᵥ (A *ᵥ u) := by
  rw [coarseOrthProj_eq_bilinOrthProj hA hZ_inj hZ_range]
  exact Matrix.one_sub_bilinOrthProj_energy_le hA V₀ u

/-- The symmetric two-level additive Schwarz preconditioner inverse
`M_{AS,2}⁻¹ = Z E⁻¹ Zᵀ + (I - P₀) M_AS⁻¹ (I - P₀ᵀ)` (`\eqref{eq:AS2}`). -/
@[expose] noncomputable def twoLevelASInv {ι n n₀ : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [Fintype n₀] [DecidableEq n₀]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ) : Matrix n n ℝ :=
  Z * (coarseGalerkinMatrix A Z)⁻¹ * Zᵀ +
    (1 - coarseOrthProj A Z) * oneLevelASInv A R * (1 - (coarseOrthProj A Z)ᵀ)

theorem twoLevelASInv_def {ι n n₀ : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [Fintype n₀] [DecidableEq n₀]
    (A : Matrix n n ℝ) (R : ∀ i, Matrix (m i) n ℝ) (Z : Matrix n n₀ ℝ) :
    twoLevelASInv A R Z =
      Z * (coarseGalerkinMatrix A Z)⁻¹ * Zᵀ +
        (1 - coarseOrthProj A Z) * oneLevelASInv A R * (1 - (coarseOrthProj A Z)ᵀ) :=
  rfl

end AdditiveSchwarzOps

/-! ### 4. Split Near-Kernel Coarse Space and Local `Bᵢ`-Orthogonal Complements -/

section SplitNearKernel

/-- The local near-kernel subspace `Gᵢ := Rᵢ G ⊆ ℝ^{mᵢ}`. -/
@[expose] def localNearKernel {ι n : Type*} {m : ι → Type*} [Fintype n]
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι) :
    Submodule ℝ (m i → ℝ) :=
  Submodule.map (R i).mulVecLin G

theorem localNearKernel_def {ι n : Type*} {m : ι → Type*} [Fintype n]
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι) :
    localNearKernel R G i = Submodule.map (R i).mulVecLin G :=
  rfl

/-- The split near-kernel (SNK) coarse space `V_G := ∑ i, Rᵢᵀ Dᵢ Gᵢ ⊆ ℝⁿ`. -/
@[expose] def splitNearKernelSpace {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) : Submodule ℝ (n → ℝ) :=
  ⨆ i, Submodule.map ((R i)ᵀ * D i).mulVecLin (localNearKernel R G i)

theorem splitNearKernelSpace_def {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) :
    splitNearKernelSpace R D G =
      ⨆ i, Submodule.map ((R i)ᵀ * D i).mulVecLin (localNearKernel R G i) :=
  rfl

/-- For every `i` and `v ∈ Gᵢ`, the weighted prolongation `Rᵢᵀ Dᵢ v` lies in `V_G`. -/
theorem transpose_mul_diag_mul_mem_splitNearKernelSpace {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (i : ι) {v : m i → ℝ} (hv : v ∈ localNearKernel R G i) :
    (R i)ᵀ *ᵥ (D i *ᵥ v) ∈ splitNearKernelSpace R D G := by
  rw [splitNearKernelSpace_def]
  apply Submodule.mem_iSup_of_mem i
  refine ⟨v, hv, ?_⟩
  change ((R i)ᵀ * D i) *ᵥ v = (R i)ᵀ *ᵥ (D i *ᵥ v)
  rw [Matrix.mulVec_mulVec]

/-- Under an algebraic partition of unity, the global near-kernel `G` is contained in the split
near-kernel coarse space `V_G` (`G ⊂ V_G` in `\label{def:near-kernelCS}`). -/
theorem le_splitNearKernelSpace {ι n : Type*} {m : ι → Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [∀ i, Fintype (m i)]
    {R : ∀ i, Matrix (m i) n ℝ} {D : ∀ i, Matrix (m i) (m i) ℝ}
    (hpou : IsAlgebraicPartitionOfUnity R D) (G : Submodule ℝ (n → ℝ)) :
    G ≤ splitNearKernelSpace R D G := by
  intro u hu
  rw [← sum_transpose_mul_diag_mul_mulVec hpou u]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  apply transpose_mul_diag_mul_mem_splitNearKernelSpace
  exact ⟨u, hu, rfl⟩

/-- The `Bᵢ`-orthogonal complement `Gᵢ^{\perp_{Bᵢ}}` (`\eqref{eq:Giortho}`). -/
@[expose] def localBilinOrthogonal {ι : Type*} {m : ι → Type*} [∀ i, Fintype (m i)]
    (B : ∀ i, Matrix (m i) (m i) ℝ) (i : ι) (G : Submodule ℝ (m i → ℝ)) :
    Submodule ℝ (m i → ℝ) :=
  Matrix.bilinOrthogonal (B i) G

theorem localBilinOrthogonal_def {ι : Type*} {m : ι → Type*} [∀ i, Fintype (m i)]
    (B : ∀ i, Matrix (m i) (m i) ℝ) (i : ι) (G : Submodule ℝ (m i → ℝ)) :
    localBilinOrthogonal B i G = Matrix.bilinOrthogonal (B i) G :=
  rfl

/-- The `Bᵢ`-orthogonal projection `ξ_{0i}` onto `Gᵢ` parallel to `Gᵢ^{\perp_{Bᵢ}}`. -/
@[expose] noncomputable def localOrthProj {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι) :
    Matrix (m i) (m i) ℝ :=
  Matrix.bilinOrthProj (hB i) (localNearKernel R G i)

theorem localOrthProj_def {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι) :
    localOrthProj hB R G i = Matrix.bilinOrthProj (hB i) (localNearKernel R G i) :=
  rfl

/-- The restricted Euclidean Riesz isomorphism `B_{Gᵢ^{\perp_{Bᵢ}}} : Gᵢ^{\perp_{Bᵢ}} ≃ₗ[ℝ]
Gᵢ^{\perp_{Bᵢ}}`. -/
@[expose] noncomputable def localRestrictedRiesz {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι) :
    localBilinOrthogonal B i (localNearKernel R G i) ≃ₗ[ℝ]
      localBilinOrthogonal B i (localNearKernel R G i) :=
  Matrix.restrictedBilinEquiv (hB i) (localNearKernel R G i)

/-- The projected inverse `Bᵢ^\dagger = (I - ξ_{0i}) Bᵢ⁻¹` (`\eqref{eq:inverseBw}`). -/
@[expose] noncomputable def localProjectedInv {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι) :
    Matrix (m i) (m i) ℝ :=
  Matrix.restrictedBilinPinv (hB i) (localNearKernel R G i)

theorem localProjectedInv_def {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι) :
    localProjectedInv hB R G i = (1 - localOrthProj hB R G i) * (B i)⁻¹ := by
  rw [localProjectedInv, Matrix.restrictedBilinPinv_def, localOrthProj_def]

/-- Verification of `\eqref{eq:inverseBwShow}`: `B_{Gᵢ^{\perp_{Bᵢ}}} ((I - ξ_{0i}) Bᵢ⁻¹ y) = y`
for every `y ∈ Gᵢ^{\perp_{Bᵢ}}`. -/
theorem localRestrictedRiesz_localProjectedInv {ι n : Type*} {m : ι → Type*} [Fintype n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (G : Submodule ℝ (n → ℝ)) (i : ι)
    {y : m i → ℝ} (hy : y ∈ localBilinOrthogonal B i (localNearKernel R G i)) :
    localRestrictedRiesz hB R G i
        ⟨localProjectedInv hB R G i *ᵥ y,
          Matrix.restrictedBilinPinv_mulVec_mem (hB i) (localNearKernel R G i) y⟩ =
      ⟨y, hy⟩ :=
  Matrix.restrictedBilinEquiv_restrictedBilinPinv (hB i) (localNearKernel R G i) hy

end SplitNearKernel

end Papers.arxiv_2311_18783
