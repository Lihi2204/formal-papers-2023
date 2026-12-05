module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duván Cardona, André Pedroso Kowacs,
   "Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles",
   arXiv:2310.17288, https://arxiv.org/abs/2310.17288. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17288.HomogeneousVectorBundles

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Bundle Sobolev Spaces, Sharp Theorem 3.2, and Corollary 3.1

This module formalizes the bundle and homogeneous-space global hypoellipticity results of Section 3
(`\label{Main:results}`, `main.tex:461-481, 502-584, 650-770`) from Duván Cardona and André Pedroso
Kowacs, *Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles*
(`arXiv:2310.17288v1`).

It establishes the sharp subspace-restricted bundle global hypoellipticity characterization
(`isGloballyHypoellipticSubspaceBundle_iff`) for any family of active column subspaces
$V_\xi \subseteq \mathbb{C}^{d_\tau \times d_\xi}$, specializes it to the $K$-equivariant Fourier
subspace `tauEquivariantSubspace` from `HomogeneousVectorBundles.lean`
(`isGloballyHypoellipticTauEquivariant_iff`), and deduces both the unconstrained-column version of
Theorem 3.2 (`\label{theovector}`, `isGloballyHypoellipticBundle_iff`) and Corollary 3.1
(`\label{corohomo}`, `isGloballyHypoellipticHomogeneous_iff`) directly from it.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators ComplexOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2310_17288

/-! ### 1. Bundle Sobolev Spaces, Remark 3.1, and Sharp Theorem 3.2 -/

section BundleSobolevAndTheorem32

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- Frequency-wise bundle Sobolev energy term
$d_\xi \langle \xi \rangle^{2s} \sum_{i=1}^{d_\tau} \|\widehat{\chi_\tau u}(i, \xi)\|_{HS}^2$
(equation (3.2), `main.tex:463`). -/
def sobolevTermBundle (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) : ℝ :=
  ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) *
    ∑ i : Fin d_τ, TauCeti.matrixHilbertSchmidtNormSq (u i ξ)

/-- Pointwise evaluation of `sobolevTermBundle`. -/
@[simp, grind =]
theorem sobolevTermBundle_apply (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    sobolevTermBundle models ν d_τ s u ξ =
      ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) *
        ∑ i : Fin d_τ, TauCeti.matrixHilbertSchmidtNormSq (u i ξ) := by
  rfl

/-- Nonnegativity of `sobolevTermBundle`. -/
theorem sobolevTermBundle_nonneg (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    0 ≤ sobolevTermBundle models ν d_τ s u ξ :=
  mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν ξ) _))
    (Finset.sum_nonneg fun i _ ↦ TauCeti.matrixHilbertSchmidtNormSq_nonneg (u i ξ))

/-- Membership in the bundle Sobolev space $H^s(E)$ (`main.tex:461-464`). -/
def InSobolevBundle (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  Summable (sobolevTermBundle models ν d_τ s u)

/-- Unfolding of `InSobolevBundle`. -/
@[simp, grind =]
theorem inSobolevBundle_iff (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    InSobolevBundle models ν d_τ s u ↔ Summable (sobolevTermBundle models ν d_τ s u) :=
  Iff.rfl

/-- Squared bundle Sobolev norm (equation (3.2), `main.tex:463`). -/
def sobolevNormSqBundle (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : ℝ :=
  ∑' ξ : ι, sobolevTermBundle models ν d_τ s u ξ

/-- Definitional expansion of `sobolevNormSqBundle`. -/
theorem sobolevNormSqBundle_def (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    sobolevNormSqBundle models ν d_τ s u =
      ∑' ξ : ι, sobolevTermBundle models ν d_τ s u ξ := by
  rfl

/-- Nonnegativity of `sobolevNormSqBundle`. -/
theorem sobolevNormSqBundle_nonneg (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ : ℕ) (s : ℝ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    0 ≤ sobolevNormSqBundle models ν d_τ s u :=
  tsum_nonneg (sobolevTermBundle_nonneg models ν d_τ s u)

/-- Bundle distributions $\mathcal{D}'(E) = \bigcup_{s \in \mathbb{R}} H^s(E)$
(equation (3.3), `main.tex:467`). -/
def IsDistributionBundle (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∃ s : ℝ, InSobolevBundle models ν d_τ s u

/-- Smooth bundle sections $\Gamma^\infty(E) = \bigcap_{s \in \mathbb{R}} H^s(E)$
(equation (3.3), `main.tex:467`). -/
def IsSmoothBundle (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∀ s : ℝ, InSobolevBundle models ν d_τ s u

/-- Unfolding of `IsDistributionBundle`. -/
@[simp, grind =]
theorem isDistributionBundle_iff (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsDistributionBundle models ν d_τ u ↔ ∃ s : ℝ, InSobolevBundle models ν d_τ s u :=
  Iff.rfl

/-- Unfolding of `IsSmoothBundle`. -/
@[simp, grind =]
theorem isSmoothBundle_iff (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsSmoothBundle models ν d_τ u ↔ ∀ s : ℝ, InSobolevBundle models ν d_τ s u :=
  Iff.rfl

/-- Set-theoretic union and intersection form of equation (3.3)
(`\label{eqSobolevEmbedVect}`, `main.tex:467`). -/
theorem eqSobolevEmbedVect_sets (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (d_τ : ℕ) :
    {u | IsDistributionBundle models ν d_τ u} =
        (⋃ s : ℝ, {u | InSobolevBundle models ν d_τ s u}) ∧
      {u | IsSmoothBundle models ν d_τ u} =
        (⋂ s : ℝ, {u | InSobolevBundle models ν d_τ s u}) := by
  constructor <;> ext u <;> simp [IsDistributionBundle, IsSmoothBundle]

/-- Every smooth bundle section in $\Gamma^\infty(E)$ is a bundle distribution in
$\mathcal{D}'(E)$. -/
theorem IsSmoothBundle.isDistributionBundle {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ}
    {d_τ : ℕ} {u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ}
    (hu : IsSmoothBundle models ν d_τ u) : IsDistributionBundle models ν d_τ u :=
  ⟨0, hu 0⟩

/-- Frequency support condition on $\widehat{G}(E) \subseteq \widehat{G}$ (Remark 3.1,
`main.tex:470-475`). -/
def IsSupportedOnG {models : ι → TauCeti.IrrepModel ℂ G} {d_τ : ℕ}
    (G_hat_E : Set ι)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∀ ξ ∉ G_hat_E, ∀ i : Fin d_τ, u i ξ = 0

/-- Unfolding of `IsSupportedOnG`. -/
@[simp, grind =]
theorem isSupportedOnG_iff {models : ι → TauCeti.IrrepModel ℂ G} {d_τ : ℕ}
    (G_hat_E : Set ι)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsSupportedOnG G_hat_E u ↔ ∀ ξ ∉ G_hat_E, ∀ i : Fin d_τ, u i ξ = 0 :=
  Iff.rfl

/-- **Remark 3.1** (equation (3.4), `main.tex:470-475`): if $u$ vanishes
outside $\widehat{G}(E)$, its bundle Sobolev norm squared reduces to a sum over
$[\xi] \in \widehat{G}(E)$. -/
theorem sobolevNormSqBundle_eq_tsum_active (models : ι → TauCeti.IrrepModel ℂ G)
    (ν : ι → ℝ) (d_τ : ℕ) (s : ℝ) (G_hat_E : Set ι)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hsupp : IsSupportedOnG G_hat_E u) :
    sobolevNormSqBundle models ν d_τ s u =
      ∑' ξ : G_hat_E, sobolevTermBundle models ν d_τ s u ξ := by
  rw [sobolevNormSqBundle_def]
  symm
  refine tsum_subtype_eq_of_support_subset ?_
  intro ξ hξ
  by_contra hnot
  apply hξ
  simp [sobolevTermBundle, hsupp ξ hnot]

/-- Action of a homogeneous bundle Fourier multiplier with matrix symbol
$\sigma_D(i, r, \xi) \in \mathbb{C}^{d_\xi \times d_\xi}$ (`main.tex:658`). -/
def fourierMultiplierBundle {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (r : Fin d_ω) (ξ : ι) : Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ :=
  ∑ i : Fin d_τ, σ_D i r ξ * u i ξ

/-- Pointwise evaluation of `fourierMultiplierBundle`. -/
@[simp, grind =]
theorem fourierMultiplierBundle_apply {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (r : Fin d_ω) (ξ : ι) :
    fourierMultiplierBundle σ_D u r ξ = ∑ i : Fin d_τ, σ_D i r ξ * u i ξ := by
  rfl

/-- Block matrix $[\sigma_D(i, r, \xi)]_{r, i} \in \mathbb{C}^{(d_\omega d_\xi) \times
(d_\tau d_\xi)}$ at frequency $\xi$ (`main.tex:547-555`). -/
def bundleSymbolBlockMatrix {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) :
    Matrix (Fin d_ω × Fin (models ξ).dim) (Fin d_τ × Fin (models ξ).dim) ℂ :=
  fun p q ↦ σ_D q.1 p.1 ξ p.2 q.2

/-- Entrywise evaluation of `bundleSymbolBlockMatrix`. -/
@[simp, grind =]
theorem bundleSymbolBlockMatrix_apply {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (r : Fin d_ω) (a : Fin (models ξ).dim) (i : Fin d_τ) (b : Fin (models ξ).dim) :
    bundleSymbolBlockMatrix σ_D ξ (r, a) (i, b) = σ_D i r ξ a b := by
  rfl

/-- The minimum fiber-symbol singular value $m_\xi(D) \ge 0$ at frequency $\xi$
(equation (3.6), `main.tex:547-555`). -/
def bundleSymbolMin {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) : ℝ :=
  smallestSingularValue (bundleSymbolBlockMatrix σ_D ξ)

/-- Definitional expansion of `bundleSymbolMin`. -/
theorem bundleSymbolMin_def {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) :
    bundleSymbolMin σ_D ξ = smallestSingularValue (bundleSymbolBlockMatrix σ_D ξ) := by
  rfl

/-- Nonnegativity of $m_\xi(D) = \mathrm{bundleSymbolMin}\;\sigma_D\;\xi$. -/
theorem bundleSymbolMin_nonneg {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) : 0 ≤ bundleSymbolMin σ_D ξ :=
  smallestSingularValue_nonneg _

/-- Concatenation of a tuple of vectors $v : \mathrm{Fin}\;d_\tau \to \mathbb{C}^{d_\xi}$ into a
block vector in $\mathbb{C}^{d_\tau \times d_\xi}$ (`main.tex:552-555`). -/
def blockVecOfTuple {d_τ d : ℕ} (v : Fin d_τ → EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d_τ × Fin d) :=
  WithLp.toLp 2 fun q : Fin d_τ × Fin d ↦ v q.1 q.2

/-- Extraction of a tuple of vectors $\mathrm{Fin}\;d_\tau \to \mathbb{C}^{d_\xi}$ from a block
vector in $\mathbb{C}^{d_\tau \times d_\xi}$. -/
def tupleOfBlockVec {d_τ d : ℕ} (w : EuclideanSpace ℂ (Fin d_τ × Fin d))
    (i : Fin d_τ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun b : Fin d ↦ w (i, b)

/-- The squared Euclidean norm of `blockVecOfTuple v` is $\sum_{i=1}^{d_\tau} \|v(i)\|_2^2$. -/
theorem norm_blockVecOfTuple_sq {d_τ d : ℕ} (v : Fin d_τ → EuclideanSpace ℂ (Fin d)) :
    ‖blockVecOfTuple v‖ ^ 2 = ∑ i : Fin d_τ, ‖v i‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type]
  rfl

/-- The squared Euclidean norm of a block vector `w` equals
$\sum_{i=1}^{d_\tau} \|\mathrm{tupleOfBlockVec}\;w\;i\|_2^2$. -/
theorem norm_tupleOfBlockVec_sq {d_τ d : ℕ} (w : EuclideanSpace ℂ (Fin d_τ × Fin d)) :
    (∑ i : Fin d_τ, ‖tupleOfBlockVec w i‖ ^ 2) = ‖w‖ ^ 2 := by
  have hw : blockVecOfTuple (tupleOfBlockVec w) = w := by ext ⟨i, b⟩; rfl
  rw [← norm_blockVecOfTuple_sq, hw]

/-- Action of `bundleSymbolBlockMatrix σ_D ξ` on `blockVecOfTuple v` in squared Euclidean norm
(`main.tex:552-555`). -/
theorem norm_bundleSymbolBlockMatrix_blockVecOfTuple_sq
    {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (v : Fin d_τ → EuclideanSpace ℂ (Fin (models ξ).dim)) :
    ‖(bundleSymbolBlockMatrix σ_D ξ).toEuclideanLin (blockVecOfTuple v)‖ ^ 2 =
      ∑ r : Fin d_ω, ‖∑ i : Fin d_τ, (σ_D i r ξ).toEuclideanLin (v i)‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, bundleSymbolBlockMatrix_apply,
    blockVecOfTuple, Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply]

/-- Action of `bundleSymbolBlockMatrix σ_D ξ` on an arbitrary block vector `w`. -/
theorem norm_bundleSymbolBlockMatrix_tupleOfBlockVec_sq
    {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (w : EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)) :
    (∑ r : Fin d_ω,
        ‖∑ i : Fin d_τ, (σ_D i r ξ).toEuclideanLin (tupleOfBlockVec w i)‖ ^ 2) =
      ‖(bundleSymbolBlockMatrix σ_D ξ).toEuclideanLin w‖ ^ 2 := by
  have hw : blockVecOfTuple (tupleOfBlockVec w) = w := by ext ⟨i, b⟩; rfl
  rw [← norm_bundleSymbolBlockMatrix_blockVecOfTuple_sq, hw]

/-- Variational lower bound for $m_\xi(D)^2$ on any tuple of vectors (equation (3.6),
`main.tex:552-555, 670`). -/
theorem sq_bundleSymbolMin_mul_sum_norm_sq_le
    {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (v : Fin d_τ → EuclideanSpace ℂ (Fin (models ξ).dim)) :
    bundleSymbolMin σ_D ξ ^ 2 * (∑ i : Fin d_τ, ‖v i‖ ^ 2) ≤
      ∑ r : Fin d_ω, ‖∑ i : Fin d_τ, (σ_D i r ξ).toEuclideanLin (v i)‖ ^ 2 := by
  rw [← norm_blockVecOfTuple_sq, ← norm_bundleSymbolBlockMatrix_blockVecOfTuple_sq,
    bundleSymbolMin_def]
  exact sq_smallestSingularValue_mul_norm_sq_le (bundleSymbolBlockMatrix σ_D ξ) (blockVecOfTuple v)

/-- Existence of a unit tuple $v(i) \in \mathbb{C}^{d_\xi}$ attaining $m_\xi(D)^2$
(equation (3.6) and `main.tex:687-692`). -/
theorem exists_unit_tuple_bundleSymbolMin
    {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ} [Nonempty (Fin d_τ)]
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) :
    ∃ v : Fin d_τ → EuclideanSpace ℂ (Fin (models ξ).dim),
      (∑ i : Fin d_τ, ‖v i‖ ^ 2) = 1 ∧
      (∑ r : Fin d_ω, ‖∑ i : Fin d_τ, (σ_D i r ξ).toEuclideanLin (v i)‖ ^ 2) =
        bundleSymbolMin σ_D ξ ^ 2 := by
  have : Nonempty (Fin (models ξ).dim) := ⟨⟨0, (models ξ).dim_pos⟩⟩
  obtain ⟨w, hw1, -, hwA⟩ :=
    exists_unit_eigenvector_smallestSingularValue (bundleSymbolBlockMatrix σ_D ξ)
  refine ⟨tupleOfBlockVec w, ?_, ?_⟩
  · rw [norm_tupleOfBlockVec_sq, hw1, one_pow]
  · rw [norm_bundleSymbolBlockMatrix_tupleOfBlockVec_sq, hwA, bundleSymbolMin_def]

private def bundleCoeffBlockMatrix {models : ι → TauCeti.IrrepModel ℂ G} {d_τ : ℕ}
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    Matrix (Fin d_τ × Fin (models ξ).dim) (Fin (models ξ).dim) ℂ :=
  fun q n ↦ u q.1 ξ q.2 n

private lemma rectHilbertSchmidtNormSq_bundleCoeffBlockMatrix
    {models : ι → TauCeti.IrrepModel ℂ G} {d_τ : ℕ}
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    rectHilbertSchmidtNormSq (bundleCoeffBlockMatrix u ξ) =
      ∑ i : Fin d_τ, TauCeti.matrixHilbertSchmidtNormSq (u i ξ) := by
  simp only [rectHilbertSchmidtNormSq_def, TauCeti.matrixHilbertSchmidtNormSq_def,
    bundleCoeffBlockMatrix, Fintype.sum_prod_type]

private lemma bundleSymbolBlockMatrix_mul_bundleCoeffBlockMatrix
    {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    bundleSymbolBlockMatrix σ_D ξ * bundleCoeffBlockMatrix u ξ =
      bundleCoeffBlockMatrix (fourierMultiplierBundle σ_D u) ξ := by
  ext ⟨r, a⟩ n
  simp [bundleSymbolBlockMatrix, bundleCoeffBlockMatrix, fourierMultiplierBundle,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Key Hilbert–Schmidt lower bound of the proof of Theorem 3.2 (`main.tex:664-679`). -/
theorem sq_bundleSymbolMin_mul_sum_hs_le
    {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    bundleSymbolMin σ_D ξ ^ 2 *
        (∑ i : Fin d_τ, TauCeti.matrixHilbertSchmidtNormSq (u i ξ)) ≤
      ∑ r : Fin d_ω, TauCeti.matrixHilbertSchmidtNormSq (fourierMultiplierBundle σ_D u r ξ) := by
  rw [← rectHilbertSchmidtNormSq_bundleCoeffBlockMatrix u ξ,
    ← rectHilbertSchmidtNormSq_bundleCoeffBlockMatrix (fourierMultiplierBundle σ_D u) ξ,
    ← bundleSymbolBlockMatrix_mul_bundleCoeffBlockMatrix σ_D u ξ, bundleSymbolMin_def]
  exact sq_smallestSingularValue_mul_rectHilbertSchmidtNormSq_le
    (bundleSymbolBlockMatrix σ_D ξ) (bundleCoeffBlockMatrix u ξ)

/-- Global hypoellipticity of a homogeneous bundle operator $D : \Gamma^\infty(E) \to
\Gamma^\infty(F)$ on distributions supported on $\widehat{G}(E)$ (`main.tex:543-561`). -/
def IsGloballyHypoellipticBundle (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ d_ω : ℕ) (G_hat_E : Set ι)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    Prop :=
  ∀ u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
    IsSupportedOnG G_hat_E u →
    IsDistributionBundle models ν d_τ u →
    IsSmoothBundle models ν d_ω (fourierMultiplierBundle σ_D u) →
    IsSmoothBundle models ν d_τ u

/-- Unfolding of `IsGloballyHypoellipticBundle`. -/
@[simp, grind =]
theorem isGloballyHypoellipticBundle_iff_def (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ d_ω : ℕ) (G_hat_E : Set ι)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsGloballyHypoellipticBundle models ν d_τ d_ω G_hat_E σ_D ↔
      ∀ u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        IsSupportedOnG G_hat_E u →
        IsDistributionBundle models ν d_τ u →
        IsSmoothBundle models ν d_ω (fourierMultiplierBundle σ_D u) →
        IsSmoothBundle models ν d_τ u :=
  Iff.rfl

private lemma summable_of_eventually_cofinite_le {f g : ι → ℝ}
    (hf : ∀ ξ, 0 ≤ f ξ) (hg_nonneg : ∀ ξ, 0 ≤ g ξ)
    (hfg : ∀ᶠ ξ in Filter.cofinite, f ξ ≤ g ξ) (hg : Summable g) :
    Summable f := by
  classical
  let f₀ : ι → ℝ := fun ξ ↦ if f ξ ≤ g ξ then f ξ else 0
  have hf₀_nonneg : ∀ ξ, 0 ≤ f₀ ξ := fun ξ ↦ by
    dsimp [f₀]; split_ifs
    · exact hf ξ
    · exact le_refl 0
  have hf₀_le : ∀ ξ, f₀ ξ ≤ g ξ := fun ξ ↦ by
    dsimp [f₀]; split_ifs with h
    · exact h
    · exact hg_nonneg ξ
  have hf₀_sum : Summable f₀ := Summable.of_nonneg_of_le hf₀_nonneg hf₀_le hg
  have hdiff_fin : {ξ : ι | (f - f₀) ξ ≠ 0}.Finite :=
    (Filter.eventually_cofinite.mp hfg).subset fun ξ hξ hle ↦ hξ (by simp [f₀, hle])
  have hdiff_sum : Summable (f - f₀) :=
    summable_of_ne_finset_zero (s := hdiff_fin.toFinset) fun ξ hξ ↦ by
      by_contra hne; exact hξ (hdiff_fin.mem_toFinset.mpr hne)
  simpa using hf₀_sum.add hdiff_sum

private def chooseInjectiveSeq (S : ℕ → Set ι) (hS : ∀ k, (S k).Infinite) : ℕ → ι
  | k =>
    have hfin : (Set.range (fun j : Fin k ↦ chooseInjectiveSeq S hS j.1)).Finite :=
      Set.finite_range (fun j : Fin k ↦ chooseInjectiveSeq S hS j.1)
    (((hS k).sdiff hfin).nonempty).some

private lemma chooseInjectiveSeq_mem (S : ℕ → Set ι) (hS : ∀ k, (S k).Infinite) (k : ℕ) :
    chooseInjectiveSeq S hS k ∈ S k := by
  rw [chooseInjectiveSeq]
  have hfin : (Set.range (fun j : Fin k ↦ chooseInjectiveSeq S hS j.1)).Finite :=
    Set.finite_range (fun j : Fin k ↦ chooseInjectiveSeq S hS j.1)
  exact ((((hS k).sdiff hfin).nonempty).some_mem).1

private lemma chooseInjectiveSeq_ne_of_lt (S : ℕ → Set ι) (hS : ∀ k, (S k).Infinite)
    {j k : ℕ} (hjk : j < k) :
    chooseInjectiveSeq S hS j ≠ chooseInjectiveSeq S hS k := by
  intro heq
  have hfin : (Set.range (fun i : Fin k ↦ chooseInjectiveSeq S hS i.1)).Finite :=
    Set.finite_range (fun i : Fin k ↦ chooseInjectiveSeq S hS i.1)
  have hmem :
      chooseInjectiveSeq S hS k ∉ Set.range (fun i : Fin k ↦ chooseInjectiveSeq S hS i.1) := by
    rw [chooseInjectiveSeq]; exact ((((hS k).sdiff hfin).nonempty).some_mem).2
  exact hmem ⟨⟨j, hjk⟩, heq⟩

private lemma chooseInjectiveSeq_injective (S : ℕ → Set ι) (hS : ∀ k, (S k).Infinite) :
    Function.Injective (chooseInjectiveSeq S hS) := by
  intro j k hjk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact (chooseInjectiveSeq_ne_of_lt S hS hlt hjk).elim
  · rfl
  · exact (chooseInjectiveSeq_ne_of_lt S hS hgt hjk.symm).elim

private lemma exists_injective_violation_seq {ν m : ι → ℝ} {A_hat : Set ι}
    (hnot : ¬ ∃ C > 0, ∃ k : ℝ,
      ∀ᶠ ξ in Filter.cofinite, ξ ∈ A_hat → C * TauCeti.spectralBracket ν ξ ^ k ≤ m ξ) :
    ∃ ξ : ℕ → ι, Function.Injective ξ ∧ (∀ k : ℕ, ξ k ∈ A_hat) ∧
      (∀ k : ℕ,
        m (ξ k) < (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν (ξ k) ^ (-(k : ℝ))) := by
  have hinf : ∀ k : ℕ,
      {ξ : ι | ξ ∈ A_hat ∧
        m ξ < (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν ξ ^ (-(k : ℝ))}.Infinite := by
    intro k
    have hnot_ev :
        ¬ ∀ᶠ ξ in Filter.cofinite, ξ ∈ A_hat →
          (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν ξ ^ (-(k : ℝ)) ≤ m ξ :=
      fun hev ↦ hnot ⟨(2 : ℝ) ^ (-(k : ℝ)), by positivity, -(k : ℝ), hev⟩
    rw [Filter.eventually_cofinite] at hnot_ev
    refine Set.Infinite.mono (fun ξ hξ ↦ ?_) hnot_ev
    change ¬ (ξ ∈ A_hat → _) at hξ; push Not at hξ; exact hξ
  let S : ℕ → Set ι := fun k ↦
    {ξ : ι | ξ ∈ A_hat ∧
      m ξ < (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν ξ ^ (-(k : ℝ))}
  exact ⟨chooseInjectiveSeq S hinf, chooseInjectiveSeq_injective S hinf,
    fun k ↦ (chooseInjectiveSeq_mem S hinf k).1, fun k ↦ (chooseInjectiveSeq_mem S hinf k).2⟩

private lemma spectral_violation_term_le
    {models : ι → TauCeti.IrrepModel ℂ G} {ν m : ι → ℝ} (hν : ∀ ξ : ι, 0 ≤ ν ξ)
    (hm_nonneg : ∀ ξ : ι, 0 ≤ m ξ) {ξ : ι} {k : ℕ} {s t₀ : ℝ}
    (hlt : m ξ < (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν ξ ^ (-(k : ℝ)))
    (hkr : s + t₀ ≤ (k : ℝ)) :
    ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) * m ξ ^ 2 ≤
      ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t₀) := by
  have hb1 : 1 ≤ TauCeti.spectralBracket ν ξ := TauCeti.one_le_spectralBracket (hν ξ)
  have hbp : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos (hν ξ)
  have h2 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg k))
  have hbk :
      TauCeti.spectralBracket ν ξ ^ (-(k : ℝ)) ≤ TauCeti.spectralBracket ν ξ ^ (-(s + t₀)) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
  have hm_le : m ξ ≤ TauCeti.spectralBracket ν ξ ^ (-(s + t₀)) := by
    calc
      m ξ ≤ (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν ξ ^ (-(k : ℝ)) := le_of_lt hlt
      _ ≤ 1 * TauCeti.spectralBracket ν ξ ^ (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt hbp) _)
      _ ≤ TauCeti.spectralBracket ν ξ ^ (-(s + t₀)) := by linarith
  have hm_sq : m ξ ^ 2 ≤ TauCeti.spectralBracket ν ξ ^ (-2 * (s + t₀)) := by
    calc
      m ξ ^ 2 ≤ (TauCeti.spectralBracket ν ξ ^ (-(s + t₀))) ^ 2 :=
        pow_le_pow_left₀ (hm_nonneg ξ) hm_le 2
      _ = TauCeti.spectralBracket ν ξ ^ (-2 * (s + t₀)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbp)]; ring_nf
  have hd1 : (1 : ℝ) ≤ ((models ξ).dim : ℝ) := by exact_mod_cast (models ξ).dim_pos
  have hd_sq : ((models ξ).dim : ℝ) ≤ ((models ξ).dim : ℝ) ^ 2 := by nlinarith
  calc
    ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) * m ξ ^ 2
      ≤ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (2 * s) *
          TauCeti.spectralBracket ν ξ ^ (-2 * (s + t₀)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hd_sq (Real.rpow_nonneg (le_of_lt hbp) _))
          hm_sq (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hbp) _))
    _ = ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t₀) := by
        rw [mul_assoc, ← Real.rpow_add hbp]; ring_nf

private lemma counterexample_energy_properties
    {models : ι → TauCeti.IrrepModel ℂ G} {ν m : ι → ℝ} {dimG : ℝ}
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG)
    (hm_nonneg : ∀ ξ : ι, 0 ≤ m ξ) {ξ : ℕ → ι} (hξ_inj : Function.Injective ξ)
    (hξ_lt : ∀ k : ℕ,
      m (ξ k) < (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν (ξ k) ^ (-(k : ℝ)))
    {T_u T_Du : ℝ → ι → ℝ}
    (hTu_nonneg : ∀ s η, 0 ≤ T_u s η) (hTDu_nonneg : ∀ s η, 0 ≤ T_Du s η)
    (hTu_seq : ∀ s k,
      T_u s (ξ k) = ((models (ξ k)).dim : ℝ) * TauCeti.spectralBracket ν (ξ k) ^ (2 * s))
    (hTDu_seq : ∀ s k,
      T_Du s (ξ k) =
        ((models (ξ k)).dim : ℝ) * TauCeti.spectralBracket ν (ξ k) ^ (2 * s) * m (ξ k) ^ 2)
    (hTu_out : ∀ s {η}, η ∉ Set.range ξ → T_u s η = 0)
    (hTDu_out : ∀ s {η}, η ∉ Set.range ξ → T_Du s η = 0) :
    (∃ s₀ : ℝ, Summable (T_u s₀)) ∧ (∀ s : ℝ, Summable (T_Du s)) ∧ ¬ Summable (T_u 0) := by
  obtain ⟨t₀, ht₀⟩ := hw.exists_summable
  have hWeyl_nonneg : ∀ η : ι,
      0 ≤ ((models η).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν η ^ (-2 * t₀) :=
    fun η ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν η) _)
  refine ⟨⟨-t₀, Summable.of_nonneg_of_le (hTu_nonneg (-t₀)) (fun η ↦ ?_) ht₀⟩, fun s ↦ ?_, ?_⟩
  · by_cases hη : η ∈ Set.range ξ
    · rcases hη with ⟨k, rfl⟩
      rw [hTu_seq, show (2 : ℝ) * -t₀ = -2 * t₀ by ring]
      have hd1 : (1 : ℝ) ≤ ((models (ξ k)).dim : ℝ) := by exact_mod_cast (models (ξ k)).dim_pos
      exact mul_le_mul_of_nonneg_right (by nlinarith)
        (Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν (ξ k)) _)
    · rw [hTu_out (-t₀) hη]; exact hWeyl_nonneg η
  · refine summable_of_eventually_cofinite_le (hTDu_nonneg s) hWeyl_nonneg ?_ ht₀
    let N : ℕ := Nat.ceil (max 0 (s + t₀)) + 1
    rw [Filter.eventually_cofinite]
    refine ((Finset.range N).finite_toSet.image ξ).subset fun η hη ↦ ?_
    by_cases hr : η ∈ Set.range ξ
    · rcases hr with ⟨k, rfl⟩
      have hklt : k < N := by
        by_contra hge
        apply hη
        rw [hTDu_seq]
        refine spectral_violation_term_le hν hm_nonneg (hξ_lt k) ?_
        have hN : max 0 (s + t₀) ≤ (N : ℝ) := by
          dsimp [N]; push_cast; linarith [Nat.le_ceil (max 0 (s + t₀))]
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hge
        linarith [le_max_right 0 (s + t₀)]
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hklt), rfl⟩
    · exfalso; apply hη; rw [hTDu_out s hr]; exact hWeyl_nonneg η
  · intro hu0
    have hu0_comp : Summable (fun k : ℕ ↦ T_u 0 (ξ k)) := hu0.comp_injective hξ_inj
    have hge_one : ∀ k : ℕ, 1 ≤ T_u 0 (ξ k) := fun k ↦ by
      rw [hTu_seq, mul_zero, Real.rpow_zero, mul_one]; exact_mod_cast (models (ξ k)).dim_pos
    have hlim := hu0_comp.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
    have hN_lt := hN N (le_refl N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hTu_nonneg 0 (ξ N))] at hN_lt
    linarith [hge_one N]

private lemma sobolev_term_le_of_lower_bound
    {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ}
    {ξ : ι} (hν : 0 ≤ ν ξ) {C k s m_ξ E_u E_Du : ℝ}
    (hC : 0 < C) (hEu : 0 ≤ E_u) (hbound : C * TauCeti.spectralBracket ν ξ ^ k ≤ m_ξ)
    (hhs : m_ξ ^ 2 * E_u ≤ E_Du) :
    ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) * E_u ≤
      C⁻¹ ^ 2 *
        (((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) * E_Du) := by
  have hbp : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos hν
  have hC_sq : C ^ 2 * TauCeti.spectralBracket ν ξ ^ (2 * k) ≤ m_ξ ^ 2 := by
    calc
      C ^ 2 * TauCeti.spectralBracket ν ξ ^ (2 * k)
        = (C * TauCeti.spectralBracket ν ξ ^ k) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (TauCeti.spectralBracket ν ξ ^ k) 2,
            ← Real.rpow_mul (le_of_lt hbp)]; ring_nf
      _ ≤ m_ξ ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
  have h1 : C ^ 2 * TauCeti.spectralBracket ν ξ ^ (2 * k) * E_u ≤ E_Du :=
    (mul_le_mul_of_nonneg_right hC_sq hEu).trans hhs
  have hrpow :
      TauCeti.spectralBracket ν ξ ^ (2 * s) =
        TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) * TauCeti.spectralBracket ν ξ ^ (2 * k) := by
    rw [← Real.rpow_add hbp]; ring_nf
  have hd_nonneg : 0 ≤ ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hbp) _)
  have hstep :
      C ^ 2 * (((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) * E_u) ≤
        ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) * E_Du := by
    rw [hrpow]
    calc
      C ^ 2 *
          (((models ξ).dim : ℝ) *
            (TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) *
              TauCeti.spectralBracket ν ξ ^ (2 * k)) * E_u)
        = ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) *
            (C ^ 2 * TauCeti.spectralBracket ν ξ ^ (2 * k) * E_u) := by ring
      _ ≤ ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) * E_Du :=
          mul_le_mul_of_nonneg_left h1 hd_nonneg
  have hCinv : C⁻¹ ^ 2 * C ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hC), one_pow]
  calc
    ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) * E_u
      = C⁻¹ ^ 2 *
          (C ^ 2 * (((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) * E_u)) := by
        rw [← mul_assoc, hCinv, one_mul]
    _ ≤ C⁻¹ ^ 2 *
          (((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * (s - k)) * E_Du) :=
        mul_le_mul_of_nonneg_left hstep (sq_nonneg _)

private lemma sum_singleColMatrix {n p ι' : Type*} [DecidableEq p]
    (s : Finset ι') (j₀ : p) (f : ι' → EuclideanSpace ℂ n) :
    (∑ i ∈ s, singleColMatrix j₀ (f i)) = singleColMatrix j₀ (∑ i ∈ s, f i) := by
  ext a b; simp only [Matrix.sum_apply, singleColMatrix_apply]
  by_cases hb : b = j₀ <;> simp [hb, WithLp.ofLp_sum, Finset.sum_apply]

/-- Restriction of the block symbol linear map `(bundleSymbolBlockMatrix σ_D ξ).toEuclideanLin`
to an active column subspace `V : Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim))`. -/
def subspaceBundleSymbolLin {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (V : Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim))) :
    V →ₗ[ℂ] EuclideanSpace ℂ (Fin d_ω × Fin (models ξ).dim) :=
  (bundleSymbolBlockMatrix σ_D ξ).toEuclideanLin.comp V.subtype

/-- The smallest singular value $m_\xi^V(D) \ge 0$ of the block symbol restricted to an active
column subspace $V_\xi \subseteq \mathbb{C}^{d_\tau \times d_\xi}$ (sharp repair of equation (3.6)
in Theorem 3.2, `main.tex:551-555`, `README.md#formalization-notes`). -/
def subspaceBundleSymbolMin {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) : ℝ :=
  if Module.finrank ℂ (V ξ) = 0 then 0
  else (subspaceBundleSymbolLin σ_D ξ (V ξ)).singularValues (Module.finrank ℂ (V ξ) - 1)

/-- Definitional expansion of `subspaceBundleSymbolMin`. -/
theorem subspaceBundleSymbolMin_def {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) :
    subspaceBundleSymbolMin V σ_D ξ =
      if Module.finrank ℂ (V ξ) = 0 then 0
      else (subspaceBundleSymbolLin σ_D ξ (V ξ)).singularValues (Module.finrank ℂ (V ξ) - 1) := by
  rfl

/-- Nonnegativity of `subspaceBundleSymbolMin`. -/
theorem subspaceBundleSymbolMin_nonneg {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) : 0 ≤ subspaceBundleSymbolMin V σ_D ξ := by
  rw [subspaceBundleSymbolMin_def]
  split_ifs
  · exact le_refl 0
  · exact (subspaceBundleSymbolLin σ_D ξ (V ξ)).singularValues_nonneg _

/-- Subspace column-membership condition on bundle Fourier coefficient families: at every
frequency `ξ` and column index `c`, the block column vector lies in `V ξ`. -/
def HasColumnsInSubspace {models : ι → TauCeti.IrrepModel ℂ G} {d_τ : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∀ (ξ : ι) (c : Fin (models ξ).dim),
    WithLp.toLp 2 (fun q : Fin d_τ × Fin (models ξ).dim ↦ u q.1 ξ q.2 c) ∈ V ξ

/-- Unfolding of `HasColumnsInSubspace`. -/
@[simp, grind =]
theorem hasColumnsInSubspace_iff {models : ι → TauCeti.IrrepModel ℂ G} {d_τ : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    HasColumnsInSubspace V u ↔
      ∀ (ξ : ι) (c : Fin (models ξ).dim),
        WithLp.toLp 2 (fun q : Fin d_τ × Fin (models ξ).dim ↦ u q.1 ξ q.2 c) ∈ V ξ :=
  Iff.rfl

/-- Variational lower bound for `subspaceBundleSymbolMin` on vectors in `V ξ`. -/
theorem subspaceBundleSymbolMin_mul_norm_le {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) {w : EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)} (hw : w ∈ V ξ) :
    subspaceBundleSymbolMin V σ_D ξ * ‖w‖ ≤
      ‖(bundleSymbolBlockMatrix σ_D ξ).toEuclideanLin w‖ := by
  rw [subspaceBundleSymbolMin_def]
  split_ifs with h0
  · rw [zero_mul]; exact norm_nonneg _
  · let wV : V ξ := ⟨w, hw⟩
    have hmem : wV ∈ (subspaceBundleSymbolLin σ_D ξ (V ξ)).rightSingularBasis.spanIndices
        {i | (i : ℕ) ≤ Module.finrank ℂ (V ξ) - 1} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      exfalso; apply hi
      change (i : ℕ) ≤ Module.finrank ℂ (V ξ) - 1
      omega
    simpa [wV, subspaceBundleSymbolLin] using
      (subspaceBundleSymbolLin σ_D ξ (V ξ)).singularValues_mul_norm_le_norm_apply hmem

/-- Existence of a unit vector in a non-trivial active subspace `V ξ` attaining
`subspaceBundleSymbolMin V σ_D ξ`. -/
theorem exists_unit_vec_subspaceBundleSymbolMin {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (hV : V ξ ≠ ⊥) :
    ∃ w : EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim),
      w ∈ V ξ ∧ ‖w‖ = 1 ∧
      ‖(bundleSymbolBlockMatrix σ_D ξ).toEuclideanLin w‖ = subspaceBundleSymbolMin V σ_D ξ := by
  have hpos : 0 < Module.finrank ℂ (V ξ) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV)
  have hne : Module.finrank ℂ (V ξ) ≠ 0 := Nat.ne_of_gt hpos
  let idx : Fin (Module.finrank ℂ (V ξ)) := ⟨Module.finrank ℂ (V ξ) - 1, by omega⟩
  let e := (subspaceBundleSymbolLin σ_D ξ (V ξ)).rightSingularBasis idx
  refine ⟨(e : EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)), e.2, ?_, ?_⟩
  · change ‖e‖ = 1
    exact (subspaceBundleSymbolLin σ_D ξ (V ξ)).rightSingularBasis.orthonormal.1 idx
  · rw [subspaceBundleSymbolMin_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simpa [e, idx, subspaceBundleSymbolLin] using
      (subspaceBundleSymbolLin σ_D ξ (V ξ)).norm_apply_rightSingularBasis idx

/-- Variational characterization of `subspaceBundleSymbolMin V σ_D ξ` on a non-trivial subspace. -/
theorem le_subspaceBundleSymbolMin_iff {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (hV : V ξ ≠ ⊥) (c : ℝ) :
    c ≤ subspaceBundleSymbolMin V σ_D ξ ↔
      ∀ w ∈ V ξ, c * ‖w‖ ≤ ‖(bundleSymbolBlockMatrix σ_D ξ).toEuclideanLin w‖ := by
  constructor
  · intro hc w hw
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg w)).trans
      (subspaceBundleSymbolMin_mul_norm_le V σ_D ξ hw)
  · intro h
    obtain ⟨w, hwV, hw1, hwA⟩ := exists_unit_vec_subspaceBundleSymbolMin V σ_D ξ hV
    have h1 := h w hwV
    rwa [hw1, mul_one, hwA] at h1

/-- Subspace-restricted Hilbert–Schmidt lower bound for any bundle distribution with columns in
`V ξ`. -/
theorem sq_subspaceBundleSymbolMin_mul_sum_hs_le {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    {u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ}
    (hu : HasColumnsInSubspace V u) (ξ : ι) :
    subspaceBundleSymbolMin V σ_D ξ ^ 2 *
        (∑ i : Fin d_τ, TauCeti.matrixHilbertSchmidtNormSq (u i ξ)) ≤
      ∑ r : Fin d_ω, TauCeti.matrixHilbertSchmidtNormSq (fourierMultiplierBundle σ_D u r ξ) := by
  rw [← rectHilbertSchmidtNormSq_bundleCoeffBlockMatrix u ξ,
    ← rectHilbertSchmidtNormSq_bundleCoeffBlockMatrix (fourierMultiplierBundle σ_D u) ξ,
    ← bundleSymbolBlockMatrix_mul_bundleCoeffBlockMatrix σ_D u ξ,
    rectHilbertSchmidtNormSq_eq_sum_norm_colVec_sq (bundleCoeffBlockMatrix u ξ),
    rectHilbertSchmidtNormSq_eq_sum_norm_colVec_sq
      (bundleSymbolBlockMatrix σ_D ξ * bundleCoeffBlockMatrix u ξ),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [colVec_mul, ← mul_pow]
  have hcol_mem : colVec (bundleCoeffBlockMatrix u ξ) c ∈ V ξ := by
    have hcol_eq : colVec (bundleCoeffBlockMatrix u ξ) c =
        WithLp.toLp 2 (fun q : Fin d_τ × Fin (models ξ).dim ↦ u q.1 ξ q.2 c) := by
      ext ⟨i, a⟩; simp [colVec_apply, bundleCoeffBlockMatrix]
    rw [hcol_eq]
    exact hu ξ c
  exact pow_le_pow_left₀
    (mul_nonneg (subspaceBundleSymbolMin_nonneg V σ_D ξ) (norm_nonneg _))
    (subspaceBundleSymbolMin_mul_norm_le V σ_D ξ hcol_mem) 2

/-- Global hypoellipticity of a homogeneous bundle operator restricted to distributions whose
Fourier columns lie in the active subspaces `V ξ` (`README.md#formalization-notes` sharp repair of
Theorem 3.2). -/
def IsGloballyHypoellipticSubspaceBundle (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (d_τ d_ω : ℕ)
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    Prop :=
  ∀ u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
    HasColumnsInSubspace V u →
    IsDistributionBundle models ν d_τ u →
    IsSmoothBundle models ν d_ω (fourierMultiplierBundle σ_D u) →
    IsSmoothBundle models ν d_τ u

/-- Unfolding of `IsGloballyHypoellipticSubspaceBundle`. -/
@[simp, grind =]
theorem isGloballyHypoellipticSubspaceBundle_iff_def (models : ι → TauCeti.IrrepModel ℂ G)
    (ν : ι → ℝ) (d_τ d_ω : ℕ)
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsGloballyHypoellipticSubspaceBundle models ν d_τ d_ω V σ_D ↔
      ∀ u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        HasColumnsInSubspace V u →
        IsDistributionBundle models ν d_τ u →
        IsSmoothBundle models ν d_ω (fourierMultiplierBundle σ_D u) →
        IsSmoothBundle models ν d_τ u :=
  Iff.rfl

/-- **Sharp Repaired Theorem 3.2** (`\label{theovector}`, `main.tex:502-561`,
`README.md#formalization-notes`):
for any family of active column subspaces $V_\xi \subseteq \mathbb{C}^{d_\tau \times d_\xi}$
(with active spectrum $\widehat{G}(V) = \{\xi \mid V_\xi \ne \{0\}\}$), a homogeneous bundle
operator with symbol $\sigma_D$ is globally hypoelliptic on $V$-valued bundle distributions if and
only if there exist $C > 0$ and $k \in \mathbb{R}$ such that
$m_\xi^{V}(D) \ge C \langle \xi \rangle^k$ for all but finitely many $\xi$ with $V_\xi \ne \{0\}$.
-/
theorem isGloballyHypoellipticSubspaceBundle_iff
    {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ} {dimG : ℝ} {d_τ d_ω : ℕ}
    (V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)))
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG) :
    IsGloballyHypoellipticSubspaceBundle models ν d_τ d_ω V σ_D ↔
      ∃ C > 0, ∃ k : ℝ,
        ∀ᶠ ξ in Filter.cofinite, V ξ ≠ ⊥ →
          C * TauCeti.spectralBracket ν ξ ^ k ≤ subspaceBundleSymbolMin V σ_D ξ := by
  constructor
  · intro hgh
    by_contra hnot
    obtain ⟨ξ, hξ_inj, hξ_mem, hξ_lt⟩ :=
      exists_injective_violation_seq (A_hat := {η : ι | V η ≠ ⊥}) hnot
    have hex_w : ∀ η : ι,
        ∃ w : EuclideanSpace ℂ (Fin d_τ × Fin (models η).dim),
          w ∈ V η ∧
            (V η ≠ ⊥ →
              ‖w‖ = 1 ∧
              ‖(bundleSymbolBlockMatrix σ_D η).toEuclideanLin w‖ =
                subspaceBundleSymbolMin V σ_D η) := fun η ↦ by
      by_cases hV : V η ≠ ⊥
      · obtain ⟨w, hwV, hw1, hwA⟩ := exists_unit_vec_subspaceBundleSymbolMin V σ_D η hV
        exact ⟨w, hwV, fun _ ↦ ⟨hw1, hwA⟩⟩
      · exact ⟨0, (V η).zero_mem, fun h ↦ (hV h).elim⟩
    choose w hwV hw_prop using hex_w
    let j₀ : ∀ η : ι, Fin (models η).dim := fun η ↦ ⟨0, (models η).dim_pos⟩
    classical
    let u : Fin d_τ → ∀ η : ι, Matrix (Fin (models η).dim) (Fin (models η).dim) ℂ :=
      fun i η ↦ if η ∈ Set.range ξ then singleColMatrix (j₀ η) (tupleOfBlockVec (w η) i) else 0
    have hu_seq : ∀ (i : Fin d_τ) (k : ℕ),
        u i (ξ k) = singleColMatrix (j₀ (ξ k)) (tupleOfBlockVec (w (ξ k)) i) :=
      fun i k ↦ ite_eq_left_iff.mpr fun h ↦ (h ⟨k, rfl⟩).elim
    have hu_out : ∀ (i : Fin d_τ) {η : ι}, η ∉ Set.range ξ → u i η = 0 :=
      fun i _ hη ↦ ite_eq_right_iff.mpr fun h ↦ (hη h).elim
    have hcols : HasColumnsInSubspace V u := by
      intro η c
      by_cases hη : η ∈ Set.range ξ
      · rcases hη with ⟨k, rfl⟩
        by_cases hc : c = j₀ (ξ k)
        · subst hc
          have hcol_eq :
              WithLp.toLp 2
                  (fun q : Fin d_τ × Fin (models (ξ k)).dim ↦ u q.1 (ξ k) q.2 (j₀ (ξ k))) =
                w (ξ k) := by
            ext ⟨i, a⟩
            simp [hu_seq, singleColMatrix_apply, tupleOfBlockVec]
          rw [hcol_eq]
          exact hwV (ξ k)
        · have hcol_zero :
              WithLp.toLp 2 (fun q : Fin d_τ × Fin (models (ξ k)).dim ↦ u q.1 (ξ k) q.2 c) = 0 := by
            ext ⟨i, a⟩
            simp [hu_seq, singleColMatrix_apply, hc]
          rw [hcol_zero]
          exact (V (ξ k)).zero_mem
      · have hcol_zero :
            WithLp.toLp 2 (fun q : Fin d_τ × Fin (models η).dim ↦ u q.1 η q.2 c) = 0 := by
          ext ⟨i, a⟩
          simp [hu_out i hη]
        rw [hcol_zero]
        exact (V η).zero_mem
    have hu_hs_seq : ∀ k : ℕ,
        (∑ i : Fin d_τ, TauCeti.matrixHilbertSchmidtNormSq (u i (ξ k))) = 1 := fun k ↦ by
      simp_rw [hu_seq, ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
        rectHilbertSchmidtNormSq_singleColMatrix]
      rw [norm_tupleOfBlockVec_sq, (hw_prop (ξ k) (hξ_mem k)).1, one_pow]
    have hDu_hs_seq : ∀ k : ℕ,
        (∑ r : Fin d_ω,
          TauCeti.matrixHilbertSchmidtNormSq (fourierMultiplierBundle σ_D u r (ξ k))) =
          subspaceBundleSymbolMin V σ_D (ξ k) ^ 2 := fun k ↦ by
      have hDu_eq : ∀ r : Fin d_ω,
          fourierMultiplierBundle σ_D u r (ξ k) =
            singleColMatrix (j₀ (ξ k))
              (∑ i : Fin d_τ,
                (σ_D i r (ξ k)).toEuclideanLin (tupleOfBlockVec (w (ξ k)) i)) := fun r ↦ by
        rw [fourierMultiplierBundle_apply]
        simp_rw [hu_seq, mul_singleColMatrix]
        exact sum_singleColMatrix Finset.univ (j₀ (ξ k)) _
      simp_rw [hDu_eq, ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
        rectHilbertSchmidtNormSq_singleColMatrix]
      rw [norm_bundleSymbolBlockMatrix_tupleOfBlockVec_sq, (hw_prop (ξ k) (hξ_mem k)).2]
    obtain ⟨hdist, hDu_smooth, hnot_u0⟩ :=
      counterexample_energy_properties hν hw (subspaceBundleSymbolMin_nonneg V σ_D) hξ_inj hξ_lt
        (fun s ↦ sobolevTermBundle_nonneg models ν d_τ s u)
        (fun s ↦ sobolevTermBundle_nonneg models ν d_ω s (fourierMultiplierBundle σ_D u))
        (fun s k ↦ by rw [sobolevTermBundle_apply, hu_hs_seq, mul_one])
        (fun s k ↦ by rw [sobolevTermBundle_apply, hDu_hs_seq])
        (fun s _ hη ↦ by simp [sobolevTermBundle, hu_out _ hη])
        (fun s _ hη ↦ by simp [sobolevTermBundle, fourierMultiplierBundle, hu_out _ hη])
    exact hnot_u0 (hgh u hcols hdist hDu_smooth 0)
  · rintro ⟨C, hC, k, hev⟩ u hcols _ hDu s
    have hscaled :
        Summable (fun ξ : ι ↦
          C⁻¹ ^ 2 * sobolevTermBundle models ν d_ω (s - k) (fourierMultiplierBundle σ_D u) ξ) :=
      (hDu (s - k)).mul_left (C⁻¹ ^ 2)
    have hscaled_nonneg : ∀ ξ : ι,
        0 ≤ C⁻¹ ^ 2 * sobolevTermBundle models ν d_ω (s - k) (fourierMultiplierBundle σ_D u) ξ :=
      fun ξ ↦ mul_nonneg (sq_nonneg _)
        (sobolevTermBundle_nonneg models ν d_ω (s - k) (fourierMultiplierBundle σ_D u) ξ)
    refine summable_of_eventually_cofinite_le
      (sobolevTermBundle_nonneg models ν d_τ s u) hscaled_nonneg ?_ hscaled
    filter_upwards [hev] with ξ hξ
    by_cases hV : V ξ ≠ ⊥
    · rw [sobolevTermBundle_apply, sobolevTermBundle_apply]
      exact sobolev_term_le_of_lower_bound (hν ξ) hC
        (Finset.sum_nonneg fun i _ ↦ TauCeti.matrixHilbertSchmidtNormSq_nonneg _)
        (hξ hV) (sq_subspaceBundleSymbolMin_mul_sum_hs_le V σ_D hcols ξ)
    · have hVbot : V ξ = ⊥ := not_ne_iff.mp hV
      have hu_zero : ∀ i : Fin d_τ, u i ξ = 0 := fun i ↦ by
        ext a c
        have hcol : WithLp.toLp 2 (fun q : Fin d_τ × Fin (models ξ).dim ↦ u q.1 ξ q.2 c) = 0 := by
          simpa [hVbot] using hcols ξ c
        have := congrArg (fun x : EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim) ↦ x (i, a)) hcol
        simpa using this
      have hzero : sobolevTermBundle models ν d_τ s u ξ = 0 := by
        simp [sobolevTermBundle, hu_zero]
      rw [hzero]; exact hscaled_nonneg ξ

/-- **Sharp Theorem 3.2 for $K$-equivariant homogeneous vector bundles** (`\label{theovector}`,
`main.tex:379, 502-561`, `README.md#formalization-notes`): specializing
`isGloballyHypoellipticSubspaceBundle_iff`
directly to the $K$-equivariant Fourier subspace `tauEquivariantSubspace B_E τ (models ξ)` from
`HomogeneousVectorBundles.lean`. -/
theorem isGloballyHypoellipticTauEquivariant_iff
    {K : Subgroup G} {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ} {dimG : ℝ} {d_τ d_ω : ℕ}
    (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀) (τ : Representation ℂ K E₀)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG) :
    IsGloballyHypoellipticSubspaceBundle models ν d_τ d_ω
        (fun ξ ↦ tauEquivariantSubspace B_E τ (models ξ)) σ_D ↔
      ∃ C > 0, ∃ k : ℝ,
        ∀ᶠ ξ in Filter.cofinite, tauEquivariantSubspace B_E τ (models ξ) ≠ ⊥ →
          C * TauCeti.spectralBracket ν ξ ^ k ≤
            subspaceBundleSymbolMin (fun ξ ↦ tauEquivariantSubspace B_E τ (models ξ)) σ_D ξ :=
  isGloballyHypoellipticSubspaceBundle_iff
    (fun ξ ↦ tauEquivariantSubspace B_E τ (models ξ)) σ_D hν hw

/-- **Theorem 3.2 (unconstrained-column case)** (`\label{theovector}`, `main.tex:502-561`, proof
`main.tex:654-712`): for bundle distributions supported on $\widehat{G}(E)$ without column
restrictions (such as when $K = \{e_G\}$ or $V_\xi = \mathbb{C}^{d_\tau \times d_\xi}$ for all
$\xi \in \widehat{G}(E)$), global hypoellipticity is equivalent to
$m_\xi(D) \ge C \langle \xi \rangle^k$ cofinitely on $\widehat{G}(E)$. Deduced directly from
`isGloballyHypoellipticSubspaceBundle_iff` with `V ξ = if ξ ∈ G_hat_E then ⊤ else ⊥`
(see `README.md#formalization-notes` for general $K \ne \{e_G\}$). -/
theorem isGloballyHypoellipticBundle_iff
    {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ} {dimG : ℝ} {d_τ d_ω : ℕ}
    [Nonempty (Fin d_τ)] (G_hat_E : Set ι)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG) :
    IsGloballyHypoellipticBundle models ν d_τ d_ω G_hat_E σ_D ↔
      ∃ C > 0, ∃ k : ℝ,
        ∀ᶠ ξ in Filter.cofinite, ξ ∈ G_hat_E →
          C * TauCeti.spectralBracket ν ξ ^ k ≤ bundleSymbolMin σ_D ξ := by
  classical
  let V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim)) :=
    fun ξ ↦ if ξ ∈ G_hat_E then ⊤ else ⊥
  have hV_ne : ∀ ξ : ι, V ξ ≠ ⊥ ↔ ξ ∈ G_hat_E := fun ξ ↦ by
    dsimp only [V]
    split_ifs with hξ
    · have : Nonempty (Fin d_τ × Fin (models ξ).dim) :=
        ⟨(Classical.arbitrary (Fin d_τ), ⟨0, (models ξ).dim_pos⟩)⟩
      exact ⟨fun _ ↦ hξ, fun _ ↦ top_ne_bot⟩
    · simp [hξ]
  have hcols_iff :
      ∀ u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        HasColumnsInSubspace V u ↔ IsSupportedOnG G_hat_E u := fun u ↦ by
    constructor
    · intro h ξ hξ i
      ext a c
      have hcol : WithLp.toLp 2 (fun q : Fin d_τ × Fin (models ξ).dim ↦ u q.1 ξ q.2 c) = 0 := by
        simpa [V, hξ] using h ξ c
      have := congrArg (fun x : EuclideanSpace ℂ (Fin d_τ × Fin (models ξ).dim) ↦ x (i, a)) hcol
      simpa using this
    · intro h ξ c
      dsimp only [V]
      split_ifs with hξ
      · exact Submodule.mem_top
      · have hcol : WithLp.toLp 2 (fun q : Fin d_τ × Fin (models ξ).dim ↦ u q.1 ξ q.2 c) = 0 := by
          ext ⟨i, a⟩; simp [h ξ hξ i]
        rw [hcol]; exact Submodule.zero_mem ⊥
  have hmin_eq : ∀ ξ : ι, ξ ∈ G_hat_E → subspaceBundleSymbolMin V σ_D ξ = bundleSymbolMin σ_D ξ :=
    fun ξ hξ ↦ by
      have hne : V ξ ≠ ⊥ := (hV_ne ξ).mpr hξ
      have : Nonempty (Fin d_τ × Fin (models ξ).dim) :=
        ⟨(Classical.arbitrary (Fin d_τ), ⟨0, (models ξ).dim_pos⟩)⟩
      apply le_antisymm
      · rw [bundleSymbolMin_def, le_smallestSingularValue_iff (bundleSymbolBlockMatrix σ_D ξ)]
        intro w
        exact subspaceBundleSymbolMin_mul_norm_le V σ_D ξ (by simp [V, hξ])
      · rw [le_subspaceBundleSymbolMin_iff V σ_D ξ hne]
        intro w _
        rw [bundleSymbolMin_def]
        exact smallestSingularValue_mul_norm_le (bundleSymbolBlockMatrix σ_D ξ) w
  have hgh_iff :
      IsGloballyHypoellipticBundle models ν d_τ d_ω G_hat_E σ_D ↔
        IsGloballyHypoellipticSubspaceBundle models ν d_τ d_ω V σ_D := by
    constructor <;> intro h u hu hdist hDu
    · exact h u ((hcols_iff u).mp hu) hdist hDu
    · exact h u ((hcols_iff u).mpr hu) hdist hDu
  rw [hgh_iff, isGloballyHypoellipticSubspaceBundle_iff V σ_D hν hw]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [hV_ne ξ]
  exact ⟨fun h hξ ↦ by rw [← hmin_eq ξ hξ]; exact h hξ,
    fun h hξ ↦ by rw [hmin_eq ξ hξ]; exact h hξ⟩

end BundleSobolevAndTheorem32

/-! ### 2. Homogeneous Spaces $M = G/K$, Remark 3.2, and Corollary 3.1 -/

section HomogeneousSpacesAndCorollary31

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- The upper-left $d \times \min(d, d_K)$ block $[A]_{d \times d_K}$ of a square matrix
$A \in \mathbb{C}^{d \times d}$ (equation (3.9), `main.tex:580-582`). -/
def upperLeftBlock {d : ℕ} (d_K : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin (min d d_K)) ℂ :=
  fun i j ↦ A i (Fin.castLE (min_le_left d d_K) j)

/-- Entrywise evaluation of `upperLeftBlock`. -/
@[simp, grind =]
theorem upperLeftBlock_apply {d : ℕ} (d_K : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (i : Fin d) (j : Fin (min d d_K)) :
    upperLeftBlock d_K A i j = A i (Fin.castLE (min_le_left d d_K) j) := by
  rfl

/-- Top $\min(d, d_K) \times d$ submatrix of a matrix $U \in \mathbb{C}^{d \times d}$
(`main.tex:723-725`). -/
def topRowsBlock {d : ℕ} (d_K : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (min d d_K)) (Fin d) ℂ :=
  fun i j ↦ U (Fin.castLE (min_le_left d d_K) i) j

/-- Zero-padding of a $\min(d, d_K) \times d$ matrix by zeros in the bottom $d - \min(d, d_K)$
rows (`main.tex:743-749`). -/
def padBottomRows {d d_K : ℕ} (V : Matrix (Fin (min d d_K)) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ if h : (i : ℕ) < d_K then V ⟨i.1, lt_min i.2 h⟩ j else 0

private lemma sum_fin_min_eq_sum_fin_of_ge_zero {α : Type*} [AddCommMonoid α] {d d_K : ℕ}
    (f : Fin d → α) (hf : ∀ i : Fin d, d_K ≤ (i : ℕ) → f i = 0) :
    (∑ r : Fin (min d d_K), f (Fin.castLE (min_le_left d d_K) r)) = ∑ i : Fin d, f i := by
  let emb : Fin (min d d_K) ↪ Fin d := Fin.castLEEmb (min_le_left d d_K)
  change (∑ r : Fin (min d d_K), f (emb r)) = ∑ i : Fin d, f i
  rw [← Finset.sum_map Finset.univ emb]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hf i ?_
  by_contra hlt; apply hi; rw [Finset.mem_map]
  exact ⟨⟨i.1, lt_min i.2 (not_le.mp hlt)⟩, Finset.mem_univ _, rfl⟩

private lemma mul_eq_upperLeftBlock_mul_topRowsBlock {d d_K : ℕ}
    (A U : Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ i j : Fin d, d_K ≤ (i : ℕ) → U i j = 0) :
    A * U = upperLeftBlock d_K A * topRowsBlock d_K U := by
  ext a b; simp only [Matrix.mul_apply, upperLeftBlock_apply, topRowsBlock]
  exact (sum_fin_min_eq_sum_fin_of_ge_zero (fun i ↦ A a i * U i b)
    (fun i hi ↦ by simp [hU i b hi])).symm

private lemma rectHilbertSchmidtNormSq_topRowsBlock_eq {d d_K : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ i j : Fin d, d_K ≤ (i : ℕ) → U i j = 0) :
    rectHilbertSchmidtNormSq (topRowsBlock d_K U) = TauCeti.matrixHilbertSchmidtNormSq U := by
  rw [rectHilbertSchmidtNormSq_def, TauCeti.matrixHilbertSchmidtNormSq_def]
  exact sum_fin_min_eq_sum_fin_of_ge_zero (fun i ↦ ∑ j : Fin d, ‖U i j‖ ^ 2)
    (fun i hi ↦ by simp [hU i _ hi])

/-- Frequency and row-support condition for lifted distributions $u \in \mathcal{D}'(M)$ on a
compact homogeneous space $M = G/K$ (`main.tex:563-570, 721, 752`). -/
def IsFirstRowsSupported {models : ι → TauCeti.IrrepModel ℂ G}
    (d_K : ι → ℕ) (M_hat : Set ι)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  (∀ ξ ∉ M_hat, u ξ = 0) ∧
    ∀ (ξ : ι) (i j : Fin (models ξ).dim), d_K ξ ≤ (i : ℕ) → u ξ i j = 0

/-- Unfolding of `IsFirstRowsSupported`. -/
@[simp, grind =]
theorem isFirstRowsSupported_iff {models : ι → TauCeti.IrrepModel ℂ G}
    (d_K : ι → ℕ) (M_hat : Set ι)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsFirstRowsSupported d_K M_hat u ↔
      (∀ ξ ∉ M_hat, u ξ = 0) ∧
        ∀ (ξ : ι) (i j : Fin (models ξ).dim), d_K ξ ≤ (i : ℕ) → u ξ i j = 0 :=
  Iff.rfl

/-- Active first-rows subspace in `EuclideanSpace ℂ (Fin 1 × Fin d)` of vectors supported on the
first `d_K` coordinates (`main.tex:721`). -/
def firstRowsSubspace (d d_K : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin 1 × Fin d)) where
  carrier := {w | ∀ (i : Fin 1) (a : Fin d), d_K ≤ (a : ℕ) → w (i, a) = 0}
  zero_mem' := by intro i a _; rfl
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂ i a ha
    simp [hw₁ i a ha, hw₂ i a ha]
  smul_mem' := by
    intro c w hw i a ha
    simp [hw i a ha]

/-- Membership characterization of `firstRowsSubspace`. -/
@[simp, grind =]
theorem mem_firstRowsSubspace_iff {d d_K : ℕ}
    (w : EuclideanSpace ℂ (Fin 1 × Fin d)) :
    w ∈ firstRowsSubspace d d_K ↔ ∀ (i : Fin 1) (a : Fin d), d_K ≤ (a : ℕ) → w (i, a) = 0 :=
  Iff.rfl

/-- Upper-left block Hilbert–Schmidt lower bound in the proof of Corollary 3.1
(`main.tex:723-725`). -/
theorem sq_smallestSingularValue_upperLeftBlock_mul_hs_le
    {models : ι → TauCeti.IrrepModel ℂ G}
    (d_K : ι → ℕ) (M_hat : Set ι)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    {u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ}
    (hu : IsFirstRowsSupported d_K M_hat u) (ξ : ι) :
    smallestSingularValue (upperLeftBlock (d_K ξ) (σ_D ξ)) ^ 2 *
        TauCeti.matrixHilbertSchmidtNormSq (u ξ) ≤
      TauCeti.matrixHilbertSchmidtNormSq (σ_D ξ * u ξ) := by
  rw [← rectHilbertSchmidtNormSq_topRowsBlock_eq (u ξ) (hu.2 ξ),
    ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq (σ_D ξ * u ξ),
    mul_eq_upperLeftBlock_mul_topRowsBlock (σ_D ξ) (u ξ) (hu.2 ξ)]
  exact sq_smallestSingularValue_mul_rectHilbertSchmidtNormSq_le
    (upperLeftBlock (d_K ξ) (σ_D ξ)) (topRowsBlock (d_K ξ) (u ξ))

/-- Global hypoellipticity of a Fourier multiplier $D$ on a compact homogeneous space $M = G/K$
(`main.tex:572-584, 716-770`). -/
def IsGloballyHypoellipticHomogeneous (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (M_hat : Set ι) (d_K : ι → ℕ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∀ u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
    IsFirstRowsSupported d_K M_hat u →
    IsDistributionG models ν u →
    IsSmoothG models ν (fourierMultiplierG σ_D u) →
    IsSmoothG models ν u

/-- Unfolding of `IsGloballyHypoellipticHomogeneous`. -/
@[simp, grind =]
theorem isGloballyHypoellipticHomogeneous_iff_def (models : ι → TauCeti.IrrepModel ℂ G)
    (ν : ι → ℝ) (M_hat : Set ι) (d_K : ι → ℕ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsGloballyHypoellipticHomogeneous models ν M_hat d_K σ_D ↔
      ∀ u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        IsFirstRowsSupported d_K M_hat u →
        IsDistributionG models ν u →
        IsSmoothG models ν (fourierMultiplierG σ_D u) →
        IsSmoothG models ν u :=
  Iff.rfl

/-- **Remark 3.2** (`main.tex:476-481, 717-721`): when $d_\tau = 1$, the bundle Sobolev space
$H^s(E)$ coincides with the scalar Sobolev space $H^s(G)$ on lifted functions. -/
theorem inSobolevBundle_one_iff_inSobolevG
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    InSobolevBundle models ν 1 s (fun _ ↦ u) ↔ InSobolevG models ν s u := by
  have hterm : sobolevTermBundle models ν 1 s (fun _ ↦ u) = sobolevTermG models ν s u := by
    ext ξ; simp [sobolevTermBundle_apply, sobolevTermG_apply]
  rw [inSobolevBundle_iff, inSobolevG_iff, hterm]

/-- **Corollary 3.1** (`\label{corohomo}`, `main.tex:572-584`, proof `main.tex:716-770`): a
Fourier multiplier $D : C^\infty(M) \to C^\infty(M)$ on a compact homogeneous manifold $M = G/K$
with projective lifting $\tilde{D}$ on $G$ is globally hypoelliptic if and only if there exist
$C > 0$ and $k \in \mathbb{R}$ such that
$\lambda_{\min}[[\sigma_{\tilde{D}}(\xi)]_{d_\xi \times d_\xi^K}] \ge C \langle \xi \rangle^k$
for all but finitely many $[\xi] \in \widehat{M}$. Deduced directly from the sharp repaired
Theorem 3.2 (`isGloballyHypoellipticSubspaceBundle_iff`) with $d_\tau = d_\omega = 1$ and
$V_\xi = \mathrm{firstRowsSubspace}\;d_\xi\;d_\xi^K$ on $\widehat{M}$. -/
theorem isGloballyHypoellipticHomogeneous_iff
    {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ} {dimG : ℝ}
    (M_hat : Set ι) (d_K : ι → ℕ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG)
    (hd_K : ∀ ξ ∈ M_hat, 0 < d_K ξ) :
    IsGloballyHypoellipticHomogeneous models ν M_hat d_K σ_D ↔
      ∃ C > 0, ∃ k : ℝ,
        ∀ᶠ ξ in Filter.cofinite, ξ ∈ M_hat →
          C * TauCeti.spectralBracket ν ξ ^ k ≤
            smallestSingularValue (upperLeftBlock (d_K ξ) (σ_D ξ)) := by
  classical
  let V : ∀ ξ : ι, Submodule ℂ (EuclideanSpace ℂ (Fin 1 × Fin (models ξ).dim)) :=
    fun ξ ↦ if ξ ∈ M_hat then firstRowsSubspace (models ξ).dim (d_K ξ) else ⊥
  have hV_ne : ∀ ξ : ι, V ξ ≠ ⊥ ↔ ξ ∈ M_hat := fun ξ ↦ by
    dsimp only [V]
    split_ifs with hξ
    · constructor
      · intro _; exact hξ
      · intro _ hbot
        let p₀ : Fin 1 × Fin (models ξ).dim := (0, ⟨0, (models ξ).dim_pos⟩)
        let e₀ : EuclideanSpace ℂ (Fin 1 × Fin (models ξ).dim) :=
          WithLp.toLp 2 fun q ↦ if q = p₀ then 1 else 0
        have he₀_mem : e₀ ∈ firstRowsSubspace (models ξ).dim (d_K ξ) := by
          rw [mem_firstRowsSubspace_iff]
          intro i a ha
          have hne : (i, a) ≠ p₀ := by
            intro h
            have ha0 : (a : ℕ) = 0 := congrArg (fun p : Fin 1 × Fin (models ξ).dim ↦ (p.2 : ℕ)) h
            have := hd_K ξ hξ
            omega
          change (if (i, a) = p₀ then (1 : ℂ) else 0) = 0
          simp [hne]
        rw [hbot, Submodule.mem_bot] at he₀_mem
        have h1 : e₀ p₀ = 1 := by
          change (if p₀ = p₀ then (1 : ℂ) else 0) = 1
          simp
        simp [he₀_mem] at h1
    · simp [hξ]
  have hcols_iff :
      ∀ u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        HasColumnsInSubspace V (fun _ : Fin 1 ↦ u) ↔ IsFirstRowsSupported d_K M_hat u := fun u ↦ by
    constructor
    · intro h
      refine ⟨fun ξ hξ ↦ ?_, fun ξ a c ha ↦ ?_⟩
      · ext a c
        have hcol : WithLp.toLp 2 (fun q : Fin 1 × Fin (models ξ).dim ↦ u ξ q.2 c) = 0 := by
          simpa [V, hξ] using h ξ c
        have := congrArg (fun x : EuclideanSpace ℂ (Fin 1 × Fin (models ξ).dim) ↦ x (0, a)) hcol
        simpa using this
      · by_cases hξ : ξ ∈ M_hat
        · have hmem : WithLp.toLp 2 (fun q : Fin 1 × Fin (models ξ).dim ↦ u ξ q.2 c) ∈
              firstRowsSubspace (models ξ).dim (d_K ξ) := by
            simpa [V, hξ] using h ξ c
          simpa using (mem_firstRowsSubspace_iff _).mp hmem 0 a ha
        · have hcol : WithLp.toLp 2 (fun q : Fin 1 × Fin (models ξ).dim ↦ u ξ q.2 c) = 0 := by
            simpa [V, hξ] using h ξ c
          have := congrArg (fun x : EuclideanSpace ℂ (Fin 1 × Fin (models ξ).dim) ↦ x (0, a)) hcol
          simpa using this
    · intro h ξ c
      dsimp only [V]
      split_ifs with hξ
      · rw [mem_firstRowsSubspace_iff]
        intro i a ha
        simpa using h.2 ξ a c ha
      · have hcol : WithLp.toLp 2 (fun q : Fin 1 × Fin (models ξ).dim ↦ u ξ q.2 c) = 0 := by
          ext ⟨i, a⟩
          simp [h.1 ξ hξ]
        rw [hcol]; exact Submodule.zero_mem ⊥
  have hmin_eq : ∀ ξ : ι, ξ ∈ M_hat →
      subspaceBundleSymbolMin V (fun _ _ : Fin 1 ↦ σ_D) ξ =
        smallestSingularValue (upperLeftBlock (d_K ξ) (σ_D ξ)) := fun ξ hξ ↦ by
    have hne : V ξ ≠ ⊥ := (hV_ne ξ).mpr hξ
    have : Nonempty (Fin (min (models ξ).dim (d_K ξ))) :=
      ⟨⟨0, lt_min (models ξ).dim_pos (hd_K ξ hξ)⟩⟩
    let padVec : EuclideanSpace ℂ (Fin (min (models ξ).dim (d_K ξ))) →
        EuclideanSpace ℂ (Fin 1 × Fin (models ξ).dim) := fun v ↦
      WithLp.toLp 2 fun q ↦ if h : (q.2 : ℕ) < d_K ξ then v ⟨q.2.1, lt_min q.2.2 h⟩ else 0
    have hpad_mem : ∀ v, padVec v ∈ V ξ := fun v ↦ by
      simp only [V, hξ, ↓reduceIte, mem_firstRowsSubspace_iff]
      intro i a ha
      change (if h : (a : ℕ) < d_K ξ then v ⟨a.1, lt_min a.2 h⟩ else 0) = 0
      simp [not_lt.mpr ha]
    have hpad_norm : ∀ v, ‖padVec v‖ = ‖v‖ := fun v ↦ by
      have hsq : ‖padVec v‖ ^ 2 = ‖v‖ ^ 2 := by
        simp_rw [EuclideanSpace.norm_sq_eq]
        rw [Fintype.sum_prod_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        change (∑ a : Fin (models ξ).dim,
          ‖if h : (a : ℕ) < d_K ξ then v ⟨a.1, lt_min a.2 h⟩ else 0‖ ^ 2) =
          ∑ r : Fin (min (models ξ).dim (d_K ξ)), ‖v r‖ ^ 2
        refine (sum_fin_min_eq_sum_fin_of_ge_zero (d_K := d_K ξ)
          (fun a : Fin (models ξ).dim ↦
            ‖if h : (a : ℕ) < d_K ξ then v ⟨a.1, lt_min a.2 h⟩ else 0‖ ^ 2)
          (fun a ha ↦ by simp [not_lt.mpr ha])).symm.trans ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr : (r : ℕ) < d_K ξ := lt_of_lt_of_le r.2 (min_le_right _ _)
        simp [hr]
      nlinarith [norm_nonneg (padVec v), norm_nonneg v]
    have hpad_apply : ∀ v,
        ‖(bundleSymbolBlockMatrix (fun _ _ : Fin 1 ↦ σ_D) ξ).toEuclideanLin (padVec v)‖ =
          ‖(upperLeftBlock (d_K ξ) (σ_D ξ)).toEuclideanLin v‖ := fun v ↦ by
      have hsq :
          ‖(bundleSymbolBlockMatrix (fun _ _ : Fin 1 ↦ σ_D) ξ).toEuclideanLin (padVec v)‖ ^ 2 =
            ‖(upperLeftBlock (d_K ξ) (σ_D ξ)).toEuclideanLin v‖ ^ 2 := by
        simp_rw [EuclideanSpace.norm_sq_eq]
        rw [Fintype.sum_prod_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        apply congrArg (· ^ 2)
        apply congrArg norm
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          bundleSymbolBlockMatrix_apply, upperLeftBlock_apply, Fintype.sum_prod_type,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        change (∑ b : Fin (models ξ).dim,
            σ_D ξ a b * (if h : (b : ℕ) < d_K ξ then v ⟨b.1, lt_min b.2 h⟩ else 0)) =
          ∑ r : Fin (min (models ξ).dim (d_K ξ)),
            σ_D ξ a (Fin.castLE (min_le_left _ _) r) * v r
        refine (sum_fin_min_eq_sum_fin_of_ge_zero (d_K := d_K ξ)
          (fun b : Fin (models ξ).dim ↦
            σ_D ξ a b * (if h : (b : ℕ) < d_K ξ then v ⟨b.1, lt_min b.2 h⟩ else 0))
          (fun b hb ↦ by simp [not_lt.mpr hb])).symm.trans ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr : (r : ℕ) < d_K ξ := lt_of_lt_of_le r.2 (min_le_right _ _)
        simp [hr]
      nlinarith [norm_nonneg
        ((bundleSymbolBlockMatrix (fun _ _ : Fin 1 ↦ σ_D) ξ).toEuclideanLin (padVec v)),
        norm_nonneg ((upperLeftBlock (d_K ξ) (σ_D ξ)).toEuclideanLin v)]
    apply le_antisymm
    · rw [le_smallestSingularValue_iff (upperLeftBlock (d_K ξ) (σ_D ξ))]
      intro v
      calc subspaceBundleSymbolMin V (fun _ _ : Fin 1 ↦ σ_D) ξ * ‖v‖
          = subspaceBundleSymbolMin V (fun _ _ : Fin 1 ↦ σ_D) ξ * ‖padVec v‖ := by
            rw [hpad_norm v]
        _ ≤ ‖(bundleSymbolBlockMatrix (fun _ _ : Fin 1 ↦ σ_D) ξ).toEuclideanLin (padVec v)‖ :=
            subspaceBundleSymbolMin_mul_norm_le V (fun _ _ : Fin 1 ↦ σ_D) ξ (hpad_mem v)
        _ = ‖(upperLeftBlock (d_K ξ) (σ_D ξ)).toEuclideanLin v‖ := hpad_apply v
    · rw [le_subspaceBundleSymbolMin_iff V (fun _ _ : Fin 1 ↦ σ_D) ξ hne]
      intro w hw
      let v : EuclideanSpace ℂ (Fin (min (models ξ).dim (d_K ξ))) :=
        WithLp.toLp 2 fun r ↦ w (0, Fin.castLE (min_le_left _ _) r)
      have hw_eq : padVec v = w := by
        ext ⟨i, a⟩
        fin_cases i
        change (if h : (a : ℕ) < d_K ξ then w (0, ⟨a.1, a.2⟩) else 0) = w (0, a)
        split_ifs with ha
        · rfl
        · have hmem : w ∈ firstRowsSubspace (models ξ).dim (d_K ξ) := by
            simpa [V, hξ] using hw
          exact ((mem_firstRowsSubspace_iff w).mp hmem 0 a (not_lt.mp ha)).symm
      calc smallestSingularValue (upperLeftBlock (d_K ξ) (σ_D ξ)) * ‖w‖
          = smallestSingularValue (upperLeftBlock (d_K ξ) (σ_D ξ)) * ‖v‖ := by
            rw [← hw_eq, hpad_norm v]
        _ ≤ ‖(upperLeftBlock (d_K ξ) (σ_D ξ)).toEuclideanLin v‖ :=
            smallestSingularValue_mul_norm_le (upperLeftBlock (d_K ξ) (σ_D ξ)) v
        _ = ‖(bundleSymbolBlockMatrix (fun _ _ : Fin 1 ↦ σ_D) ξ).toEuclideanLin w‖ := by
            rw [← hw_eq, hpad_apply v]
  have hmult :
      ∀ u : Fin 1 → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        fourierMultiplierBundle (fun _ _ : Fin 1 ↦ σ_D) u =
          fun _ ↦ fourierMultiplierG σ_D (u 0) := by
    intro u; ext r ξ a b; simp [fourierMultiplierBundle_apply, fourierMultiplierG_apply]
  have hgh_iff :
      IsGloballyHypoellipticHomogeneous models ν M_hat d_K σ_D ↔
        IsGloballyHypoellipticSubspaceBundle models ν 1 1 V (fun _ _ : Fin 1 ↦ σ_D) := by
    constructor
    · intro h u hcols hdist hDu
      have hu_eq : u = fun _ ↦ u 0 := by ext i; fin_cases i; rfl
      rw [hu_eq] at hcols hdist hDu ⊢
      rcases hdist with ⟨s₀, hs₀⟩
      have hdist0 : IsDistributionG models ν (u 0) :=
        (isDistributionG_iff models ν (u 0)).mpr
          ⟨s₀, (inSobolevBundle_one_iff_inSobolevG models ν s₀ (u 0)).mp hs₀⟩
      have hDu0 : IsSmoothG models ν (fourierMultiplierG σ_D (u 0)) := by
        rw [isSmoothG_iff]
        intro s
        have hs := hDu s
        rw [hmult] at hs
        exact (inSobolevBundle_one_iff_inSobolevG models ν s _).mp hs
      have hu0 := (isSmoothG_iff models ν (u 0)).mp
        (h (u 0) ((hcols_iff (u 0)).mp hcols) hdist0 hDu0)
      exact fun s ↦ (inSobolevBundle_one_iff_inSobolevG models ν s (u 0)).mpr (hu0 s)
    · intro h u hrows hdist hDu
      rw [isDistributionG_iff] at hdist
      rw [isSmoothG_iff] at hDu ⊢
      rcases hdist with ⟨s₀, hs₀⟩
      have hdist' : IsDistributionBundle models ν 1 (fun _ ↦ u) :=
        ⟨s₀, (inSobolevBundle_one_iff_inSobolevG models ν s₀ u).mpr hs₀⟩
      have hDu' :
          IsSmoothBundle models ν 1
            (fourierMultiplierBundle (fun _ _ : Fin 1 ↦ σ_D) (fun _ ↦ u)) := by
        rw [hmult]
        exact fun s ↦ (inSobolevBundle_one_iff_inSobolevG models ν s _).mpr (hDu s)
      have hu' := h (fun _ ↦ u) ((hcols_iff u).mpr hrows) hdist' hDu'
      exact fun s ↦ (inSobolevBundle_one_iff_inSobolevG models ν s u).mp (hu' s)
  rw [hgh_iff, isGloballyHypoellipticSubspaceBundle_iff V (fun _ _ : Fin 1 ↦ σ_D) hν hw]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [hV_ne ξ]
  exact ⟨fun h hξ ↦ by rw [← hmin_eq ξ hξ]; exact h hξ,
    fun h hξ ↦ by rw [hmin_eq ξ hξ]; exact h hξ⟩

/-- **Remark 3.2** (`main.tex:476-481, 717-721`): when $d_\tau = d_\omega = 1$ and
$\widehat{G}(E) = \widehat{G}$, bundle global hypoellipticity coincides with scalar group global
hypoellipticity. -/
theorem isGloballyHypoellipticBundle_one_iff_isGloballyHypoellipticG
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsGloballyHypoellipticBundle models ν 1 1 Set.univ (fun _ _ ↦ σ_D) ↔
      IsGloballyHypoellipticG models ν σ_D := by
  have hmult :
      ∀ u : Fin 1 → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        fourierMultiplierBundle (fun _ _ : Fin 1 ↦ σ_D) u =
          fun _ ↦ fourierMultiplierG σ_D (u 0) := by
    intro u; ext r ξ a b; simp [fourierMultiplierBundle_apply, fourierMultiplierG_apply]
  rw [isGloballyHypoellipticBundle_iff_def, isGloballyHypoellipticG_iff_def]
  constructor
  · intro h u hdist hDu
    rw [isDistributionG_iff] at hdist; rw [isSmoothG_iff] at hDu ⊢
    rcases hdist with ⟨s₀, hs₀⟩
    have hdist' : IsDistributionBundle models ν 1 (fun _ ↦ u) :=
      ⟨s₀, (inSobolevBundle_one_iff_inSobolevG models ν s₀ u).mpr hs₀⟩
    have hDu' :
        IsSmoothBundle models ν 1
          (fourierMultiplierBundle (fun _ _ : Fin 1 ↦ σ_D) (fun _ ↦ u)) := by
      rw [hmult]; intro s
      exact (inSobolevBundle_one_iff_inSobolevG models ν s (fourierMultiplierG σ_D u)).mpr (hDu s)
    have hsupp : IsSupportedOnG Set.univ (fun _ : Fin 1 ↦ u) := fun _ hξ ↦
      False.elim (hξ (Set.mem_univ _))
    have hu' := h (fun _ ↦ u) hsupp hdist' hDu'
    exact fun s ↦ (inSobolevBundle_one_iff_inSobolevG models ν s u).mp (hu' s)
  · intro h u _ hdist hDu
    have hu_eq : u = fun _ ↦ u 0 := by ext i; fin_cases i; rfl
    rcases hdist with ⟨s₀, hs₀⟩
    rw [hu_eq] at hs₀ ⊢
    have hdist0 : IsDistributionG models ν (u 0) :=
      (isDistributionG_iff models ν (u 0)).mpr
        ⟨s₀, (inSobolevBundle_one_iff_inSobolevG models ν s₀ (u 0)).mp hs₀⟩
    have hDu0 : IsSmoothG models ν (fourierMultiplierG σ_D (u 0)) := by
      rw [isSmoothG_iff]; intro s; have hs := hDu s; rw [hmult] at hs
      exact (inSobolevBundle_one_iff_inSobolevG models ν s (fourierMultiplierG σ_D (u 0))).mp hs
    have hu0 := (isSmoothG_iff models ν (u 0)).mp (h (u 0) hdist0 hDu0)
    exact fun s ↦ (inSobolevBundle_one_iff_inSobolevG models ν s (u 0)).mpr (hu0 s)

end HomogeneousSpacesAndCorollary31

end Papers.arxiv_2310_17288
