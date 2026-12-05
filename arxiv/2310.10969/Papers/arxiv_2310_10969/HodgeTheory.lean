module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Santa Cruz Baur, Vladimir Itskov,
   "On the spectrum of the Hodge Laplacian on sequences", arXiv:2310.10969,
   https://arxiv.org/abs/2310.10969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2310_10969.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hodge Theory on Abstract Cell Complexes

Positivity, self-adjointness, kernel and image identities for `L_n^up`, `L_n^down`, and `L_n` on
abstract cell complexes equipped with an arbitrary degree-orthogonal real inner product
`ip : GradedInnerProduct X` (Section 2.5), the orthogonal Hodge decomposition, Eckmann's harmonic
cohomology isomorphism, positive spectrum and eigenspace decompositions, diagonal-weight
specializations, and global positive weight scaling.

## Main declarations

- General degree-orthogonal inner product (`GradedInnerProduct X`, Section 2.5):
  `gradedCoboundaryOp_comp_eq_zero_iff_adjoint`, `isPositive_gradedUpLaplacian`,
  `isPositive_gradedDownLaplacian`, `isPositive_gradedHodgeLaplacian`,
  `isSelfAdjoint_gradedUpLaplacian`, `isSelfAdjoint_gradedDownLaplacian`,
  `isSelfAdjoint_gradedHodgeLaplacian`, `ker_gradedHodgeLaplacian_eq_inf_ker_laplacians`,
  `ker_gradedHodgeLaplacian_eq_inf_ker_ops`, `range_adjoint_eq_range_gradedUpLaplacian`,
  `range_gradedCoboundary_eq_range_downLaplacian`, `isOrtho_gradedBminus_gradedBplus`,
  `isOrtho_ker_gradedHodgeLaplacian_gradedBminus`, `isOrtho_ker_gradedHodgeLaplacian_gradedBplus`,
  `sup_gradedHodge_subspaces_eq_top`, `existsUnique_gradedHodge_decomposition`,
  `gradedEckmannEquiv`, `subsingleton_cohomology_iff_ker_gradedHodgeLaplacian_eq_bot`,
  `eigenspace_gradedUpLaplacian_eq_inf_gradedBplus`,
  `eigenspace_gradedDownLaplacian_eq_inf_gradedBminus`,
  `eigenspace_gradedHodgeLaplacian_eq_sup_up_down`, `gradedEigenspaceUpEquivDown`,
  `posSpectrum_gradedUpLaplacian_eq_downLaplacian_add_one`,
  `posSpectrum_gradedHodgeLaplacian_eq_up_add_down`,
  `posSpectrum_gradedHodgeLaplacian_eq_prev_up_add_next_down`.
- Diagonal positive-weight specializations (`PositiveCellWeight X`) and scaling invariance:
  `isPositive_hodgeLaplacian`, `isSelfAdjoint_hodgeLaplacian`, `eckmannEquiv`,
  `subsingleton_cohomology_iff_ker_hodgeLaplacian_eq_bot`,
  `count_posSpectrum_eq_finrank_eigenspace`,
  `posSpectrum_hodgeLaplacian_eq_up_add_down`, `coboundaryOp_adjoint_scale`,
  `hodgeLaplacian_scale`, `posSpectrum_hodgeLaplacian_scale`.

## Source correspondence

- `main.tex` (`arXiv:2310.10969`, Section 2.5):
  `\label{lemma:Laplacians}`, `\label{cor:hodge}`.

## Formalization Notes

None in the results formalized in this module; see `README.md#formalization-notes`.
-/

universe u

namespace Papers.arxiv_2310_10969

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)
open WeightedCochain (changeWeightEquiv)

private lemma range_adjoint_comp_self_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) :
    LinearMap.range (adjoint T).toLinearMap = LinearMap.range (adjoint T ∘L T).toLinearMap := by
  have h1 : (LinearMap.range (adjoint T ∘L T).toLinearMap)ᗮ = LinearMap.ker T.toLinearMap := by
    rw [(ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint.isSymmetric
      |>.orthogonal_range]
    exact ContinuousLinearMap.ker_adjoint_comp_self T
  have h2 : (LinearMap.range (adjoint T).toLinearMap)ᗮ = LinearMap.ker T.toLinearMap := by
    simpa [ContinuousLinearMap.adjoint_adjoint] using
      ContinuousLinearMap.orthogonal_range (adjoint T)
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (adjoint T).toLinearMap),
    ← Submodule.orthogonal_orthogonal (LinearMap.range (adjoint T ∘L T).toLinearMap), h1, h2]

private lemma range_self_comp_adjoint_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) :
    LinearMap.range T.toLinearMap = LinearMap.range (T ∘L adjoint T).toLinearMap := by
  simpa [ContinuousLinearMap.adjoint_adjoint] using range_adjoint_comp_self_eq (adjoint T)

private lemma eq_zero_of_add_three_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b c : E} (hsum : a + b + c = 0) (hab : ⟪a, b⟫_ℝ = 0)
    (hac : ⟪a, c⟫_ℝ = 0) : a = 0 := by
  have h0 : ⟪a, a + b + c⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
  rw [inner_add_right, inner_add_right, hab, hac, add_zero, add_zero] at h0
  exact inner_self_eq_zero.mp h0

private lemma eigenspace_eq_inf_of_annihilate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : E →L[ℝ] E} {S : Submodule ℝ E} {μ : ℝ} (hμ : 0 < μ)
    (hS : S = LinearMap.range A.toLinearMap) (hB : ∀ f ∈ S, B f = 0) :
    Module.End.eigenspace A.toLinearMap μ = Module.End.eigenspace (A + B).toLinearMap μ ⊓ S := by
  ext f; simp only [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
  change A f = μ • f ↔ A f + B f = μ • f ∧ f ∈ S
  refine ⟨fun hf ↦ ?_, fun ⟨hf, hfS⟩ ↦ by rwa [hB f hfS, add_zero] at hf⟩
  have hfS : f ∈ S := by
    rw [hS]; refine ⟨μ⁻¹ • f, ?_⟩
    change A (μ⁻¹ • f) = f; rw [map_smul, hf, smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]
  exact ⟨by rw [hf, hB f hfS, add_zero], hfS⟩

private lemma mem_eigenspace_inv_smul_of_comp_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : E →L[ℝ] E} {μ : ℝ} {f : E} (hf : A f + B f = μ • f)
    (hAB : A.comp B = 0) :
    μ⁻¹ • A f ∈ Module.End.eigenspace A.toLinearMap μ := by
  rw [Module.End.mem_eigenspace_iff]; change A (μ⁻¹ • A f) = μ • (μ⁻¹ • A f)
  have hcomp : A (B f) = 0 := by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hAB f
  rw [map_smul, show A (A f) = μ • A f by rw [← add_zero (A _), ← hcomp, ← map_add, hf, map_smul],
    smul_comm]

private lemma posSpectrum_eq_of_conj {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E →L[ℝ] E} {S : F →L[ℝ] F} (e : E ≃ₗ[ℝ] F) (he : ∀ x, e (T x) = S (e x)) :
    posSpectrum S = posSpectrum T := by
  have hconj : e.conj T.toLinearMap = S.toLinearMap := by ext y; simp [LinearEquiv.conj_apply, he]
  rw [posSpectrum_def, posSpectrum_def, ← hconj, LinearEquiv.charpoly_conj]

public section

/-- For a symmetric continuous linear endomorphism `T` on a finite-dimensional real inner product
space, the multiplicity of `μ` in `posSpectrum T` equals `finrank (eigenspace T μ)` when `μ > 0`
and `0` otherwise. -/
theorem count_posSpectrum_eq_finrank_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric) (μ : ℝ) :
    Multiset.count μ (posSpectrum T) =
      if 0 < μ then Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) else 0 := by
  classical
  rw [posSpectrum_def, Multiset.count_filter]
  split_ifs with hμ
  · have hn : Module.finrank ℝ E = Module.finrank ℝ E := rfl
    rw [hT.roots_charpoly_eq_eigenvalues hn,
      show (RCLike.ofReal ∘ hT.eigenvalues hn) = hT.eigenvalues hn from funext fun _ ↦ rfl,
      Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
      ← hT.card_filter_eigenvalues_eq hn μ]
    change Multiset.card (Multiset.filter (fun i ↦ μ = hT.eigenvalues hn i) Finset.univ.val) = _
    simp [Finset.card_def, eq_comm]
  · rfl

section GeneralInnerProduct

variable (X : AbstractCellComplex.{u}) (ip : GradedInnerProduct X)

private lemma gradedUpLaplacian_apply (n : ℤ) (f : CochainSpace X ip n) :
    gradedUpLaplacian X ip n f =
      adjoint (gradedCoboundaryOp X ip n (n + 1)) (gradedCoboundaryOp X ip n (n + 1) f) := by
  rw [gradedUpLaplacian_def, ContinuousLinearMap.comp_apply]

private lemma gradedDownLaplacian_apply (n : ℤ) (f : CochainSpace X ip n) :
    gradedDownLaplacian X ip n f =
      gradedCoboundaryOp X ip (n - 1) n (adjoint (gradedCoboundaryOp X ip (n - 1) n) f) := by
  rw [gradedDownLaplacian_def, ContinuousLinearMap.comp_apply]

private lemma gradedDownLaplacian_add_one_apply (n : ℤ) (f : CochainSpace X ip (n + 1)) :
    gradedDownLaplacian X ip (n + 1) f =
      gradedCoboundaryOp X ip n (n + 1) (adjoint (gradedCoboundaryOp X ip n (n + 1)) f) := by
  rw [gradedDownLaplacian_add_one, ContinuousLinearMap.comp_apply]

/-! ### 1. Positivity, self-adjointness, kernels, and images (`lemma:Laplacians`) -/

/-- `δ_{m,k} ∘ δ_{n,m} = 0` iff `δ_{n,m}^* ∘ δ_{m,k}^* = 0` (Section 2.5). -/
theorem gradedCoboundaryOp_comp_eq_zero_iff_adjoint (n m k : ℤ) :
    (gradedCoboundaryOp X ip m k).comp (gradedCoboundaryOp X ip n m) = 0 ↔
      (adjoint (gradedCoboundaryOp X ip n m)).comp (adjoint (gradedCoboundaryOp X ip m k)) = 0 := by
  rw [← ContinuousLinearMap.adjoint_comp]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    have h' := congrArg adjoint h
    simpa [ContinuousLinearMap.adjoint_adjoint] using h'

/-- The adjoint coboundary operators compose to zero: `δ_{n,m}^* ∘ δ_{m,k}^* = 0`. -/
theorem gradedCoboundaryOp_adjoint_comp_eq_zero (n m k : ℤ) :
    (adjoint (gradedCoboundaryOp X ip n m)).comp (adjoint (gradedCoboundaryOp X ip m k)) = 0 :=
  (gradedCoboundaryOp_comp_eq_zero_iff_adjoint X ip n m k).mp
    (gradedCoboundaryOp_comp_eq_zero X ip n m k)

/-- The up-Laplacian `L_n^up = δ_n^* δ_n` is positive semi-definite (`lemma:Laplacians`). -/
theorem isPositive_gradedUpLaplacian (n : ℤ) : (gradedUpLaplacian X ip n).IsPositive := by
  rw [gradedUpLaplacian_def]; exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- The down-Laplacian `L_n^down = δ_{n-1} δ_{n-1}^*` is positive semi-definite
(`lemma:Laplacians`). -/
theorem isPositive_gradedDownLaplacian (n : ℤ) : (gradedDownLaplacian X ip n).IsPositive := by
  rw [gradedDownLaplacian_def]; exact ContinuousLinearMap.isPositive_self_comp_adjoint _

/-- The Hodge Laplacian `L_n = L_n^up + L_n^down` is positive semi-definite
(`lemma:Laplacians`). -/
theorem isPositive_gradedHodgeLaplacian (n : ℤ) : (gradedHodgeLaplacian X ip n).IsPositive := by
  rw [gradedHodgeLaplacian_def]; exact ContinuousLinearMap.isPositive_hodgeLaplacian _ _

/-- The up-Laplacian `L_n^up` is self-adjoint (`lemma:Laplacians`). -/
theorem isSelfAdjoint_gradedUpLaplacian (n : ℤ) : IsSelfAdjoint (gradedUpLaplacian X ip n) :=
  (isPositive_gradedUpLaplacian X ip n).isSelfAdjoint

/-- The down-Laplacian `L_n^down` is self-adjoint (`lemma:Laplacians`). -/
theorem isSelfAdjoint_gradedDownLaplacian (n : ℤ) : IsSelfAdjoint (gradedDownLaplacian X ip n) :=
  (isPositive_gradedDownLaplacian X ip n).isSelfAdjoint

/-- The Hodge Laplacian `L_n` is self-adjoint (`lemma:Laplacians`). -/
theorem isSelfAdjoint_gradedHodgeLaplacian (n : ℤ) : IsSelfAdjoint (gradedHodgeLaplacian X ip n) :=
  (isPositive_gradedHodgeLaplacian X ip n).isSelfAdjoint

/-- The up-Laplacian `L_n^up` is symmetric as a linear endomorphism. -/
theorem isSymmetric_gradedUpLaplacian (n : ℤ) :
    (gradedUpLaplacian X ip n).toLinearMap.IsSymmetric :=
  (isSelfAdjoint_gradedUpLaplacian X ip n).isSymmetric

/-- The down-Laplacian `L_n^down` is symmetric as a linear endomorphism. -/
theorem isSymmetric_gradedDownLaplacian (n : ℤ) :
    (gradedDownLaplacian X ip n).toLinearMap.IsSymmetric :=
  (isSelfAdjoint_gradedDownLaplacian X ip n).isSymmetric

/-- The Hodge Laplacian `L_n` is symmetric as a linear endomorphism. -/
theorem isSymmetric_gradedHodgeLaplacian (n : ℤ) :
    (gradedHodgeLaplacian X ip n).toLinearMap.IsSymmetric :=
  (isSelfAdjoint_gradedHodgeLaplacian X ip n).isSymmetric

/-- `ker L_n^up = ker δ_n` for every integer degree `n`. -/
theorem ker_gradedUpLaplacian_eq_ker_coboundary (n : ℤ) :
    LinearMap.ker (gradedUpLaplacian X ip n).toLinearMap =
      LinearMap.ker (gradedCoboundaryOp X ip n (n + 1)).toLinearMap := by
  rw [gradedUpLaplacian_def]; exact ContinuousLinearMap.ker_adjoint_comp_self _

/-- `ker L_n^down = ker δ_{n-1}^*` for every integer degree `n`. -/
theorem ker_gradedDownLaplacian_eq_ker_adjoint (n : ℤ) :
    LinearMap.ker (gradedDownLaplacian X ip n).toLinearMap =
      LinearMap.ker (adjoint (gradedCoboundaryOp X ip (n - 1) n)).toLinearMap := by
  rw [gradedDownLaplacian_def]; exact ContinuousLinearMap.ker_self_comp_adjoint _

/-- `ker L_n = ker δ_{n-1}^* ⊓ ker δ_n` for every integer degree `n` (`lemma:Laplacians`). -/
theorem ker_gradedHodgeLaplacian_eq_inf_ker_ops (n : ℤ) :
    LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap =
      LinearMap.ker (adjoint (gradedCoboundaryOp X ip (n - 1) n)).toLinearMap ⊓
        LinearMap.ker (gradedCoboundaryOp X ip n (n + 1)).toLinearMap := by
  rw [gradedHodgeLaplacian_def]; exact ContinuousLinearMap.ker_hodgeLaplacian _ _

/-- `ker L_n = ker L_n^up ⊓ ker L_n^down` for every integer degree `n` (`lemma:Laplacians`). -/
theorem ker_gradedHodgeLaplacian_eq_inf_ker_laplacians (n : ℤ) :
    LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap =
      LinearMap.ker (gradedUpLaplacian X ip n).toLinearMap ⊓
        LinearMap.ker (gradedDownLaplacian X ip n).toLinearMap := by
  rw [ker_gradedHodgeLaplacian_eq_inf_ker_ops, ker_gradedUpLaplacian_eq_ker_coboundary,
    ker_gradedDownLaplacian_eq_ker_adjoint, inf_comm]

/-- `B^n_+ = im δ_n^* = im L_n^up` for every integer degree `n` (`lemma:Laplacians`). -/
theorem range_adjoint_eq_range_gradedUpLaplacian (n : ℤ) :
    gradedBplus X ip n = LinearMap.range (gradedUpLaplacian X ip n).toLinearMap := by
  rw [gradedBplus_def, gradedUpLaplacian_def]; exact range_adjoint_comp_self_eq _

/-- `im δ_m = im (δ_m δ_m^*)` for every integer degree `m` (`lemma:Laplacians`). -/
theorem range_gradedCoboundary_eq_range_downLaplacian (m : ℤ) :
    LinearMap.range (gradedCoboundaryOp X ip m (m + 1)).toLinearMap =
      LinearMap.range
        (gradedCoboundaryOp X ip m (m + 1) ∘L
          adjoint (gradedCoboundaryOp X ip m (m + 1))).toLinearMap :=
  range_self_comp_adjoint_eq (gradedCoboundaryOp X ip m (m + 1))

/-- `B^n_- = im δ_{n-1} = im L_n^down` for every integer degree `n`. -/
theorem gradedBminus_eq_range_gradedDownLaplacian (n : ℤ) :
    gradedBminus X ip n = LinearMap.range (gradedDownLaplacian X ip n).toLinearMap := by
  rw [gradedBminus_def, gradedDownLaplacian_def]; exact range_self_comp_adjoint_eq _

/-- The orthogonal complement of `B^n_- = im δ_{n-1}` is `ker δ_{n-1}^*`. -/
theorem orthogonal_gradedBminus (n : ℤ) :
    (gradedBminus X ip n)ᗮ =
      LinearMap.ker (adjoint (gradedCoboundaryOp X ip (n - 1) n)).toLinearMap := by
  rw [gradedBminus_def]; exact ContinuousLinearMap.orthogonal_range _

/-- The orthogonal complement of `B^n_+ = im δ_n^*` is `ker δ_n`. -/
theorem orthogonal_gradedBplus (n : ℤ) :
    (gradedBplus X ip n)ᗮ = LinearMap.ker (gradedCoboundaryOp X ip n (n + 1)).toLinearMap := by
  rw [gradedBplus_def]
  simpa [ContinuousLinearMap.adjoint_adjoint] using
    ContinuousLinearMap.orthogonal_range (adjoint (gradedCoboundaryOp X ip n (n + 1)))

/-! ### 2. Orthogonal Hodge decomposition (`thm:Hodge`) -/

/-- Exact and coexact subspaces are orthogonal: `B^n_- ⟂ B^n_+` (`thm:Hodge`). -/
theorem isOrtho_gradedBminus_gradedBplus (n : ℤ) :
    gradedBminus X ip n ⟂ gradedBplus X ip n := by
  rw [Submodule.isOrtho_iff_le, orthogonal_gradedBplus, gradedBminus_def]
  rintro _ ⟨g, rfl⟩; rw [LinearMap.mem_ker]
  simpa [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (gradedCoboundaryOp_comp_eq_zero X ip (n - 1) n (n + 1)) g

/-- Harmonic cochains are orthogonal to exact cochains: `ker L_n ⟂ B^n_-` (`thm:Hodge`). -/
theorem isOrtho_ker_gradedHodgeLaplacian_gradedBminus (n : ℤ) :
    LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap ⟂ gradedBminus X ip n := by
  rw [Submodule.isOrtho_iff_le, orthogonal_gradedBminus, ker_gradedHodgeLaplacian_eq_inf_ker_ops]
  exact inf_le_left

/-- Harmonic cochains are orthogonal to coexact cochains: `ker L_n ⟂ B^n_+` (`thm:Hodge`). -/
theorem isOrtho_ker_gradedHodgeLaplacian_gradedBplus (n : ℤ) :
    LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap ⟂ gradedBplus X ip n := by
  rw [Submodule.isOrtho_iff_le, orthogonal_gradedBplus, ker_gradedHodgeLaplacian_eq_inf_ker_ops]
  exact inf_le_right

/-- The three Hodge subspaces span the entire cochain space: `ker L_n ⊔ B^n_- ⊔ B^n_+ = ⊤`
(`thm:Hodge`). -/
theorem sup_gradedHodge_subspaces_eq_top (n : ℤ) :
    LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap ⊔
      gradedBminus X ip n ⊔ gradedBplus X ip n = ⊤ := by
  have horth : (gradedBminus X ip n ⊔ gradedBplus X ip n)ᗮ =
      LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap := by
    rw [← Submodule.inf_orthogonal, orthogonal_gradedBminus, orthogonal_gradedBplus,
      ker_gradedHodgeLaplacian_eq_inf_ker_ops]
  have htop := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    (K := gradedBminus X ip n ⊔ gradedBplus X ip n)
  rwa [horth, sup_comm, ← sup_assoc] at htop

/-- Every `n`-cochain `f ∈ C^n(X)` admits a unique decomposition `f = h + b_- + b_+` into
harmonic, exact, and coexact components (`thm:Hodge`). -/
theorem existsUnique_gradedHodge_decomposition (n : ℤ) (f : CochainSpace X ip n) :
    ∃! t : (LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap) ×
        (gradedBminus X ip n) × (gradedBplus X ip n),
      f = t.1.1 + t.2.1.1 + t.2.2.1 := by
  have hmem : f ∈ LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap ⊔
      gradedBminus X ip n ⊔ gradedBplus X ip n := by
    rw [sup_gradedHodge_subspaces_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, c, hc, huc⟩
  rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, hab⟩
  refine ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, (hab ▸ huc).symm, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ hEq
  have hdiff : (a' - a) + (b' - b) + (c' - c) = 0 := by
    have h1 := sub_eq_zero.mpr (hEq.symm.trans (hab ▸ huc).symm)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  have hda := Submodule.sub_mem _ ha' ha; have hdb := Submodule.sub_mem _ hb' hb
  have hdc := Submodule.sub_mem _ hc' hc
  have haEq : a' = a := sub_eq_zero.mp <| eq_zero_of_add_three_eq_zero hdiff
    ((isOrtho_ker_gradedHodgeLaplacian_gradedBminus X ip n).inner_eq hda hdb)
    ((isOrtho_ker_gradedHodgeLaplacian_gradedBplus X ip n).inner_eq hda hdc)
  have hbEq : b' = b := sub_eq_zero.mp <| eq_zero_of_add_three_eq_zero
    (by simpa [add_assoc, add_comm, add_left_comm] using hdiff)
    ((isOrtho_ker_gradedHodgeLaplacian_gradedBminus X ip n).symm.inner_eq hdb hda)
    ((isOrtho_gradedBminus_gradedBplus X ip n).inner_eq hdb hdc)
  have hcEq : c' = c := sub_eq_zero.mp <| eq_zero_of_add_three_eq_zero
    (by simpa [add_assoc, add_comm, add_left_comm] using hdiff)
    ((isOrtho_ker_gradedHodgeLaplacian_gradedBplus X ip n).symm.inner_eq hdc hda)
    ((isOrtho_gradedBminus_gradedBplus X ip n).symm.inner_eq hdc hdb)
  subst haEq hbEq hcEq; rfl

/-! ### 3. Eckmann's harmonic cohomology isomorphism (`thm:Erckmann`) -/

/-- Every harmonic cochain maps under `CochainSpace.toFunLinearEquiv` into
`ker (rawCoboundary X n (n + 1))`. -/
theorem toFunLinearEquiv_mem_ker_rawCoboundary_graded (n : ℤ)
    {h : CochainSpace X ip n} (hh : h ∈ LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap) :
    CochainSpace.toFunLinearEquiv X ip n h ∈ LinearMap.ker (rawCoboundary X n (n + 1)) := by
  rw [ker_gradedHodgeLaplacian_eq_inf_ker_ops] at hh
  have hδ : gradedCoboundaryOp X ip n (n + 1) h = 0 := LinearMap.mem_ker.mp hh.2
  rw [LinearMap.mem_ker, ← toFunLinearEquiv_gradedCoboundaryOp X ip n (n + 1) h, hδ, map_zero]

private noncomputable def gradedEckmannMap (n : ℤ) :
    LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap →ₗ[ℝ] Cohomology X n where
  toFun h := Submodule.Quotient.mk
    ⟨CochainSpace.toFunLinearEquiv X ip n h.1,
      toFunLinearEquiv_mem_ker_rawCoboundary_graded X ip n h.2⟩
  map_add' h₁ h₂ := by
    rw [← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (map_add (CochainSpace.toFunLinearEquiv X ip n) h₁.1 h₂.1))
  map_smul' c h := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (map_smul (CochainSpace.toFunLinearEquiv X ip n) c h.1))

/-- Eckmann's isomorphism between harmonic `n`-cochains `ker L_n` and `n`-th cohomology
`H^n(X)` for an arbitrary degree-orthogonal inner product `ip` (`thm:Erckmann`). -/
noncomputable def gradedEckmannEquiv (n : ℤ) :
    LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap ≃ₗ[ℝ] Cohomology X n :=
  LinearEquiv.ofBijective (gradedEckmannMap X ip n) <| by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro h hh
      rw [LinearMap.mem_ker] at hh
      change Submodule.Quotient.mk (⟨CochainSpace.toFunLinearEquiv X ip n h.1, _⟩ :
        LinearMap.ker (rawCoboundary X n (n + 1))) = 0 at hh
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hh
      rcases hh with ⟨g, hg⟩
      have hB : h.1 ∈ gradedBminus X ip n := by
        rw [gradedBminus_def]
        refine ⟨(CochainSpace.toFunLinearEquiv X ip (n - 1)).symm g,
          (CochainSpace.toFunLinearEquiv X ip n).injective ?_⟩
        change CochainSpace.toFunLinearEquiv X ip n (gradedCoboundaryOp X ip (n - 1) n _) = _
        rw [toFunLinearEquiv_gradedCoboundaryOp, LinearEquiv.apply_symm_apply]; exact hg
      exact Subtype.ext <| inner_self_eq_zero.mp <|
        (isOrtho_ker_gradedHodgeLaplacian_gradedBminus X ip n).inner_eq h.2 hB
    · intro q
      refine Submodule.Quotient.induction_on _ q fun c ↦ ?_
      let f : CochainSpace X ip n := (CochainSpace.toFunLinearEquiv X ip n).symm c.1
      have hf_ker : f ∈ LinearMap.ker (gradedCoboundaryOp X ip n (n + 1)).toLinearMap := by
        rw [LinearMap.mem_ker]
        apply (CochainSpace.toFunLinearEquiv X ip (n + 1)).injective; rw [map_zero]
        change CochainSpace.toFunLinearEquiv X ip (n + 1) (gradedCoboundaryOp X ip n (n + 1) f) = 0
        rw [toFunLinearEquiv_gradedCoboundaryOp, LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.mp c.2
      rcases (existsUnique_gradedHodge_decomposition X ip n f).exists with ⟨⟨h, b, d⟩, hdecomp⟩
      have hd_zero : d.1 = 0 := by
        have h_orth : f ∈ (gradedBplus X ip n)ᗮ := by rw [orthogonal_gradedBplus]; exact hf_ker
        have hinner := (Submodule.mem_orthogonal (gradedBplus X ip n) f).mp h_orth d.1 d.2
        rw [hdecomp, inner_add_right, inner_add_right,
          (isOrtho_ker_gradedHodgeLaplacian_gradedBplus X ip n).symm.inner_eq d.2 h.2,
          (isOrtho_gradedBminus_gradedBplus X ip n).symm.inner_eq d.2 b.2,
          zero_add, zero_add] at hinner
        exact inner_self_eq_zero.mp hinner
      refine ⟨h, ?_⟩
      change Submodule.Quotient.mk (⟨CochainSpace.toFunLinearEquiv X ip n h.1, _⟩ :
        LinearMap.ker (rawCoboundary X n (n + 1))) = Submodule.Quotient.mk c
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      have hb : b.1 ∈ LinearMap.range (gradedCoboundaryOp X ip (n - 1) n).toLinearMap := by
        rw [← gradedBminus_def]; exact b.2
      rcases hb with ⟨g, hg⟩
      refine ⟨-(CochainSpace.toFunLinearEquiv X ip (n - 1) g), ?_⟩
      change rawCoboundary X (n - 1) n (-(CochainSpace.toFunLinearEquiv X ip (n - 1) g)) =
        CochainSpace.toFunLinearEquiv X ip n h.1 - c.1
      rw [map_neg, ← toFunLinearEquiv_gradedCoboundaryOp,
        show gradedCoboundaryOp X ip (n - 1) n g = b.1 from hg,
        ← LinearEquiv.apply_symm_apply (CochainSpace.toFunLinearEquiv X ip n) c.1,
        show (CochainSpace.toFunLinearEquiv X ip n).symm c.1 = h.1 + b.1 by
          simpa [hd_zero] using hdecomp,
        map_add]; abel

@[simp]
theorem gradedEckmannEquiv_apply (n : ℤ)
    (h : LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap) :
    gradedEckmannEquiv X ip n h = Submodule.Quotient.mk
      ⟨CochainSpace.toFunLinearEquiv X ip n h.1,
        toFunLinearEquiv_mem_ker_rawCoboundary_graded X ip n h.2⟩ := by
  rfl

/-- Cohomology `H^n(X)` vanishes iff the harmonic space `ker L_n` is trivial. -/
theorem subsingleton_cohomology_iff_ker_gradedHodgeLaplacian_eq_bot (n : ℤ) :
    Subsingleton (Cohomology X n) ↔
      LinearMap.ker (gradedHodgeLaplacian X ip n).toLinearMap = ⊥ := by
  rw [(gradedEckmannEquiv X ip n).toEquiv.subsingleton_congr.symm,
    Submodule.subsingleton_iff_eq_bot]

/-! ### 4. Spectral and eigenspace decomposition (`cor:hodge`) -/

/-- `L_n^up ∘ L_n^down = 0`. -/
theorem gradedUpLaplacian_comp_gradedDownLaplacian_eq_zero (n : ℤ) :
    (gradedUpLaplacian X ip n).comp (gradedDownLaplacian X ip n) = 0 := by
  ext f ξ
  have h := DFunLike.congr_fun (gradedCoboundaryOp_comp_eq_zero X ip (n - 1) n (n + 1))
    (adjoint (gradedCoboundaryOp X ip (n - 1) n) f)
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h ⊢
  rw [gradedUpLaplacian_apply, gradedDownLaplacian_apply, h, map_zero]

/-- `L_n^down ∘ L_n^up = 0`. -/
theorem gradedDownLaplacian_comp_gradedUpLaplacian_eq_zero (n : ℤ) :
    (gradedDownLaplacian X ip n).comp (gradedUpLaplacian X ip n) = 0 := by
  ext f ξ
  have h := DFunLike.congr_fun (gradedCoboundaryOp_adjoint_comp_eq_zero X ip (n - 1) n (n + 1))
    (gradedCoboundaryOp X ip n (n + 1) f)
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h ⊢
  rw [gradedDownLaplacian_apply, gradedUpLaplacian_apply, h, map_zero]

/-- For `μ > 0`, the `μ`-eigenspace of `L_n^up` equals `E_μ^n ∩ B^n_+` (`cor:hodge`). -/
theorem eigenspace_gradedUpLaplacian_eq_inf_gradedBplus (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (gradedUpLaplacian X ip n).toLinearMap μ =
      Module.End.eigenspace (gradedHodgeLaplacian X ip n).toLinearMap μ ⊓ gradedBplus X ip n := by
  rw [gradedHodgeLaplacian_eq_up_add_down]
  refine eigenspace_eq_inf_of_annihilate hμ (range_adjoint_eq_range_gradedUpLaplacian X ip n)
    fun f hf ↦ LinearMap.mem_ker.mp ?_
  rw [ker_gradedDownLaplacian_eq_ker_adjoint, ← orthogonal_gradedBminus]
  exact (isOrtho_gradedBminus_gradedBplus X ip n).symm hf

/-- For `μ > 0`, the `μ`-eigenspace of `L_n^down` equals `E_μ^n ∩ B^n_-` (`cor:hodge`). -/
theorem eigenspace_gradedDownLaplacian_eq_inf_gradedBminus (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (gradedDownLaplacian X ip n).toLinearMap μ =
      Module.End.eigenspace (gradedHodgeLaplacian X ip n).toLinearMap μ ⊓
        gradedBminus X ip n := by
  rw [gradedHodgeLaplacian_eq_up_add_down, add_comm]
  refine eigenspace_eq_inf_of_annihilate hμ (gradedBminus_eq_range_gradedDownLaplacian X ip n)
    fun f hf ↦ LinearMap.mem_ker.mp ?_
  rw [ker_gradedUpLaplacian_eq_ker_coboundary, ← orthogonal_gradedBplus]
  exact (isOrtho_gradedBminus_gradedBplus X ip n) hf

/-- For `μ > 0`, the `μ`-eigenspaces of `L_n^up` and `L_n^down` are orthogonal. -/
theorem isOrtho_eigenspace_gradedUp_down (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (gradedUpLaplacian X ip n).toLinearMap μ ⟂
      Module.End.eigenspace (gradedDownLaplacian X ip n).toLinearMap μ := by
  rw [eigenspace_gradedUpLaplacian_eq_inf_gradedBplus X ip n hμ,
    eigenspace_gradedDownLaplacian_eq_inf_gradedBminus X ip n hμ]
  exact (isOrtho_gradedBminus_gradedBplus X ip n).symm.mono inf_le_right inf_le_right

/-- For `μ > 0`, the `μ`-eigenspaces of `L_n^up` and `L_n^down` are disjoint. -/
theorem disjoint_eigenspace_gradedUp_down (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Disjoint (Module.End.eigenspace (gradedUpLaplacian X ip n).toLinearMap μ)
      (Module.End.eigenspace (gradedDownLaplacian X ip n).toLinearMap μ) :=
  (isOrtho_eigenspace_gradedUp_down X ip n hμ).disjoint

/-- For `μ > 0`, the `μ`-eigenspace of `L_n` splits as the sum of the `μ`-eigenspaces of
`L_n^up` and `L_n^down`. -/
theorem eigenspace_gradedHodgeLaplacian_eq_sup_up_down (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (gradedHodgeLaplacian X ip n).toLinearMap μ =
      Module.End.eigenspace (gradedUpLaplacian X ip n).toLinearMap μ ⊔
        Module.End.eigenspace (gradedDownLaplacian X ip n).toLinearMap μ := by
  apply le_antisymm
  · intro f hf
    have hf' : gradedUpLaplacian X ip n f + gradedDownLaplacian X ip n f = μ • f := by
      rw [← gradedHodgeLaplacian_apply]; exact Module.End.mem_eigenspace_iff.mp hf
    refine Submodule.mem_sup.mpr ⟨_,
      mem_eigenspace_inv_smul_of_comp_zero hf'
        (gradedUpLaplacian_comp_gradedDownLaplacian_eq_zero X ip n), _,
      mem_eigenspace_inv_smul_of_comp_zero (by rwa [add_comm] at hf')
        (gradedDownLaplacian_comp_gradedUpLaplacian_eq_zero X ip n), ?_⟩
    rw [← smul_add, hf', smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]
  · refine sup_le ?_ ?_
    · rw [eigenspace_gradedUpLaplacian_eq_inf_gradedBplus X ip n hμ]; exact inf_le_left
    · rw [eigenspace_gradedDownLaplacian_eq_inf_gradedBminus X ip n hμ]; exact inf_le_left

/-- For `μ > 0`, the coboundary `δ_{n,n+1}` and rescaled adjoint `μ⁻¹ • δ_{n,n+1}^*` induce a
linear isomorphism `E_μ^{n,+} ≃ₗ[ℝ] E_μ^{n+1,-}` (`cor:hodge`). -/
noncomputable def gradedEigenspaceUpEquivDown (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (gradedUpLaplacian X ip n).toLinearMap μ ≃ₗ[ℝ]
      Module.End.eigenspace (gradedDownLaplacian X ip (n + 1)).toLinearMap μ where
  toFun f := ⟨gradedCoboundaryOp X ip n (n + 1) f.1, by
    rw [Module.End.mem_eigenspace_iff]
    change gradedDownLaplacian X ip (n + 1) (gradedCoboundaryOp X ip n (n + 1) f.1) = _
    rw [gradedDownLaplacian_add_one_apply, ← gradedUpLaplacian_apply,
      show gradedUpLaplacian X ip n f.1 = μ • f.1 from Module.End.mem_eigenspace_iff.mp f.2,
      map_smul]⟩
  invFun g := ⟨μ⁻¹ • adjoint (gradedCoboundaryOp X ip n (n + 1)) g.1, by
    rw [Module.End.mem_eigenspace_iff]
    change gradedUpLaplacian X ip n (μ⁻¹ • adjoint (gradedCoboundaryOp X ip n (n + 1)) g.1) = _
    rw [map_smul, gradedUpLaplacian_apply, ← gradedDownLaplacian_add_one_apply,
      show gradedDownLaplacian X ip (n + 1) g.1 = μ • g.1 from Module.End.mem_eigenspace_iff.mp g.2,
      map_smul, smul_comm]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv f := Subtype.ext <| by
    change μ⁻¹ • adjoint (gradedCoboundaryOp X ip n (n + 1))
      (gradedCoboundaryOp X ip n (n + 1) f.1) = f.1
    rw [← gradedUpLaplacian_apply,
      show gradedUpLaplacian X ip n f.1 = μ • f.1 from Module.End.mem_eigenspace_iff.mp f.2,
      smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]
  right_inv g := Subtype.ext <| by
    change gradedCoboundaryOp X ip n (n + 1)
      (μ⁻¹ • adjoint (gradedCoboundaryOp X ip n (n + 1)) g.1) = g.1
    rw [map_smul, ← gradedDownLaplacian_add_one_apply,
      show gradedDownLaplacian X ip (n + 1) g.1 = μ • g.1 from Module.End.mem_eigenspace_iff.mp g.2,
      smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]

@[simp]
theorem gradedEigenspaceUpEquivDown_apply (n : ℤ) {μ : ℝ} (hμ : 0 < μ)
    (f : Module.End.eigenspace (gradedUpLaplacian X ip n).toLinearMap μ) :
    (gradedEigenspaceUpEquivDown X ip n hμ f : CochainSpace X ip (n + 1)) =
      gradedCoboundaryOp X ip n (n + 1) f.1 := by
  rfl

@[simp]
theorem gradedEigenspaceUpEquivDown_symm_apply (n : ℤ) {μ : ℝ} (hμ : 0 < μ)
    (g : Module.End.eigenspace (gradedDownLaplacian X ip (n + 1)).toLinearMap μ) :
    ((gradedEigenspaceUpEquivDown X ip n hμ).symm g : CochainSpace X ip n) =
      μ⁻¹ • adjoint (gradedCoboundaryOp X ip n (n + 1)) g.1 := by
  rfl

/-- Adjacent-degree positive spectrum identity: `Spec_*(L_n^up) = Spec_*(L_{n+1}^down)`
(`cor:hodge`). -/
theorem posSpectrum_gradedUpLaplacian_eq_downLaplacian_add_one (n : ℤ) :
    posSpectrum (gradedUpLaplacian X ip n) = posSpectrum (gradedDownLaplacian X ip (n + 1)) := by
  ext μ
  rw [count_posSpectrum_eq_finrank_eigenspace (isSymmetric_gradedUpLaplacian X ip n),
    count_posSpectrum_eq_finrank_eigenspace (isSymmetric_gradedDownLaplacian X ip (n + 1))]
  split_ifs with hμ
  · exact (gradedEigenspaceUpEquivDown X ip n hμ).finrank_eq
  · rfl

/-- Positive spectrum splitting `Spec_*(L_n) = Spec_*(L_n^up) + Spec_*(L_n^down)` (`cor:hodge`). -/
theorem posSpectrum_gradedHodgeLaplacian_eq_up_add_down (n : ℤ) :
    posSpectrum (gradedHodgeLaplacian X ip n) =
      posSpectrum (gradedUpLaplacian X ip n) + posSpectrum (gradedDownLaplacian X ip n) := by
  ext μ
  rw [Multiset.count_add,
    count_posSpectrum_eq_finrank_eigenspace (isSymmetric_gradedHodgeLaplacian X ip n),
    count_posSpectrum_eq_finrank_eigenspace (isSymmetric_gradedUpLaplacian X ip n),
    count_posSpectrum_eq_finrank_eigenspace (isSymmetric_gradedDownLaplacian X ip n)]
  split_ifs with hμ
  · rw [eigenspace_gradedHodgeLaplacian_eq_sup_up_down X ip n hμ]
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq
      (Module.End.eigenspace (gradedUpLaplacian X ip n).toLinearMap μ)
      (Module.End.eigenspace (gradedDownLaplacian X ip n).toLinearMap μ)
    rwa [(disjoint_eigenspace_gradedUp_down X ip n hμ).eq_bot, finrank_bot, add_zero] at hfin
  · simp

/-- Shifted positive spectrum splitting:
`Spec_*(L_n) = Spec_*(L_{n-1}^up) + Spec_*(L_{n+1}^down)` (`cor:hodge`). -/
theorem posSpectrum_gradedHodgeLaplacian_eq_prev_up_add_next_down (n : ℤ) :
    posSpectrum (gradedHodgeLaplacian X ip n) =
      posSpectrum (gradedUpLaplacian X ip (n - 1)) +
        posSpectrum (gradedDownLaplacian X ip (n + 1)) := by
  have hprev : posSpectrum (gradedUpLaplacian X ip (n - 1)) =
      posSpectrum (gradedDownLaplacian X ip n) := by
    have h := posSpectrum_gradedUpLaplacian_eq_downLaplacian_add_one X ip (n - 1)
    rwa [sub_add_cancel] at h
  rw [posSpectrum_gradedHodgeLaplacian_eq_up_add_down,
    posSpectrum_gradedUpLaplacian_eq_downLaplacian_add_one, hprev, add_comm]

end GeneralInnerProduct

/-! ### 5. Diagonal-weight specializations and global weight scaling -/

section WeightedSpecialization

variable (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)

private lemma upLaplacian_apply (n : ℤ) (f : WeightedCochain X w n) :
    upLaplacian X w n f = adjoint (coboundaryOp X w n (n + 1)) (coboundaryOp X w n (n + 1) f) :=
  gradedUpLaplacian_apply X w.toGradedInnerProduct n f

private lemma downLaplacian_apply (n : ℤ) (f : WeightedCochain X w n) :
    downLaplacian X w n f =
      coboundaryOp X w (n - 1) n (adjoint (coboundaryOp X w (n - 1) n) f) :=
  gradedDownLaplacian_apply X w.toGradedInnerProduct n f

/-- The adjoint coboundary operators compose to zero on weighted cochains. -/
theorem coboundaryOp_adjoint_comp_eq_zero (n m k : ℤ) :
    (adjoint (coboundaryOp X w n m)).comp (adjoint (coboundaryOp X w m k)) = 0 :=
  gradedCoboundaryOp_adjoint_comp_eq_zero X w.toGradedInnerProduct n m k

/-- The up-Laplacian `L_n^up` is positive semi-definite on weighted cochains. -/
theorem isPositive_upLaplacian (n : ℤ) : (upLaplacian X w n).IsPositive :=
  isPositive_gradedUpLaplacian X w.toGradedInnerProduct n
/-- The down-Laplacian `L_n^down` is positive semi-definite on weighted cochains. -/
theorem isPositive_downLaplacian (n : ℤ) : (downLaplacian X w n).IsPositive :=
  isPositive_gradedDownLaplacian X w.toGradedInnerProduct n
/-- The Hodge Laplacian `L_n` is positive semi-definite on weighted cochains. -/
theorem isPositive_hodgeLaplacian (n : ℤ) : (hodgeLaplacian X w n).IsPositive :=
  isPositive_gradedHodgeLaplacian X w.toGradedInnerProduct n

/-- The up-Laplacian `L_n^up` is self-adjoint on weighted cochains. -/
theorem isSelfAdjoint_upLaplacian (n : ℤ) : IsSelfAdjoint (upLaplacian X w n) :=
  isSelfAdjoint_gradedUpLaplacian X w.toGradedInnerProduct n
/-- The down-Laplacian `L_n^down` is self-adjoint on weighted cochains. -/
theorem isSelfAdjoint_downLaplacian (n : ℤ) : IsSelfAdjoint (downLaplacian X w n) :=
  isSelfAdjoint_gradedDownLaplacian X w.toGradedInnerProduct n
/-- The Hodge Laplacian `L_n` is self-adjoint on weighted cochains. -/
theorem isSelfAdjoint_hodgeLaplacian (n : ℤ) : IsSelfAdjoint (hodgeLaplacian X w n) :=
  isSelfAdjoint_gradedHodgeLaplacian X w.toGradedInnerProduct n

/-- The up-Laplacian `L_n^up` is symmetric on weighted cochains. -/
theorem isSymmetric_upLaplacian (n : ℤ) : (upLaplacian X w n).toLinearMap.IsSymmetric :=
  isSymmetric_gradedUpLaplacian X w.toGradedInnerProduct n
/-- The down-Laplacian `L_n^down` is symmetric on weighted cochains. -/
theorem isSymmetric_downLaplacian (n : ℤ) : (downLaplacian X w n).toLinearMap.IsSymmetric :=
  isSymmetric_gradedDownLaplacian X w.toGradedInnerProduct n
/-- The Hodge Laplacian `L_n` is symmetric on weighted cochains. -/
theorem isSymmetric_hodgeLaplacian (n : ℤ) : (hodgeLaplacian X w n).toLinearMap.IsSymmetric :=
  isSymmetric_gradedHodgeLaplacian X w.toGradedInnerProduct n

/-- `ker L_n^up = ker δ_n` on weighted cochains. -/
theorem ker_upLaplacian_eq_ker_coboundary (n : ℤ) :
    LinearMap.ker (upLaplacian X w n).toLinearMap =
      LinearMap.ker (coboundaryOp X w n (n + 1)).toLinearMap :=
  ker_gradedUpLaplacian_eq_ker_coboundary X w.toGradedInnerProduct n
/-- `ker L_n^down = ker δ_{n-1}^*` on weighted cochains. -/
theorem ker_downLaplacian_eq_ker_adjoint (n : ℤ) :
    LinearMap.ker (downLaplacian X w n).toLinearMap =
      LinearMap.ker (adjoint (coboundaryOp X w (n - 1) n)).toLinearMap :=
  ker_gradedDownLaplacian_eq_ker_adjoint X w.toGradedInnerProduct n
/-- `ker L_n = ker δ_{n-1}^* ⊓ ker δ_n` on weighted cochains. -/
theorem ker_hodgeLaplacian_eq_inf_ker_ops (n : ℤ) :
    LinearMap.ker (hodgeLaplacian X w n).toLinearMap =
      LinearMap.ker (adjoint (coboundaryOp X w (n - 1) n)).toLinearMap ⊓
        LinearMap.ker (coboundaryOp X w n (n + 1)).toLinearMap :=
  ker_gradedHodgeLaplacian_eq_inf_ker_ops X w.toGradedInnerProduct n
/-- `ker L_n = ker L_n^up ⊓ ker L_n^down` on weighted cochains. -/
theorem ker_hodgeLaplacian_eq_inf_ker_laplacians (n : ℤ) :
    LinearMap.ker (hodgeLaplacian X w n).toLinearMap =
      LinearMap.ker (upLaplacian X w n).toLinearMap ⊓
        LinearMap.ker (downLaplacian X w n).toLinearMap :=
  ker_gradedHodgeLaplacian_eq_inf_ker_laplacians X w.toGradedInnerProduct n

/-- `B^n_+ = im L_n^up` on weighted cochains. -/
theorem range_adjoint_eq_range_upLaplacian (n : ℤ) :
    Bplus X w n = LinearMap.range (upLaplacian X w n).toLinearMap :=
  range_adjoint_eq_range_gradedUpLaplacian X w.toGradedInnerProduct n
/-- `im δ_m = im (δ_m δ_m^*)` on weighted cochains. -/
theorem range_coboundary_eq_range_downLaplacian (m : ℤ) :
    LinearMap.range (coboundaryOp X w m (m + 1)).toLinearMap =
      LinearMap.range
        (coboundaryOp X w m (m + 1) ∘L adjoint (coboundaryOp X w m (m + 1))).toLinearMap :=
  range_gradedCoboundary_eq_range_downLaplacian X w.toGradedInnerProduct m
/-- `B^n_- = im L_n^down` on weighted cochains. -/
theorem Bminus_eq_range_downLaplacian (n : ℤ) :
    Bminus X w n = LinearMap.range (downLaplacian X w n).toLinearMap :=
  gradedBminus_eq_range_gradedDownLaplacian X w.toGradedInnerProduct n

/-- `(B^n_-)ᗮ = ker δ_{n-1}^*` on weighted cochains. -/
theorem orthogonal_Bminus (n : ℤ) :
    (Bminus X w n)ᗮ = LinearMap.ker (adjoint (coboundaryOp X w (n - 1) n)).toLinearMap :=
  orthogonal_gradedBminus X w.toGradedInnerProduct n
/-- `(B^n_+)ᗮ = ker δ_n` on weighted cochains. -/
theorem orthogonal_Bplus (n : ℤ) :
    (Bplus X w n)ᗮ = LinearMap.ker (coboundaryOp X w n (n + 1)).toLinearMap :=
  orthogonal_gradedBplus X w.toGradedInnerProduct n

/-- `B^n_- ⟂ B^n_+` on weighted cochains. -/
theorem isOrtho_Bminus_Bplus (n : ℤ) : Bminus X w n ⟂ Bplus X w n :=
  isOrtho_gradedBminus_gradedBplus X w.toGradedInnerProduct n
/-- `ker L_n ⟂ B^n_-` on weighted cochains. -/
theorem isOrtho_ker_hodgeLaplacian_Bminus (n : ℤ) :
    LinearMap.ker (hodgeLaplacian X w n).toLinearMap ⟂ Bminus X w n :=
  isOrtho_ker_gradedHodgeLaplacian_gradedBminus X w.toGradedInnerProduct n
/-- `ker L_n ⟂ B^n_+` on weighted cochains. -/
theorem isOrtho_ker_hodgeLaplacian_Bplus (n : ℤ) :
    LinearMap.ker (hodgeLaplacian X w n).toLinearMap ⟂ Bplus X w n :=
  isOrtho_ker_gradedHodgeLaplacian_gradedBplus X w.toGradedInnerProduct n
/-- `ker L_n ⊔ B^n_- ⊔ B^n_+ = ⊤` on weighted cochains. -/
theorem sup_hodge_subspaces_eq_top (n : ℤ) :
    LinearMap.ker (hodgeLaplacian X w n).toLinearMap ⊔ Bminus X w n ⊔ Bplus X w n = ⊤ :=
  sup_gradedHodge_subspaces_eq_top X w.toGradedInnerProduct n
/-- Unique Hodge decomposition on weighted cochains. -/
theorem existsUnique_hodge_decomposition (n : ℤ) (f : WeightedCochain X w n) :
    ∃! t : (LinearMap.ker (hodgeLaplacian X w n).toLinearMap) ×
        (Bminus X w n) × (Bplus X w n),
      f = t.1.1 + t.2.1.1 + t.2.2.1 :=
  existsUnique_gradedHodge_decomposition X w.toGradedInnerProduct n f

/-- Eckmann's isomorphism specialized to diagonal positive weights `w`. -/
noncomputable abbrev eckmannEquiv (n : ℤ) :
    LinearMap.ker (hodgeLaplacian X w n).toLinearMap ≃ₗ[ℝ] Cohomology X n :=
  gradedEckmannEquiv X w.toGradedInnerProduct n

/-- Cohomology `H^n(X)` vanishes iff `ker L_n = ⊥` for a weighted cochain space. -/
theorem subsingleton_cohomology_iff_ker_hodgeLaplacian_eq_bot (n : ℤ) :
    Subsingleton (Cohomology X n) ↔ LinearMap.ker (hodgeLaplacian X w n).toLinearMap = ⊥ :=
  subsingleton_cohomology_iff_ker_gradedHodgeLaplacian_eq_bot X w.toGradedInnerProduct n

/-- `L_n^up ∘ L_n^down = 0` on weighted cochains. -/
theorem upLaplacian_comp_downLaplacian_eq_zero (n : ℤ) :
    (upLaplacian X w n).comp (downLaplacian X w n) = 0 :=
  gradedUpLaplacian_comp_gradedDownLaplacian_eq_zero X w.toGradedInnerProduct n
/-- `L_n^down ∘ L_n^up = 0` on weighted cochains. -/
theorem downLaplacian_comp_upLaplacian_eq_zero (n : ℤ) :
    (downLaplacian X w n).comp (upLaplacian X w n) = 0 :=
  gradedDownLaplacian_comp_gradedUpLaplacian_eq_zero X w.toGradedInnerProduct n

/-- For `μ > 0`, `E_μ^{n,+} = E_μ^n ∩ B^n_+` on weighted cochains. -/
theorem eigenspace_upLaplacian_eq_inf_Bplus (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (upLaplacian X w n).toLinearMap μ =
      Module.End.eigenspace (hodgeLaplacian X w n).toLinearMap μ ⊓ Bplus X w n :=
  eigenspace_gradedUpLaplacian_eq_inf_gradedBplus X w.toGradedInnerProduct n hμ
/-- For `μ > 0`, `E_μ^{n,-} = E_μ^n ∩ B^n_-` on weighted cochains. -/
theorem eigenspace_downLaplacian_eq_inf_Bminus (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (downLaplacian X w n).toLinearMap μ =
      Module.End.eigenspace (hodgeLaplacian X w n).toLinearMap μ ⊓ Bminus X w n :=
  eigenspace_gradedDownLaplacian_eq_inf_gradedBminus X w.toGradedInnerProduct n hμ
/-- For `μ > 0`, `E_μ^{n,+} ⟂ E_μ^{n,-}` on weighted cochains. -/
theorem isOrtho_eigenspace_up_down (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (upLaplacian X w n).toLinearMap μ ⟂
      Module.End.eigenspace (downLaplacian X w n).toLinearMap μ :=
  isOrtho_eigenspace_gradedUp_down X w.toGradedInnerProduct n hμ
/-- For `μ > 0`, `E_μ^{n,+}` and `E_μ^{n,-}` are disjoint on weighted cochains. -/
theorem disjoint_eigenspace_up_down (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Disjoint (Module.End.eigenspace (upLaplacian X w n).toLinearMap μ)
      (Module.End.eigenspace (downLaplacian X w n).toLinearMap μ) :=
  disjoint_eigenspace_gradedUp_down X w.toGradedInnerProduct n hμ
/-- For `μ > 0`, `E_μ^n = E_μ^{n,+} ⊔ E_μ^{n,-}` on weighted cochains. -/
theorem eigenspace_hodgeLaplacian_eq_sup_up_down (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (hodgeLaplacian X w n).toLinearMap μ =
      Module.End.eigenspace (upLaplacian X w n).toLinearMap μ ⊔
        Module.End.eigenspace (downLaplacian X w n).toLinearMap μ :=
  eigenspace_gradedHodgeLaplacian_eq_sup_up_down X w.toGradedInnerProduct n hμ
/-- Linear isomorphism `E_μ^{n,+} ≃ₗ[ℝ] E_μ^{n+1,-}` specialized to weighted cochains. -/
noncomputable abbrev eigenspaceUpEquivDown (n : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.End.eigenspace (upLaplacian X w n).toLinearMap μ ≃ₗ[ℝ]
      Module.End.eigenspace (downLaplacian X w (n + 1)).toLinearMap μ :=
  gradedEigenspaceUpEquivDown X w.toGradedInnerProduct n hμ

/-- `Spec_*(L_n^up) = Spec_*(L_{n+1}^down)` on weighted cochains. -/
theorem posSpectrum_upLaplacian_eq_downLaplacian_add_one (n : ℤ) :
    posSpectrum (upLaplacian X w n) = posSpectrum (downLaplacian X w (n + 1)) :=
  posSpectrum_gradedUpLaplacian_eq_downLaplacian_add_one X w.toGradedInnerProduct n
/-- `Spec_*(L_n) = Spec_*(L_n^up) + Spec_*(L_n^down)` on weighted cochains. -/
theorem posSpectrum_hodgeLaplacian_eq_up_add_down (n : ℤ) :
    posSpectrum (hodgeLaplacian X w n) =
      posSpectrum (upLaplacian X w n) + posSpectrum (downLaplacian X w n) :=
  posSpectrum_gradedHodgeLaplacian_eq_up_add_down X w.toGradedInnerProduct n
/-- `Spec_*(L_n) = Spec_*(L_{n-1}^up) + Spec_*(L_{n+1}^down)` on weighted cochains. -/
theorem posSpectrum_hodgeLaplacian_eq_prev_up_add_next_down (n : ℤ) :
    posSpectrum (hodgeLaplacian X w n) =
      posSpectrum (upLaplacian X w (n - 1)) + posSpectrum (downLaplacian X w (n + 1)) :=
  posSpectrum_gradedHodgeLaplacian_eq_prev_up_add_next_down X w.toGradedInnerProduct n

/-- `changeWeightEquiv` intertwines `coboundaryOp` for any two positive cell weights. -/
theorem coboundaryOp_changeWeightEquiv (w' : PositiveCellWeight X) (n m : ℤ)
    (f : WeightedCochain X w n) :
    changeWeightEquiv X w w' m (coboundaryOp X w n m f) =
      coboundaryOp X w' n m (changeWeightEquiv X w w' n f) := by
  ext ξ; simp

/-- Globally rescaling a positive cell weight by `α > 0` leaves the coboundary adjoint unchanged
under `changeWeightEquiv`. -/
theorem coboundaryOp_adjoint_scale {α : ℝ} (hα : 0 < α) (n m : ℤ)
    (g : WeightedCochain X w m) :
    changeWeightEquiv X w (w.scale α hα) n (adjoint (coboundaryOp X w n m) g) =
      adjoint (coboundaryOp X (w.scale α hα) n m) (changeWeightEquiv X w (w.scale α hα) m g) := by
  ext η
  simp only [WeightedCochain.changeWeightEquiv_apply, coboundaryOp_adjoint_apply,
    PositiveCellWeight.scale_weight]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [mul_div_mul_left _ _ (ne_of_gt hα)]

/-- Globally rescaling a positive cell weight by `α > 0` intertwines `upLaplacian`. -/
theorem upLaplacian_scale {α : ℝ} (hα : 0 < α) (n : ℤ) (f : WeightedCochain X w n) :
    changeWeightEquiv X w (w.scale α hα) n (upLaplacian X w n f) =
      upLaplacian X (w.scale α hα) n (changeWeightEquiv X w (w.scale α hα) n f) := by
  rw [upLaplacian_apply, upLaplacian_apply, coboundaryOp_adjoint_scale,
    coboundaryOp_changeWeightEquiv]
/-- Globally rescaling a positive cell weight by `α > 0` intertwines `downLaplacian`. -/
theorem downLaplacian_scale {α : ℝ} (hα : 0 < α) (n : ℤ) (f : WeightedCochain X w n) :
    changeWeightEquiv X w (w.scale α hα) n (downLaplacian X w n f) =
      downLaplacian X (w.scale α hα) n (changeWeightEquiv X w (w.scale α hα) n f) := by
  rw [downLaplacian_apply, downLaplacian_apply, coboundaryOp_changeWeightEquiv,
    coboundaryOp_adjoint_scale]
/-- Globally rescaling a positive cell weight by `α > 0` intertwines `hodgeLaplacian`. -/
theorem hodgeLaplacian_scale {α : ℝ} (hα : 0 < α) (n : ℤ) (f : WeightedCochain X w n) :
    changeWeightEquiv X w (w.scale α hα) n (hodgeLaplacian X w n f) =
      hodgeLaplacian X (w.scale α hα) n (changeWeightEquiv X w (w.scale α hα) n f) := by
  rw [hodgeLaplacian_apply, hodgeLaplacian_apply, map_add, upLaplacian_scale, downLaplacian_scale]

/-- Globally rescaling a positive cell weight by `α > 0` preserves `posSpectrum` of `L_n^up`. -/
theorem posSpectrum_upLaplacian_scale {α : ℝ} (hα : 0 < α) (n : ℤ) :
    posSpectrum (upLaplacian X (w.scale α hα) n) = posSpectrum (upLaplacian X w n) :=
  posSpectrum_eq_of_conj (changeWeightEquiv X w (w.scale α hα) n) (upLaplacian_scale X w hα n)
/-- Globally rescaling a positive cell weight by `α > 0` preserves `posSpectrum` of `L_n^down`. -/
theorem posSpectrum_downLaplacian_scale {α : ℝ} (hα : 0 < α) (n : ℤ) :
    posSpectrum (downLaplacian X (w.scale α hα) n) = posSpectrum (downLaplacian X w n) :=
  posSpectrum_eq_of_conj (changeWeightEquiv X w (w.scale α hα) n) (downLaplacian_scale X w hα n)
/-- Globally rescaling a positive cell weight by `α > 0` preserves `posSpectrum` of `L_n`. -/
theorem posSpectrum_hodgeLaplacian_scale {α : ℝ} (hα : 0 < α) (n : ℤ) :
    posSpectrum (hodgeLaplacian X (w.scale α hα) n) = posSpectrum (hodgeLaplacian X w n) :=
  posSpectrum_eq_of_conj (changeWeightEquiv X w (w.scale α hα) n) (hodgeLaplacian_scale X w hα n)

end WeightedSpecialization

end

end Papers.arxiv_2310_10969
