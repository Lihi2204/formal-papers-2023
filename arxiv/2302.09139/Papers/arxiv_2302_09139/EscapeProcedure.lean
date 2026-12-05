module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2302_09139.NearestPointOptimality

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Active-Constraint Face Representations, C1E Schemes, and Procedure `ESC`

Formalization of Section 1 of Marc Stromberg, *A Class of Algorithms for Quadratic Minimization*
(`arXiv:2302.09139v1`, lines 262–320): active-constraint face representations (Claim at line 274),
codimension-$1$ enumeration (C1E) schemes and simple enumerators, and
escape procedure `ESC`. The compact rank-factorization identity (line 298)
lives in `Papers.arxiv_2302_09139.EscapeRankIdentity`.

## Main declarations

- `polyhedronOfMatrix`, `subMatrix`, `subRhs`, `affineRowLocus`,
  `polyhedronActiveLocus_rowAffine_eq`, `isFace_inter_affineRowLocus`,
  `coe_affineSpan_affineRowLocus`, `RepresentsFace`, `maximalRowSystem`,
  `affineDim_add_rank_eq_of_representsFace`, `pointActiveRows`,
  `minimalFace_polyhedronOfMatrix_eq`, `claim_minimalFace_activeSystem`,
  `representsFace_maximalRowSystem`.
- `IsC1EScheme`, `isC1EScheme_iff`, `simpleEnumerator`, `rankRefinedSimpleEnumerator`,
  `mem_rankRefinedSimpleEnumerator_iff`, `rank_eq_of_mem_rankRefinedSimpleEnumerator`,
  `isC1EScheme_rankRefinedSimpleEnumerator`, `isC1EScheme_simpleEnumerator`,
  `properSimpleEnumerator`, `isC1EScheme_properSimpleEnumerator`,
  `properSimpleEnumerator_eq_nil_of_isFacet`, `efficientC1EScheme`,
  `isC1EScheme_efficientC1EScheme`, `efficientC1EScheme_spec_proper`,
  `efficientC1EScheme_eq_nil_of_isFacet`.
- `escProj`, `escProj_eq_affineHullProj`, `escStep`, `escStep_eq_escapeStep`,
  `escStep_mem_polyhedron`, `escStep_ne_self_iff_hasEscapeAlong`, `isEscapeAlong_escStep_of_ne`,
  `escStep_eq_affineHullProj_of_mem_intrinsicInterior`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- Lines 264–279 (active-constraint face representations and Claim): `polyhedronOfMatrix`,
  `subMatrix`, `subRhs`, `affineRowLocus`, `polyhedronActiveLocus_rowAffine_eq`,
  `isFace_inter_affineRowLocus`, `RepresentsFace`, `maximalRowSystem`,
  `affineDim_add_rank_eq_of_representsFace`, `pointActiveRows`, `claim_minimalFace_activeSystem`.
- `\label{de:qm1p11}` (lines 281–294): `IsC1EScheme`, `simpleEnumerator`,
  `rankRefinedSimpleEnumerator`, `isC1EScheme_rankRefinedSimpleEnumerator`,
  `isC1EScheme_simpleEnumerator`, `properSimpleEnumerator`,
  `isC1EScheme_properSimpleEnumerator`, `properSimpleEnumerator_eq_nil_of_isFacet`,
  `efficientC1EScheme`, `isC1EScheme_efficientC1EScheme`, `efficientC1EScheme_spec_proper`,
  `efficientC1EScheme_eq_nil_of_isFacet`.
- `\label{de:qm1p2}` (lines 296–314): `escProj`, `escProj_eq_affineHullProj`, `escStep`,
  `escStep_mem_polyhedron`, `escStep_ne_self_iff_hasEscapeAlong`,
  `escStep_eq_affineHullProj_of_mem_intrinsicInterior`.
-/

public section

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2302_09139

/-! ### Active-constraint face representations and minimal-face claim -/

section ActiveSubsystems

variable {m n : ℕ}

/-- Half-space polyhedron $\mathcal{P} = \{x \in \mathbb{R}^n \mid A x \le b\}$. -/
@[expose] def polyhedronOfMatrix (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A *ᵥ WithLp.ofLp x ≤ b}

theorem polyhedronOfMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedronOfMatrix A b = {x | A *ᵥ WithLp.ofLp x ≤ b} := by rfl

@[simp, grind =]
theorem mem_polyhedronOfMatrix_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedronOfMatrix A b ↔ A *ᵥ WithLp.ofLp x ≤ b := by exact Iff.rfl

/-- Continuous affine functional `(Ax)_i - b_i` for row `i` of `(A | b)`. -/
@[expose] noncomputable def rowAffine (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 (A i))).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (b i)

theorem rowAffine_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    rowAffine A b i x = (A *ᵥ WithLp.ofLp x) i - b i := by
  change (innerSL ℝ (WithLp.toLp 2 (A i))) x - b i = (A *ᵥ WithLp.ofLp x) i - b i
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    mulVec, dotProduct]
  exact congrArg (· - b i) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

private lemma polyhedronOfMatrix_eq_setOf_forall (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedronOfMatrix A b = {x | ∀ i, rowAffine A b i x ≤ 0} := by
  ext x; simp [Pi.le_def, rowAffine_apply]

/-- Every finite matrix half-space polyhedron `polyhedronOfMatrix A b` is a convex polyhedron. -/
theorem isConvexPolyhedron_polyhedronOfMatrix (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedronOfMatrix A b) :=
  polyhedronOfMatrix_eq_setOf_forall A b ▸ TauCeti.isConvexPolyhedron_setOf_forall (rowAffine A b)

theorem isClosed_polyhedronOfMatrix (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedronOfMatrix A b) :=
  (isConvexPolyhedron_polyhedronOfMatrix A b).isClosed

theorem convex_polyhedronOfMatrix (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedronOfMatrix A b) :=
  (isConvexPolyhedron_polyhedronOfMatrix A b).convex

/-- Row-selected submatrix $A_I$ for a subsystem $(A_I \mid b_I) \subset (A \mid b)$. -/
@[expose] def subMatrix (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) : Matrix I (Fin n) ℝ :=
  A.submatrix (fun i : I ↦ i.1) id

/-- Row-selected right-hand side vector $b_I$ of a subsystem $(A_I \mid b_I) \subset (A \mid b)$. -/
@[expose] def subRhs (b : Fin m → ℝ) (I : Finset (Fin m)) : I → ℝ := fun i : I ↦ b i.1

@[simp, grind =]
theorem subMatrix_apply (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) (i : I) (j : Fin n) :
    subMatrix A I i j = A i.1 j := by rfl

@[simp, grind =]
theorem subRhs_apply (b : Fin m → ℝ) (I : Finset (Fin m)) (i : I) :
    subRhs b I i = b i.1 := by rfl

/-- Affine equality subspace $\{x \in \mathbb{R}^n \mid A_I x = b_I\}$ for row subset `I`. -/
@[expose] def affineRowLocus (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i ∈ I, (A *ᵥ WithLp.ofLp x) i = b i}

theorem affineRowLocus_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin m)) :
    affineRowLocus A b I = {x | ∀ i ∈ I, (A *ᵥ WithLp.ofLp x) i = b i} := by rfl

@[simp, grind =]
theorem mem_affineRowLocus_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ affineRowLocus A b I ↔ ∀ i ∈ I, (A *ᵥ WithLp.ofLp x) i = b i := by exact Iff.rfl

theorem mem_affineRowLocus_iff_subMatrix_mulVec {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ affineRowLocus A b I ↔ subMatrix A I *ᵥ WithLp.ofLp x = subRhs b I := by
  simp [funext_iff, subMatrix, mulVec, dotProduct]

/-- Every row-equality locus `affineRowLocus A b I` equals its own affine span. -/
theorem coe_affineSpan_affineRowLocus (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) :
    (affineSpan ℝ (affineRowLocus A b I) : Set (EuclideanSpace ℝ (Fin n))) =
      affineRowLocus A b I := by
  refine Subset.antisymm (fun x hx i hi ↦ ?_) (subset_affineSpan ℝ _)
  have heq : (affineRowLocus A b I).EqOn (rowAffine A b i).toAffineMap
      (0 : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) := fun z hz ↦ by
    change rowAffine A b i z = 0
    rw [rowAffine_apply, hz i hi, sub_self]
  have hx0 : rowAffine A b i x = 0 := AffineMap.eqOn_affineSpan heq hx
  rw [rowAffine_apply, sub_eq_zero] at hx0
  exact hx0

/-- Active-row locus of `rowAffine A b` on `I` equals
`polyhedronOfMatrix A b ∩ affineRowLocus A b I`. -/
theorem polyhedronActiveLocus_rowAffine_eq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) :
    polyhedronActiveLocus (rowAffine A b) (I : Set (Fin m)) =
      polyhedronOfMatrix A b ∩ affineRowLocus A b I := by
  ext x
  simp [Pi.le_def, rowAffine_apply, sub_eq_zero]

/-- For every row subset `I`, `polyhedronOfMatrix A b ∩ affineRowLocus A b I` is an exposed face
of `polyhedronOfMatrix A b`. -/
theorem isFace_inter_affineRowLocus (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) :
    IsFace (polyhedronOfMatrix A b) (polyhedronOfMatrix A b ∩ affineRowLocus A b I) :=
  polyhedronActiveLocus_rowAffine_eq A b I ▸
    isFace_polyhedronActiveLocus (rowAffine A b) (polyhedronOfMatrix_eq_setOf_forall A b)
      (I : Set (Fin m))

/-- A row subset `I` **represents** `K` when $\mathcal{A}(K) = \{x \mid A_I x = b_I\}$. -/
@[expose] def RepresentsFace (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin m)) : Prop :=
  (affineSpan ℝ K : Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b I

theorem representsFace_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin m)) :
    RepresentsFace A b K I =
      ((affineSpan ℝ K : Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b I) := by rfl

@[simp, grind =]
theorem representsFace_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin m)} :
    RepresentsFace A b K I ↔
      (affineSpan ℝ K : Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b I := by
  exact Iff.rfl

/-- Maximal active row system $\mathcal{S}(K) = \{i \mid \forall x \in K,\, (Ax)_i = b_i\}$. -/
noncomputable def maximalRowSystem (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ x ∈ K, (A *ᵥ WithLp.ofLp x) i = b i

@[simp, grind =]
theorem mem_maximalRowSystem_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {i : Fin m} :
    i ∈ maximalRowSystem A b K ↔ ∀ x ∈ K, (A *ᵥ WithLp.ofLp x) i = b i := by
  classical
  simp [maximalRowSystem]

/-- Every subsystem representing `K` is contained in $\mathcal{S}(K)$. -/
theorem subset_maximalRowSystem_of_representsFace {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin m)}
    (hrep : RepresentsFace A b K I) : I ⊆ maximalRowSystem A b K := fun i hi ↦
  mem_maximalRowSystem_iff.mpr fun x hx ↦
    (representsFace_iff.mp hrep ▸ (subset_affineSpan ℝ K hx : x ∈ (affineSpan ℝ K : Set _))) i hi

/-- If $K_1 \subseteq K_2$, then $\mathcal{S}(K_2) \subseteq \mathcal{S}(K_1)$. -/
theorem maximalRowSystem_anti {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : K₁ ⊆ K₂) :
    maximalRowSystem A b K₂ ⊆ maximalRowSystem A b K₁ := fun _ hi ↦
  mem_maximalRowSystem_iff.mpr fun x hx ↦ mem_maximalRowSystem_iff.mp hi x (hsub hx)

/-- Dimension formula (line 270): if `I` represents nonempty `K`, then
$\dim(K) + \mathrm{rank}(A_I) = n$. -/
theorem affineDim_add_rank_eq_of_representsFace {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty) {I : Finset (Fin m)}
    (hrep : RepresentsFace A b K I) :
    affineDim K + (subMatrix A I).rank = n := by
  obtain ⟨x₀, hx₀⟩ := hKne
  have hx₀_mul : subMatrix A I *ᵥ WithLp.ofLp x₀ = subRhs b I :=
    mem_affineRowLocus_iff_subMatrix_mulVec.mp
      (hrep ▸ (subset_affineSpan ℝ K hx₀ : x₀ ∈ (affineSpan ℝ K : Set _)))
  let eLp : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hdir : (affineSpan ℝ K).direction =
      (LinearMap.ker (subMatrix A I).mulVecLin).map eLp.toLinearMap := by
    ext v
    change v ∈ (affineSpan ℝ K).direction ↔
      v ∈ (LinearMap.ker (subMatrix A I).mulVecLin).map eLp.toLinearMap
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v (subset_affineSpan ℝ K hx₀),
      ← SetLike.mem_coe, hrep, mem_affineRowLocus_iff_subMatrix_mulVec, Submodule.mem_map]
    simp only [vadd_eq_add, WithLp.ofLp_add, Matrix.mulVec_add, hx₀_mul, add_eq_right,
      LinearMap.mem_ker, mulVecLin_apply]
    exact ⟨fun hv ↦ ⟨WithLp.ofLp v, hv, rfl⟩, fun ⟨u, hu, h⟩ ↦ h ▸ hu⟩
  have hdim : affineDim K = Module.finrank ℝ (LinearMap.ker (subMatrix A I).mulVecLin) := by
    rw [affineDim_eq_finrank_direction_affineSpan, hdir, LinearEquiv.finrank_map_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker (subMatrix A I).mulVecLin
  change (subMatrix A I).rank + Module.finrank ℝ (LinearMap.ker (subMatrix A I).mulVecLin) =
    Module.finrank ℝ (Fin n → ℝ) at hrk
  rw [Module.finrank_pi, Fintype.card_fin] at hrk; omega

/-- Active-constraint row subset $(A' \mid b')_e = \{i \mid (Ax)_i = b_i \text{ at } x = e\}$. -/
noncomputable def pointActiveRows (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ (A *ᵥ WithLp.ofLp e) i = b i

@[simp, grind =]
theorem mem_pointActiveRows_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {e : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ pointActiveRows A b e ↔ (A *ᵥ WithLp.ofLp e) i = b i := by
  classical
  simp [pointActiveRows]

/-- The minimal face $K_e$ of `e ∈ P` is $\mathcal{P} \cap \{x \mid A' x = b'\}$. -/
theorem minimalFace_polyhedronOfMatrix_eq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ polyhedronOfMatrix A b) :
    minimalFace (polyhedronOfMatrix A b) e =
      polyhedronOfMatrix A b ∩ affineRowLocus A b (pointActiveRows A b e) := by
  rw [minimalFace_eq_polyhedronActiveLocus (rowAffine A b)
    (polyhedronOfMatrix_eq_setOf_forall A b) he]
  ext x; simp [Pi.le_def, rowAffine_apply, sub_eq_zero]

/-- **Claim (lines 274–279)**: for `e ∈ P`, $\mathcal{S}(K_e) = (A' \mid b')_e$,
$\mathcal{A}(K_e) = \{x \in \mathbb{R}^n \mid A' x = b'\}$, and $e \in K_e^\circ$. -/
theorem claim_minimalFace_activeSystem (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ polyhedronOfMatrix A b) :
    maximalRowSystem A b (minimalFace (polyhedronOfMatrix A b) e) = pointActiveRows A b e ∧
      RepresentsFace A b (minimalFace (polyhedronOfMatrix A b) e) (pointActiveRows A b e) ∧
      e ∈ intrinsicInterior ℝ (minimalFace (polyhedronOfMatrix A b) e) := by
  have hspan : (affineSpan ℝ (minimalFace (polyhedronOfMatrix A b) e) :
      Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b (pointActiveRows A b e) := by
    rw [coe_affineSpan_minimalFace_eq (rowAffine A b)
      (polyhedronOfMatrix_eq_setOf_forall A b) he]
    ext x; simp [rowAffine_apply, sub_eq_zero]
  refine ⟨Finset.Subset.antisymm (fun i hi ↦ mem_pointActiveRows_iff.mpr
      (mem_maximalRowSystem_iff.mp hi e (mem_minimalFace _ e)))
    (fun i hi ↦ mem_maximalRowSystem_iff.mpr fun x hx ↦ by
      have hx_aff : x ∈ affineRowLocus A b (pointActiveRows A b e) := by
        rw [← hspan]; exact subset_affineSpan ℝ _ hx
      exact hx_aff i hi),
    hspan, (isConvexPolyhedron_polyhedronOfMatrix A b).mem_intrinsicInterior_minimalFace he⟩

/-- Every nonempty face `K` of `polyhedronOfMatrix A b` is represented by $\mathcal{S}(K)$. -/
theorem representsFace_maximalRowSystem {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsNonemptyFace (polyhedronOfMatrix A b) K) :
    RepresentsFace A b K (maximalRowSystem A b K) := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  obtain ⟨e, heint⟩ := hK.2.intrinsicInterior ((isFace_iff.mp hK.1).convex hP.convex)
  have heP : e ∈ polyhedronOfMatrix A b := hK.subset (intrinsicInterior_subset heint)
  obtain ⟨hS, hrep, _⟩ := claim_minimalFace_activeSystem A b heP
  rwa [(hP.eq_minimalFace_iff_mem_intrinsicInterior hK.1 heP).mpr heint, hS]

end ActiveSubsystems

/-! ### Codimension-1 enumeration (C1E) schemes and simple enumerators (`de:qm1p11`) -/

section CodimOneEnumeration

variable {m n : ℕ}

/-- **Definition `de:qm1p11` (lines 281–284)**: $\mathcal{E}$ is a *codimension-$1$ enumeration
(C1E) scheme* for $\mathcal{P} = \{x \mid Ax \le b\}$ if for every proper nonempty face
$K < \mathcal{P}$, $\mathcal{E}_K$ consists of subsets of $\mathcal{S}(K)$ and covers every
proper codimension-$1$ superface $F \in \mathcal{F}_1(K)$ ($F \neq \mathcal{P}$). -/
def IsC1EScheme (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))) : Prop :=
  ∀ K, IsProperNonemptyFace (polyhedronOfMatrix A b) K →
    (∀ I ∈ ℰ K, I ⊆ maximalRowSystem A b K) ∧
      ∀ F ∈ codimSuperfaces (polyhedronOfMatrix A b) K 1,
        F ≠ polyhedronOfMatrix A b →
          ∃ I ∈ ℰ K, RepresentsFace A b F I

theorem isC1EScheme_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} :
    IsC1EScheme A b ℰ ↔
      ∀ K, IsProperNonemptyFace (polyhedronOfMatrix A b) K →
        (∀ I ∈ ℰ K, I ⊆ maximalRowSystem A b K) ∧
          ∀ F ∈ codimSuperfaces (polyhedronOfMatrix A b) K 1,
            F ≠ polyhedronOfMatrix A b →
              ∃ I ∈ ℰ K, RepresentsFace A b F I := by
  exact Iff.rfl

theorem IsC1EScheme.spec_minimalFace {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ polyhedronOfMatrix A b)
    (hne : minimalFace (polyhedronOfMatrix A b) e ≠ polyhedronOfMatrix A b) :
    (∀ I ∈ ℰ (minimalFace (polyhedronOfMatrix A b) e), I ⊆ pointActiveRows A b e) ∧
      ∀ F ∈ codimSuperfaces (polyhedronOfMatrix A b) (minimalFace (polyhedronOfMatrix A b) e) 1,
        F ≠ polyhedronOfMatrix A b →
          ∃ I ∈ ℰ (minimalFace (polyhedronOfMatrix A b) e), RepresentsFace A b F I := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  obtain ⟨hsub, hcov⟩ := hℰ _ ⟨hP.isFace_minimalFace he, minimalFace_nonempty _ e, hne⟩
  obtain ⟨hS, _, _⟩ := claim_minimalFace_activeSystem A b he
  exact ⟨fun I hI ↦ hS ▸ hsub I hI, hcov⟩

/-- The **simple enumerator** (line 291): subsets of $\mathcal{S}(K)$ of size $r - 1$. -/
noncomputable def simpleEnumerator (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : List (Finset (Fin m)) := by
  classical
  let S := maximalRowSystem A b K
  exact (S.powersetCard ((subMatrix A S).rank - 1)).toList

/-- The **rank-refined simple enumerator** (line 291): subsets of $\mathcal{S}(K)$ of size
$r - 1$ whose submatrix has full row rank $r - 1$. -/
noncomputable def rankRefinedSimpleEnumerator (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : List (Finset (Fin m)) := by
  classical
  let S := maximalRowSystem A b K
  exact (simpleEnumerator A b K).filter fun I ↦
    (subMatrix A I).rank = (subMatrix A S).rank - 1

theorem mem_rankRefinedSimpleEnumerator_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin m)} :
    I ∈ rankRefinedSimpleEnumerator A b K ↔
      I ⊆ maximalRowSystem A b K ∧
        I.card = (subMatrix A (maximalRowSystem A b K)).rank - 1 ∧
        (subMatrix A I).rank = (subMatrix A (maximalRowSystem A b K)).rank - 1 := by
  classical
  simp only [rankRefinedSimpleEnumerator, simpleEnumerator, List.mem_filter,
    Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
  exact and_assoc

theorem rank_eq_of_mem_rankRefinedSimpleEnumerator {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin m)}
    (hI : I ∈ rankRefinedSimpleEnumerator A b K) :
    (subMatrix A I).rank = (subMatrix A (maximalRowSystem A b K)).rank - 1 :=
  (mem_rankRefinedSimpleEnumerator_iff.mp hI).2.2

private lemma exists_subset_card_eq_rank_and_representsFace {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {S : Finset (Fin m)} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hFne : F.Nonempty) (hrep : RepresentsFace A b F S) :
    ∃ I : Finset (Fin m), I ⊆ S ∧ I.card = (subMatrix A S).rank ∧
      (subMatrix A I).rank = (subMatrix A S).rank ∧ RepresentsFace A b F I := by
  classical
  let v : S → (Fin n → ℝ) := fun i ↦ A i.1
  obtain ⟨ι, f, hfinj, hspan, hlin⟩ := exists_linearIndependent' ℝ v
  have : Finite ι := Finite.of_injective f hfinj
  cases nonempty_fintype ι
  let I : Finset (Fin m) := Finset.univ.image fun k : ι ↦ (f k).1
  have hIS : I ⊆ S := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩; exact (f k).2
  have hcard_eq : Fintype.card ι = I.card := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ hfinj (Subtype.ext h), Finset.card_univ]
  have hspanI : Submodule.span ℝ (Set.range fun i : I ↦ A i.1) =
      Submodule.span ℝ (Set.range v) := by
    rw [← hspan]; congr 1; ext w
    simp only [Set.mem_range, Function.comp_apply, v, I, Subtype.exists, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨(f k).1, ⟨k, rfl⟩, h⟩⟩
  have hrk_S : (subMatrix A S).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [← rank_transpose, Matrix.rank, Matrix.range_mulVecLin]; rfl
  have hcard : I.card = (subMatrix A S).rank := by
    rw [hrk_S, ← hspan, finrank_span_eq_card hlin, hcard_eq]
  have hrk_I : (subMatrix A I).rank = (subMatrix A S).rank := by
    rw [← rank_transpose, Matrix.rank, Matrix.range_mulVecLin]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : I ↦ A i.1)) = _
    rw [hspanI, ← hrk_S]
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀S : x₀ ∈ affineRowLocus A b S :=
    hrep ▸ (subset_affineSpan ℝ F hx₀ : x₀ ∈ (affineSpan ℝ F : Set _))
  refine ⟨I, hIS, hcard, hrk_I, hrep.trans (Subset.antisymm
    (fun y hy i hiI ↦ hy i (hIS hiI)) (fun y hy j hjS ↦ ?_))⟩
  have hj_mem : A j ∈ Submodule.span ℝ (Set.range fun i : I ↦ A i.1) := by
    rw [hspanI]; exact Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hj_mem
  have hdiff : (A *ᵥ WithLp.ofLp (y - x₀)) j = 0 := by
    change A j ⬝ᵥ WithLp.ofLp (y - x₀) = 0
    rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, WithLp.ofLp_sub, dotProduct_sub]
    have h0 : A i.1 ⬝ᵥ WithLp.ofLp y - A i.1 ⬝ᵥ WithLp.ofLp x₀ = 0 := by
      change (A *ᵥ WithLp.ofLp y) i.1 - (A *ᵥ WithLp.ofLp x₀) i.1 = 0
      rw [hy i.1 i.2, hx₀S i.1 (hIS i.2), sub_self]
    rw [h0, mul_zero]
  rw [WithLp.ofLp_sub, mulVec_sub, Pi.sub_apply, sub_eq_zero] at hdiff
  exact hdiff.trans (hx₀S j hjS)

/-- The rank-refined simple enumerator is a valid codimension-$1$ enumeration scheme for any
system $Ax \le b$ (both irredundant and redundant, line 356). -/
theorem isC1EScheme_rankRefinedSimpleEnumerator (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsC1EScheme A b (rankRefinedSimpleEnumerator A b) := by
  classical
  intro K hK
  set S_K := maximalRowSystem A b K
  set r := (subMatrix A S_K).rank
  refine ⟨fun I hI ↦ ?_, fun F hF _ ↦ ?_⟩
  · simp only [rankRefinedSimpleEnumerator, simpleEnumerator, List.mem_filter,
      Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq] at hI
    exact hI.1.1
  · obtain ⟨hFface, hKF, hcodim⟩ := mem_codimSuperfaces_iff.mp hF
    have hKrep := representsFace_maximalRowSystem hK.isNonemptyFace
    have hFrep := representsFace_maximalRowSystem hFface
    have hdimK := affineDim_add_rank_eq_of_representsFace hK.nonempty hKrep
    have hdimF := affineDim_add_rank_eq_of_representsFace hFface.nonempty hFrep
    have hP := isConvexPolyhedron_polyhedronOfMatrix A b
    have hdim_lt : affineDim K < affineDim F :=
      (hP.of_isFace hFface.isFace).affineDim_lt_of_isFace_ne
        (isFace_iff.mpr ((isFace_iff.mp hK.isFace).mono hFface.subset hKF)) hK.nonempty
        (fun hEq ↦ by rw [faceCodim_def, hEq, Nat.sub_self] at hcodim; omega)
    rw [faceCodim_def] at hcodim
    have hrk_F : (subMatrix A (maximalRowSystem A b F)).rank = r - 1 := by
      change affineDim K + r = n at hdimK; omega
    obtain ⟨I, hIF, hIcard, hIrk, hIrep⟩ :=
      exists_subset_card_eq_rank_and_representsFace hFface.nonempty hFrep
    refine ⟨I, ?_, hIrep⟩
    simp only [rankRefinedSimpleEnumerator, simpleEnumerator, List.mem_filter,
      Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
    exact ⟨⟨hIF.trans (maximalRowSystem_anti hKF), hIcard.trans hrk_F⟩, hIrk.trans hrk_F⟩

/-- The simple enumerator (line 291) is a valid codimension-$1$ enumeration scheme for any system
$Ax \le b$ (both irredundant and redundant, line 356). -/
theorem isC1EScheme_simpleEnumerator (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsC1EScheme A b (simpleEnumerator A b) := by
  classical
  intro K hK
  obtain ⟨_, hcov⟩ := isC1EScheme_rankRefinedSimpleEnumerator A b K hK
  refine ⟨fun I hI ↦ ?_, fun F hF hFP ↦ ?_⟩
  · simp only [simpleEnumerator, Finset.mem_toList, Finset.mem_powersetCard] at hI; exact hI.1
  · obtain ⟨I, hI, hIrep⟩ := hcov F hF hFP
    simp only [rankRefinedSimpleEnumerator, List.mem_filter] at hI
    exact ⟨I, hI.1, hIrep⟩

/-- The **proper simple enumerator** (line 291): returns `[]` when $r \le 1$ (since no proper
codimension-$1$ superface exists) and `simpleEnumerator A b K` when $1 < r$. -/
noncomputable def properSimpleEnumerator (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : List (Finset (Fin m)) :=
  if 1 < (subMatrix A (maximalRowSystem A b K)).rank then simpleEnumerator A b K else []

/-- The proper simple enumerator (line 291) is a valid codimension-$1$ enumeration scheme for any
system $Ax \le b$. -/
theorem isC1EScheme_properSimpleEnumerator (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsC1EScheme A b (properSimpleEnumerator A b) := by
  intro K hK
  obtain ⟨hsub, hcov⟩ := isC1EScheme_simpleEnumerator A b K hK
  refine ⟨fun I hI ↦ ?_, fun F hF hFP ↦ ?_⟩
  · dsimp only [properSimpleEnumerator] at hI
    split_ifs at hI
    · exact hsub I hI
    · exact absurd hI List.not_mem_nil
  · obtain ⟨hFface, hKF, hcodim⟩ := mem_codimSuperfaces_iff.mp hF
    have hP := isConvexPolyhedron_polyhedronOfMatrix A b
    have hdim_KF : affineDim K < affineDim F :=
      (hP.of_isFace hFface.isFace).affineDim_lt_of_isFace_ne
        (isFace_iff.mpr ((isFace_iff.mp hK.isFace).mono hFface.subset hKF)) hK.nonempty
        (fun hEq ↦ by rw [faceCodim_def, hEq, Nat.sub_self] at hcodim; omega)
    have hdim_FP : affineDim F < affineDim (polyhedronOfMatrix A b) :=
      hP.affineDim_lt_of_isFace_ne hFface.isFace hFface.nonempty hFP
    have hdim_P : affineDim (polyhedronOfMatrix A b) ≤ n := by
      rw [affineDim_def]
      calc Module.finrank ℝ (vectorSpan ℝ (polyhedronOfMatrix A b))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
        _ = n := finrank_euclideanSpace_fin
    rw [faceCodim_def] at hcodim
    have hdimK := affineDim_add_rank_eq_of_representsFace hK.nonempty
      (representsFace_maximalRowSystem hK.isNonemptyFace)
    have hr : 1 < (subMatrix A (maximalRowSystem A b K)).rank := by omega
    simp only [properSimpleEnumerator, hr, ↓reduceIte]
    exact hcov F hF hFP

/-- In the full-dimensional case $\dim(\mathcal{P}) = n$, `properSimpleEnumerator A b K = []` for
every facet $K$ of $\mathcal{P}$ (line 291, $r = 1$). -/
theorem properSimpleEnumerator_eq_nil_of_isFacet {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hfull : affineDim (polyhedronOfMatrix A b) = n)
    (hK : IsFacet (polyhedronOfMatrix A b) K) :
    properSimpleEnumerator A b K = [] := by
  obtain ⟨hKface, hKne, _, hKdim⟩ := isFacet_iff.mp hK
  have hdimK := affineDim_add_rank_eq_of_representsFace hKne
    (representsFace_maximalRowSystem ⟨hKface, hKne⟩)
  have hnot : ¬ 1 < (subMatrix A (maximalRowSystem A b K)).rank := by omega
  simp only [properSimpleEnumerator, hnot, ↓reduceIte]

/-- The **efficient C1E scheme** (line 287): directly enumerates $\mathcal{S}(F)$ over all
proper codimension-$1$ superfaces $F \in \mathcal{F}_1(K)$ ($F \neq \mathcal{P}$). -/
noncomputable def efficientC1EScheme (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : List (Finset (Fin m)) := by
  classical
  let hP := isConvexPolyhedron_polyhedronOfMatrix A b
  exact ((hP.finite_faces.toFinset.filter fun F ↦
    F ∈ codimSuperfaces (polyhedronOfMatrix A b) K 1 ∧
      F ≠ polyhedronOfMatrix A b).toList).map (maximalRowSystem A b)

/-- The efficient C1E scheme (line 287) is a valid codimension-$1$ enumeration scheme. -/
theorem isC1EScheme_efficientC1EScheme (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsC1EScheme A b (efficientC1EScheme A b) := by
  classical
  intro K _
  refine ⟨fun I hI ↦ ?_, fun F hF hFP ↦ ?_⟩
  · simp only [efficientC1EScheme, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Set.Finite.mem_toFinset] at hI
    obtain ⟨F, ⟨_, hF_codim, _⟩, rfl⟩ := hI
    exact maximalRowSystem_anti (mem_codimSuperfaces_iff.mp hF_codim).2.1
  · obtain ⟨hFface, _, _⟩ := mem_codimSuperfaces_iff.mp hF
    refine ⟨maximalRowSystem A b F, ?_, representsFace_maximalRowSystem hFface⟩
    simp only [efficientC1EScheme, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    exact ⟨F, ⟨hFface.isFace, hF, hFP⟩, rfl⟩

/-- Every subsystem enumerated by `efficientC1EScheme A b K` represents a proper nonempty face of
`polyhedronOfMatrix A b`. -/
theorem efficientC1EScheme_spec_proper {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin m)}
    (hI : I ∈ efficientC1EScheme A b K) :
    ∃ G, IsProperNonemptyFace (polyhedronOfMatrix A b) G ∧ RepresentsFace A b G I := by
  classical
  simp only [efficientC1EScheme, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Set.Finite.mem_toFinset] at hI
  obtain ⟨G, ⟨_, hG_codim, hGP⟩, rfl⟩ := hI
  obtain ⟨hGface, _, _⟩ := mem_codimSuperfaces_iff.mp hG_codim
  exact ⟨G, ⟨hGface.isFace, hGface.nonempty, hGP⟩, representsFace_maximalRowSystem hGface⟩

/-- For any facet $K$ of $\mathcal{P}$, `efficientC1EScheme A b K = []`. -/
theorem efficientC1EScheme_eq_nil_of_isFacet {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsFacet (polyhedronOfMatrix A b) K) :
    efficientC1EScheme A b K = [] := by
  classical
  rw [List.eq_nil_iff_forall_not_mem]
  intro I hI
  simp only [efficientC1EScheme, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Set.Finite.mem_toFinset] at hI
  obtain ⟨F, ⟨_, hF_codim, hFP⟩, _⟩ := hI
  obtain ⟨hFface, _, hcodim⟩ := mem_codimSuperfaces_iff.mp hF_codim
  have hKdim := (isFacet_iff.mp hK).2.2.2
  have hFdim_lt := (isConvexPolyhedron_polyhedronOfMatrix A b).affineDim_lt_of_isFace_ne
    hFface.isFace hFface.nonempty hFP
  rw [faceCodim_def] at hcodim
  omega

end CodimOneEnumeration

/-! ### Procedure `ESC` (`de:qm1p2`) -/

section EscapeProcedure

variable {m n : ℕ}

/-- Projection formula $\pi_p = p - \hat{A}^+ \hat{A} (p - e_0)$ in Definition `de:qm1p2`. -/
noncomputable def escProj {k : Type*} [Fintype k] (Ahat : Matrix k (Fin n) ℝ)
    (e₀ p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  p - WithLp.toLp 2 ((Ahat.pinv * Ahat) *ᵥ WithLp.ofLp (p - e₀))

theorem escProj_def {k : Type*} [Fintype k] (Ahat : Matrix k (Fin n) ℝ)
    (e₀ p : EuclideanSpace ℝ (Fin n)) :
    escProj Ahat e₀ p = p - WithLp.toLp 2 ((Ahat.pinv * Ahat) *ᵥ WithLp.ofLp (p - e₀)) := by
  rfl

/-- When $e_0$ satisfies $A_I e_0 = b_I$ and $X$ is nonempty with
$\mathcal{A}(X) = \{x \mid A_I x = b_I\}$, `escProj (subMatrix A I) e₀ p` equals
`affineHullProj X p`. -/
theorem escProj_eq_affineHullProj {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (hspan : (affineSpan ℝ X : Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b I)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ affineRowLocus A b I)
    (p : EuclideanSpace ℝ (Fin n)) :
    escProj (subMatrix A I) e₀ p = affineHullProj X p := by
  let Ahat := subMatrix A I
  let π := escProj Ahat e₀ p
  symm; rw [eq_affineHullProj_iff hX]
  have hπ_locus : π ∈ affineRowLocus A b I := by
    rw [mem_affineRowLocus_iff_subMatrix_mulVec]
    change Ahat *ᵥ WithLp.ofLp π = subRhs b I
    simp only [π, escProj_def, WithLp.ofLp_sub, mulVec_sub, mulVec_mulVec]
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self Ahat, sub_sub_cancel]
    exact mem_affineRowLocus_iff_subMatrix_mulVec.mp he₀
  refine ⟨by rw [← SetLike.mem_coe, hspan]; exact hπ_locus, fun y hy ↦ ?_⟩
  have hyI : y ∈ affineRowLocus A b I := by rwa [← hspan, SetLike.mem_coe]
  have hAyπ : Ahat *ᵥ WithLp.ofLp (y - π) = 0 := by
    rw [WithLp.ofLp_sub, mulVec_sub, mem_affineRowLocus_iff_subMatrix_mulVec.mp hyI,
      mem_affineRowLocus_iff_subMatrix_mulVec.mp hπ_locus, sub_self]
  have hdot : (WithLp.ofLp (p - π)) ⬝ᵥ (WithLp.ofLp (y - π)) = 0 := by
    have hpπ : WithLp.ofLp (p - π) = (Ahat.pinv * Ahat) *ᵥ WithLp.ofLp (p - e₀) := by
      simp [π, escProj_def]
    have hsymm : (Ahat.pinv * Ahat)ᵀ = Ahat.pinv * Ahat := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_pinv_mul Ahat).eq
    rw [hpπ, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm,
      ← mulVec_mulVec, hAyπ, mulVec_zero, zero_dotProduct]
  rw [PiLp.inner_apply]; simpa [dotProduct, mul_comm] using hdot

/-- **Procedure `ESC` (`\label{de:qm1p2}`, lines 301–314)**: given subsystem `I`, $e_0$, and $p$,
sets $\pi_p \leftarrow p - A_I^+ A_I (p - e_0)$,
$t_0 \leftarrow \max \{t \in [0, 1] \mid e_0 + t (\pi_p - e_0) \in \mathcal{P}\}$, and returns
$e'_0 = e_0 + t_0 (\pi_p - e_0)$. -/
noncomputable def escStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) (e₀ p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let π := escProj (subMatrix A I) e₀ p
  let t₀ := sSup {t ∈ Icc (0 : ℝ) 1 | e₀ + t • (π - e₀) ∈ polyhedronOfMatrix A b}
  e₀ + t₀ • (π - e₀)

theorem escStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) (e₀ p : EuclideanSpace ℝ (Fin n)) :
    escStep A b I e₀ p =
      let π := escProj (subMatrix A I) e₀ p
      let t₀ := sSup {t ∈ Icc (0 : ℝ) 1 | e₀ + t • (π - e₀) ∈ polyhedronOfMatrix A b}
      e₀ + t₀ • (π - e₀) := by rfl

/-- When $e_0 \in \mathcal{P}$ and $A_I e_0 = b_I$, `escStep` agrees with the face-projection
step `e₀ + escapeStep P X e₀ p • (affineHullProj X p - e₀)`. -/
theorem escStep_eq_escapeStep {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (hspan : (affineSpan ℝ X : Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b I)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ affineRowLocus A b I)
    (p : EuclideanSpace ℝ (Fin n)) :
    escStep A b I e₀ p =
      e₀ + escapeStep (polyhedronOfMatrix A b) X e₀ p • (affineHullProj X p - e₀) := by
  simp only [escStep_def, escProj_eq_affineHullProj hX hspan he₀ p, escapeStep_def]

/-- For $e_0 \in \mathcal{P}$ satisfying $A_I e_0 = b_I$, `escStep A b I e₀ p` lies in
$\mathcal{P}$. -/
theorem escStep_mem_polyhedron {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {e₀ : EuclideanSpace ℝ (Fin n)}
    (he₀P : e₀ ∈ polyhedronOfMatrix A b) (he₀I : e₀ ∈ affineRowLocus A b I)
    (p : EuclideanSpace ℝ (Fin n)) :
    escStep A b I e₀ p ∈ polyhedronOfMatrix A b := by
  rw [escStep_eq_escapeStep ⟨e₀, he₀I⟩ (coe_affineSpan_affineRowLocus A b I) he₀I p]
  exact add_escapeStep_smul_mem (isClosed_polyhedronOfMatrix A b) (affineRowLocus A b I) he₀P p

/-- `escStep A b I e₀ p ≠ e₀` iff there is an escape from $e_0$ toward $p$ along `X`. -/
theorem escStep_ne_self_iff_hasEscapeAlong {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (hspan : (affineSpan ℝ X : Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b I)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀P : e₀ ∈ polyhedronOfMatrix A b)
    (he₀I : e₀ ∈ affineRowLocus A b I) (p : EuclideanSpace ℝ (Fin n)) :
    escStep A b I e₀ p ≠ e₀ ↔ HasEscapeAlong (polyhedronOfMatrix A b) X e₀ p := by
  rw [escStep_eq_escapeStep hX hspan he₀I p,
    hasEscapeAlong_iff_exists_pos (isClosed_polyhedronOfMatrix A b) hX he₀P]
  set t₀ := escapeStep (polyhedronOfMatrix A b) X e₀ p
  set π := affineHullProj X p
  have ht₀_mem := escapeStep_mem_Icc X he₀P p
  have hstep_mem := add_escapeStep_smul_mem (isClosed_polyhedronOfMatrix A b) X he₀P p
  refine ⟨fun hne ↦ ⟨fun hπ ↦ hne (by simp [hπ]), t₀, ⟨lt_of_le_of_ne ht₀_mem.1 fun h0 ↦
    hne (by simp [← h0]), ht₀_mem.2⟩, hstep_mem⟩, fun ⟨hπ, t, ht, htP⟩ heq ↦ ?_⟩
  have ht₀_pos : 0 < t₀ := ht.1.trans_le (le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨⟨ht.1.le, ht.2⟩, htP⟩)
  have hzero : t₀ • (π - e₀) = 0 := by simpa [add_sub_cancel_left] using congrArg (· - e₀) heq
  exact (smul_eq_zero.mp hzero).elim ht₀_pos.ne' (fun h ↦ hπ (sub_eq_zero.mp h))

theorem isEscapeAlong_escStep_of_ne {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (hspan : (affineSpan ℝ X : Set (EuclideanSpace ℝ (Fin n))) = affineRowLocus A b I)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀P : e₀ ∈ polyhedronOfMatrix A b)
    (he₀I : e₀ ∈ affineRowLocus A b I) {p : EuclideanSpace ℝ (Fin n)}
    (hne : escStep A b I e₀ p ≠ e₀) :
    IsEscapeAlong (polyhedronOfMatrix A b) X e₀ p (escStep A b I e₀ p) := by
  obtain ⟨e', _, he'_ne, t₀, ht₀, hmax, rfl⟩ :=
    (escStep_ne_self_iff_hasEscapeAlong hX hspan he₀P he₀I p).mp hne
  have ht₀_eq : escapeStep (polyhedronOfMatrix A b) X e₀ p = t₀ :=
    le_antisymm (csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa using he₀P⟩⟩ fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1.1 with rfl | hs_pos
      · exact ht₀.1.le
      · exact hmax.2 ⟨⟨hs_pos, hs.1.2⟩, hs.2⟩)
      (le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨⟨ht₀.1.le, ht₀.2⟩, hmax.1.2⟩)
  rw [escStep_eq_escapeStep hX hspan he₀I p, ht₀_eq]
  exact ⟨hX, he'_ne, t₀, ht₀, hmax, rfl⟩

/-- **Interior escape projection property (line 364)**: if $e_0 \in F$, `I` represents the face
$F$ of $\mathcal{P}$, and `escStep A b I e₀ p` lands in $F^\circ$, then
`escStep A b I e₀ p = affineHullProj F p`. -/
theorem escStep_eq_affineHullProj_of_mem_intrinsicInterior {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {I : Finset (Fin m)} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsFace (polyhedronOfMatrix A b) F) {e₀ : EuclideanSpace ℝ (Fin n)} (he₀F : e₀ ∈ F)
    (hrep : RepresentsFace A b F I) {p : EuclideanSpace ℝ (Fin n)}
    (hint : escStep A b I e₀ p ∈ intrinsicInterior ℝ F) :
    escStep A b I e₀ p = affineHullProj F p := by
  have he₀P : e₀ ∈ polyhedronOfMatrix A b := (isFace_iff.mp hF).subset he₀F
  have he₀I : e₀ ∈ affineRowLocus A b I :=
    hrep ▸ (subset_affineSpan ℝ F he₀F : e₀ ∈ (affineSpan ℝ F : Set _))
  rw [escStep_eq_escapeStep ⟨e₀, he₀F⟩ hrep he₀I p] at hint ⊢
  set t₀ := escapeStep (polyhedronOfMatrix A b) F e₀ p
  set π := affineHullProj F p
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := escapeStep_mem_Icc F he₀P p
  rcases eq_or_lt_of_le ht₀_mem.2 with ht₀1 | ht₀_lt1
  · rw [ht₀1, one_smul, add_sub_cancel]
  · exfalso
    have hdir : π - (e₀ + t₀ • (π - e₀)) ∈ (affineSpan ℝ F).direction := by
      rw [show π - (e₀ + t₀ • (π - e₀)) = (1 - t₀) • (π - e₀) by module]
      exact Submodule.smul_mem _ (1 - t₀)
        (AffineSubspace.vsub_mem_direction (affineHullProj_mem_affineSpan ⟨e₀, he₀F⟩ p)
          (subset_affineSpan ℝ F he₀F))
    obtain ⟨δ, hmemF, hδ⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hint
      hdir).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    have hstep_eq : (e₀ + t₀ • (π - e₀)) + δ • (π - (e₀ + t₀ • (π - e₀))) =
        e₀ + (t₀ + δ * (1 - t₀)) • (π - e₀) := by module
    have hIcc : t₀ + δ * (1 - t₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [ht₀_mem.1, hδ.1, ht₀_lt1], by nlinarith [ht₀_lt1, hδ.2]⟩
    have hmemP : e₀ + (t₀ + δ * (1 - t₀)) • (π - e₀) ∈ polyhedronOfMatrix A b :=
      hstep_eq ▸ (isFace_iff.mp hF).subset hmemF
    have hle : t₀ + δ * (1 - t₀) ≤ t₀ :=
      le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨hIcc, hmemP⟩
    nlinarith [hδ.1, sub_pos.mpr ht₀_lt1]

end EscapeProcedure

end Papers.arxiv_2302_09139
