module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04146.MetaEnsemble
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Configuration-Constrained Polytopes and Polytopic Information Ensembles

This module formalizes Sections 6.1, 6.2, 6.4, and the numerical matrices and algebraic-geometric
consistency conditions of Sections 6.7--6.8 of Boris Houska, *Intrinsic Separation Principles*
(`arXiv:2307.04146v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_04146.configCone`: configuration cone `𝒢 = {y | G y ≤ 0}` (Section 6.1).
- `Papers.arxiv_2307_04146.polytopeSet`, `Papers.arxiv_2307_04146.polytopeCompact`:
  parametric polytope `P(y) = {x | Y x ≤ y}` and its `Compacts` packaging.
- `Papers.arxiv_2307_04146.IsVertexRepresentation`,
  `Papers.arxiv_2307_04146.polytopeSet_subset_convexHull_biUnion`: joint halfspace/vertex
  representation on `configCone G` and the vertex convex-combination inclusion lemma.
- `Papers.arxiv_2307_04146.paramPolytope`, `Papers.arxiv_2307_04146.polytopicSetFamily`,
  `Papers.arxiv_2307_04146.polytopicEnsemble`: parameter polytope `ℙ(z)` and polytopic
  information ensemble `𝔓(z)` (Section 6.2).
- `Papers.arxiv_2307_04146.metaCone`, `Papers.arxiv_2307_04146.IsMetaVertexRepresentation`,
  `Papers.arxiv_2307_04146.extremeVertexIndices`,
  `Papers.arxiv_2307_04146.convexHull_extremeVertexPolytopes_eq_iUnion`: Section 6.4 extreme
  vertex polytopes and Equation `\label{eq::extremeConvex}`.
- `Papers.arxiv_2307_04146.ex68A`, ..., `Papers.arxiv_2307_04146.ex68VBar`: Section 6.8
  numerical illustration data, `\label{eq::agrelation}` identities (`G * Y = 0`, `Z₁ * Y = 0`,
  `H * Z * Y = 0`), counterexample `H * Z ≠ 0`, and boundedness/non-vacuity checks.

## Source correspondence

- `paper.tex` lines 1053--1067 (Section 6.1): `configCone`, `polytopeSet`, `polytopeCompact`,
  `IsVertexRepresentation`, `polytopeSet_subset_convexHull_biUnion`.
- `paper.tex` lines 1069--1079 (Section 6.2): `paramPolytope`, `polytopicSetFamily`,
  `isInformationEnsemble_polytopicSetFamily`, `polytopicEnsemble`.
- `paper.tex` lines 1126--1155 (Section 6.4): `metaCone`, `IsMetaVertexRepresentation`,
  `extremeVertexIndices`, `convex_biUnion_polytopicSetFamily`,
  `convexHull_extremeVertexPolytopes_eq_iUnion`.
- `paper.tex` lines 1323--1442 (Sections 6.7--6.8): Section 6.8
  matrices and vectors, algebraic consistency checks, and boundedness/non-vacuity proofs.

## Source notes

- In Section 6.2 (`paper.tex` line 1078), `𝔓(z)` is described as an information ensemble for any
  `z`; when `paramPolytope G Z z = ∅`, `polytopicSetFamily Y G Z z = ∅`, so `⊥ ∉ 𝔓(z)` under
  `IsInformationEnsemble`. Accordingly `isInformationEnsemble_polytopicSetFamily` requires
  `(paramPolytope G Z z).Nonempty`.
- In Section 6.7 (`\label{eq::agrelation}`, line 1327), `H Z = 0` is listed; in Section 6.8,
  `H * Z ≠ 0`, while `H * Z * Y = 0` holds and suffices for center-shift invariance of
  `H * (Z * Y * x̄ + ζˢ) ≤ 0`.
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric
open scoped Matrix

/-! ### Section 6.1: Configuration-Constrained Polytopes -/

section ConfigPolytopes

/-- The configuration cone `𝒢 = {y ∈ ℝ^m | G y ≤ 0}` (Section 6.1, line 1060). -/
def configCone {n_G m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {y | ∀ r, (G *ᵥ y) r ≤ 0}

/-- Unapplied unfolding of `configCone`. -/
theorem configCone_def {n_G m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ) :
    configCone G = {y : Fin m → ℝ | ∀ r, (G *ᵥ y) r ≤ 0} := by
  unfold configCone; rfl

/-- Membership characterization for `configCone G`. -/
@[simp, grind =]
theorem mem_configCone_iff {n_G m : ℕ} {G : Matrix (Fin n_G) (Fin m) ℝ} {y : Fin m → ℝ} :
    y ∈ configCone G ↔ ∀ r, (G *ᵥ y) r ≤ 0 := by
  unfold configCone; rfl

private noncomputable def matrixRowAffine {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k → ℝ) (r : Fin k) : (Fin d → ℝ) →ᴬ[ℝ] ℝ :=
  let ℓ : (Fin d → ℝ) →L[ℝ] ℝ := ∑ j : Fin d, M r j • ContinuousLinearMap.proj j
  ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin d → ℝ) (c r)

private lemma matrixRowAffine_apply {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) (c : Fin k → ℝ)
    (r : Fin k) (y : Fin d → ℝ) :
    matrixRowAffine M c r y = (M *ᵥ y) r - c r := by
  simp [matrixRowAffine, Matrix.mulVec, dotProduct]

/-- The configuration cone `configCone G` is a convex polyhedron. -/
theorem isConvexPolyhedron_configCone {n_G m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ) :
    TauCeti.IsConvexPolyhedron (configCone G) := by
  have heq : configCone G = {y : Fin m → ℝ | ∀ r, matrixRowAffine G 0 r y ≤ 0} := by
    ext y; simp [matrixRowAffine_apply]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (matrixRowAffine G 0)

/-- The configuration cone `configCone G` is closed in `Fin m → ℝ`. -/
theorem isClosed_configCone {n_G m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ) :
    IsClosed (configCone G) :=
  (isConvexPolyhedron_configCone G).isClosed

/-- The configuration cone `configCone G` is convex. -/
theorem convex_configCone {n_G m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ) :
    Convex ℝ (configCone G) :=
  (isConvexPolyhedron_configCone G).convex

/-- The origin `0` belongs to `configCone G`. -/
theorem zero_mem_configCone {n_G m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ) :
    (0 : Fin m → ℝ) ∈ configCone G := by
  rw [mem_configCone_iff]; intro r; simp

/-- `configCone G` is closed under scaling by nonnegative scalars (`0 ≤ t`). -/
theorem smul_mem_configCone {n_G m : ℕ} {G : Matrix (Fin n_G) (Fin m) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {y : Fin m → ℝ} (hy : y ∈ configCone G) :
    t • y ∈ configCone G := by
  rw [mem_configCone_iff] at hy ⊢
  intro r
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hy r)

/-- The parametric halfspace polytope `P(y) = {x ∈ ℝ^n | Y x ≤ y}` (Section 6.1, line 1059). -/
def polytopeSet {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Set (StateSpace n) :=
  {x | ∀ i, (Y *ᵥ x.ofLp) i ≤ y i}

/-- Unapplied unfolding of `polytopeSet`. -/
theorem polytopeSet_def {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    polytopeSet Y y = {x : StateSpace n | ∀ i, (Y *ᵥ x.ofLp) i ≤ y i} := by
  unfold polytopeSet; rfl

/-- Membership characterization for `polytopeSet Y y`. -/
@[simp, grind =]
theorem mem_polytopeSet_iff {m n : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {x : StateSpace n} :
    x ∈ polytopeSet Y y ↔ ∀ i, (Y *ᵥ x.ofLp) i ≤ y i := by
  unfold polytopeSet; rfl

/-- Monotonicity of `polytopeSet Y` in the facet offset parameter `y`. -/
theorem polytopeSet_mono {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) {y₁ y₂ : Fin m → ℝ}
    (hy : ∀ i, y₁ i ≤ y₂ i) :
    polytopeSet Y y₁ ⊆ polytopeSet Y y₂ := by
  intro x hx; rw [mem_polytopeSet_iff] at hx ⊢; exact fun i ↦ (hx i).trans (hy i)

private noncomputable def stateRowAffine {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (i : Fin m) : StateSpace n →ᴬ[ℝ] ℝ :=
  let ℓ : StateSpace n →L[ℝ] ℝ := ∑ j : Fin n, Y i j • EuclideanSpace.proj j
  ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ (StateSpace n) (y i)

private lemma stateRowAffine_apply {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (i : Fin m) (x : StateSpace n) :
    stateRowAffine Y y i x = (Y *ᵥ x.ofLp) i - y i := by
  simp [stateRowAffine, Matrix.mulVec, dotProduct]

/-- Every `polytopeSet Y y` is a convex polyhedron in `StateSpace n`. -/
theorem isConvexPolyhedron_polytopeSet {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (polytopeSet Y y) := by
  have heq : polytopeSet Y y = {x : StateSpace n | ∀ i, stateRowAffine Y y i x ≤ 0} := by
    ext x; simp [stateRowAffine_apply]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (stateRowAffine Y y)

/-- `polytopeSet Y y` is closed in `StateSpace n`. -/
theorem isClosed_polytopeSet {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsClosed (polytopeSet Y y) :=
  (isConvexPolyhedron_polytopeSet Y y).isClosed

/-- `polytopeSet Y y` is convex in `StateSpace n`. -/
theorem convex_polytopeSet {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    Convex ℝ (polytopeSet Y y) :=
  (isConvexPolyhedron_polytopeSet Y y).convex

/-- Packaging a bounded `polytopeSet Y y` as an element of `Compacts (StateSpace n)`. -/
def polytopeCompact {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (polytopeSet Y y)) : Compacts (StateSpace n) :=
  ⟨polytopeSet Y y, isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polytopeSet Y y, hbdd⟩⟩

/-- Unapplied unfolding of `polytopeCompact`. -/
theorem polytopeCompact_def {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (polytopeSet Y y)) :
    polytopeCompact Y y hbdd =
      ⟨polytopeSet Y y, isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polytopeSet Y y, hbdd⟩⟩ := by
  unfold polytopeCompact; rfl

/-- Underlying set of `polytopeCompact Y y hbdd`. -/
@[simp, grind =]
theorem coe_polytopeCompact {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (polytopeSet Y y)) :
    (polytopeCompact Y y hbdd : Set (StateSpace n)) = polytopeSet Y y := by
  unfold polytopeCompact; rfl

/-- Membership characterization for `polytopeCompact Y y hbdd`. -/
@[simp, grind =]
theorem mem_polytopeCompact_iff {m n : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {hbdd : Bornology.IsBounded (polytopeSet Y y)} {x : StateSpace n} :
    x ∈ polytopeCompact Y y hbdd ↔ ∀ i, (Y *ᵥ x.ofLp) i ≤ y i := by
  rw [← SetLike.mem_coe, coe_polytopeCompact, mem_polytopeSet_iff]

/-- Joint halfspace/vertex representation of `Y` with configuration cone `G` and vertex maps `Λ`
(Section 6.1, line 1065): `P(y) = conv(Λ₁ y, ..., Λ_ν y) ↔ y ∈ 𝒢`. -/
def IsVertexRepresentation {m n n_G ν : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ y : Fin m → ℝ,
    polytopeSet Y y = convexHull ℝ (Set.range fun i ↦ WithLp.toLp 2 (Λ i *ᵥ y)) ↔
      y ∈ configCone G

/-- Unfolding characterization of `IsVertexRepresentation`. -/
theorem isVertexRepresentation_iff {m n n_G ν : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} :
    IsVertexRepresentation Y G Λ ↔
      ∀ y : Fin m → ℝ,
        polytopeSet Y y = convexHull ℝ (Set.range fun i ↦ WithLp.toLp 2 (Λ i *ᵥ y)) ↔
          y ∈ configCone G := by
  unfold IsVertexRepresentation; rfl

/-- Under `IsVertexRepresentation Y G Λ`, every `y ∈ configCone G` has vertex hull `P(y)`. -/
theorem polytopeSet_eq_convexHull_of_isVertexRepresentation {m n n_G ν : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} (hΛ : IsVertexRepresentation Y G Λ)
    {y : Fin m → ℝ} (hy : y ∈ configCone G) :
    polytopeSet Y y = convexHull ℝ (Set.range fun i ↦ WithLp.toLp 2 (Λ i *ᵥ y)) :=
  (isVertexRepresentation_iff.mp hΛ y).mpr hy

/-- Under `IsVertexRepresentation Y G Λ`, `polytopeSet Y y` is bounded for `y ∈ configCone G`. -/
theorem isBounded_polytopeSet_of_isVertexRepresentation {m n n_G ν : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} (hΛ : IsVertexRepresentation Y G Λ)
    {y : Fin m → ℝ} (hy : y ∈ configCone G) :
    Bornology.IsBounded (polytopeSet Y y) := by
  rw [polytopeSet_eq_convexHull_of_isVertexRepresentation hΛ hy]
  exact (Set.finite_range _).isCompact.convexHull.isBounded

private noncomputable def vertexLinearMap {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] StateSpace n :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin M)

/-- Key vertex convex-combination inclusion lemma (Section 6.1): if `IsVertexRepresentation Y G Λ`
and `y ∈ convexHull ℝ s` with `s ⊆ configCone G`, then
`polytopeSet Y y ⊆ convexHull ℝ (⋃ y' ∈ s, polytopeSet Y y')`. -/
theorem polytopeSet_subset_convexHull_biUnion {m n n_G ν : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} (hΛ : IsVertexRepresentation Y G Λ)
    {s : Set (Fin m → ℝ)} (hs : s ⊆ configCone G) {y : Fin m → ℝ} (hy : y ∈ convexHull ℝ s) :
    polytopeSet Y y ⊆ convexHull ℝ (⋃ y' ∈ s, polytopeSet Y y') := by
  have hy_cone : y ∈ configCone G := (convex_configCone G).convexHull_subset_iff.mpr hs hy
  rw [polytopeSet_eq_convexHull_of_isVertexRepresentation hΛ hy_cone]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨i, rfl⟩
  have himg_sub : (vertexLinearMap (Λ i)) '' s ⊆ ⋃ y' ∈ s, polytopeSet Y y' := by
    rintro _ ⟨y', hy', rfl⟩
    refine mem_iUnion₂.mpr ⟨y', hy', ?_⟩
    rw [polytopeSet_eq_convexHull_of_isVertexRepresentation hΛ (hs hy')]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hmem_img : vertexLinearMap (Λ i) y ∈ (vertexLinearMap (Λ i)) '' convexHull ℝ s :=
    ⟨y, hy, rfl⟩
  rw [LinearMap.image_convexHull] at hmem_img
  exact convexHull_mono himg_sub hmem_img

end ConfigPolytopes

/-! ### Section 6.2: Polytopic Information Ensembles -/

section PolytopicEnsembles

/-- The parameter polytope `ℙ(z) = {y ∈ ℝ^m | G y ≤ 0 ∧ Z y ≤ z}` (Section 6.2, line 1076). -/
def paramPolytope {n_G l m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) : Set (Fin m → ℝ) :=
  {y | y ∈ configCone G ∧ ∀ r, (Z *ᵥ y) r ≤ z r}

/-- Unapplied unfolding of `paramPolytope`. -/
theorem paramPolytope_def {n_G l m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) :
    paramPolytope G Z z = {y : Fin m → ℝ | y ∈ configCone G ∧ ∀ r, (Z *ᵥ y) r ≤ z r} := by
  unfold paramPolytope; rfl

/-- Membership characterization for `paramPolytope G Z z`. -/
theorem mem_paramPolytope_iff {n_G l m : ℕ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Z : Matrix (Fin l) (Fin m) ℝ} {z : Fin l → ℝ} {y : Fin m → ℝ} :
    y ∈ paramPolytope G Z z ↔ y ∈ configCone G ∧ ∀ r, (Z *ᵥ y) r ≤ z r := by
  unfold paramPolytope; rfl

/-- Every parameter vector in `paramPolytope G Z z` lies in `configCone G`. -/
theorem paramPolytope_subset_configCone {n_G l m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) :
    paramPolytope G Z z ⊆ configCone G :=
  fun _ hy ↦ (mem_paramPolytope_iff.mp hy).1

/-- Monotonicity of `paramPolytope G Z` in the parameter vector `z`. -/
theorem paramPolytope_mono {n_G l m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) {z₁ z₂ : Fin l → ℝ} (hz : ∀ r, z₁ r ≤ z₂ r) :
    paramPolytope G Z z₁ ⊆ paramPolytope G Z z₂ := by
  intro y hy; rw [mem_paramPolytope_iff] at hy ⊢; exact ⟨hy.1, fun r ↦ (hy.2 r).trans (hz r)⟩

/-- `paramPolytope G Z z` is a convex polyhedron in `Fin m → ℝ`. -/
theorem isConvexPolyhedron_paramPolytope {n_G l m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) :
    TauCeti.IsConvexPolyhedron (paramPolytope G Z z) := by
  have heq : paramPolytope G Z z =
      configCone G ∩ {y : Fin m → ℝ | ∀ r, matrixRowAffine Z z r y ≤ 0} := by
    ext y; simp [mem_paramPolytope_iff, matrixRowAffine_apply]
  rw [heq]
  exact (isConvexPolyhedron_configCone G).inter
    (TauCeti.isConvexPolyhedron_setOf_forall (matrixRowAffine Z z))

/-- `paramPolytope G Z z` is closed in `Fin m → ℝ`. -/
theorem isClosed_paramPolytope {n_G l m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) :
    IsClosed (paramPolytope G Z z) :=
  (isConvexPolyhedron_paramPolytope G Z z).isClosed

/-- `paramPolytope G Z z` is convex in `Fin m → ℝ`. -/
theorem convex_paramPolytope {n_G l m : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) :
    Convex ℝ (paramPolytope G Z z) :=
  (isConvexPolyhedron_paramPolytope G Z z).convex

/-- The polytopic set family `𝔓(z) = {X ∈ 𝕂_c^n | ∃ y ∈ ℙ(z), X ⊆ P(y)}`
(Section 6.2, line 1072). -/
def polytopicSetFamily {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) :
    Set (Compacts (StateSpace n)) :=
  {X | ∃ y ∈ paramPolytope G Z z, (X : Set (StateSpace n)) ⊆ polytopeSet Y y}

/-- Unapplied unfolding of `polytopicSetFamily`. -/
theorem polytopicSetFamily_def {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ) :
    polytopicSetFamily Y G Z z =
      {X : Compacts (StateSpace n) |
        ∃ y ∈ paramPolytope G Z z, (X : Set (StateSpace n)) ⊆ polytopeSet Y y} := by
  unfold polytopicSetFamily; rfl

/-- Membership characterization for `polytopicSetFamily Y G Z z`. -/
@[simp, grind =]
theorem mem_polytopicSetFamily_iff {m n n_G l : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z : Matrix (Fin l) (Fin m) ℝ} {z : Fin l → ℝ}
    {X : Compacts (StateSpace n)} :
    X ∈ polytopicSetFamily Y G Z z ↔
      ∃ y ∈ paramPolytope G Z z, (X : Set (StateSpace n)) ⊆ polytopeSet Y y := by
  unfold polytopicSetFamily; rfl

/-- Monotonicity of `polytopicSetFamily Y G Z` in the parameter vector `z`. -/
theorem polytopicSetFamily_mono {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) {z₁ z₂ : Fin l → ℝ}
    (hz : ∀ r, z₁ r ≤ z₂ r) :
    polytopicSetFamily Y G Z z₁ ⊆ polytopicSetFamily Y G Z z₂ := by
  intro X hX; rw [mem_polytopicSetFamily_iff] at hX ⊢
  obtain ⟨y, hy, hXy⟩ := hX; exact ⟨y, paramPolytope_mono G Z hz hy, hXy⟩

/-- `⊥ ∈ polytopicSetFamily Y G Z z` if and only if `paramPolytope G Z z` is nonempty. -/
theorem bot_mem_polytopicSetFamily_iff {m n n_G l : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z : Matrix (Fin l) (Fin m) ℝ} {z : Fin l → ℝ} :
    (⊥ : Compacts (StateSpace n)) ∈ polytopicSetFamily Y G Z z ↔
      (paramPolytope G Z z).Nonempty := by
  simp [Set.Nonempty]

/-- `polytopicSetFamily Y G Z z` is empty if and only if `paramPolytope G Z z` is empty. -/
theorem polytopicSetFamily_eq_empty_iff {m n n_G l : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z : Matrix (Fin l) (Fin m) ℝ} {z : Fin l → ℝ} :
    polytopicSetFamily Y G Z z = ∅ ↔ paramPolytope G Z z = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h y hy ↦ h ⊥ (mem_polytopicSetFamily_iff.mpr ⟨y, hy, by simp⟩), fun h X hX ↦ ?_⟩
  obtain ⟨y, hy, _⟩ := mem_polytopicSetFamily_iff.mp hX; exact h y hy

/-- Whenever `paramPolytope G Z z` is nonempty, `polytopicSetFamily Y G Z z` is an information
ensemble (`⊥ ∈ 𝔓(z)` and closed under `· ⊓ K`). -/
theorem isInformationEnsemble_polytopicSetFamily {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ)
    (hne : (paramPolytope G Z z).Nonempty) :
    IsInformationEnsemble (polytopicSetFamily Y G Z z) where
  bot_mem := bot_mem_polytopicSetFamily_iff.mpr hne
  inf_mem _ hX K := by
    obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp hX
    exact mem_polytopicSetFamily_iff.mpr ⟨y, hy, fun _ hx ↦ hXy hx.1⟩

/-- Packaging a nonempty compact `polytopicSetFamily Y G Z z` as a `CompactEnsemble` (`𝕀_c^n`). -/
def polytopicEnsemble {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ)
    (hne : (paramPolytope G Z z).Nonempty)
    (hcomp : IsCompact (polytopicSetFamily Y G Z z)) : CompactEnsemble (StateSpace n) where
  carrier := ⟨polytopicSetFamily Y G Z z, hcomp⟩
  isEnsemble := isInformationEnsemble_polytopicSetFamily Y G Z z hne

/-- Unapplied unfolding of `polytopicEnsemble`. -/
theorem polytopicEnsemble_def {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ)
    (hne : (paramPolytope G Z z).Nonempty) (hcomp : IsCompact (polytopicSetFamily Y G Z z)) :
    polytopicEnsemble Y G Z z hne hcomp =
      ⟨⟨polytopicSetFamily Y G Z z, hcomp⟩,
        isInformationEnsemble_polytopicSetFamily Y G Z z hne⟩ := by
  unfold polytopicEnsemble; rfl

/-- Underlying set of `polytopicEnsemble`. -/
@[simp, grind =]
theorem coe_polytopicEnsemble {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ)
    (hne : (paramPolytope G Z z).Nonempty) (hcomp : IsCompact (polytopicSetFamily Y G Z z)) :
    (polytopicEnsemble Y G Z z hne hcomp : Set (Compacts (StateSpace n))) =
      polytopicSetFamily Y G Z z := by
  unfold polytopicEnsemble; rfl

/-- If `paramPolytope G Z z` is bounded, then `polytopicSetFamily Y G Z z` is closed in
`Compacts (StateSpace n)`. -/
theorem isClosed_polytopicSetFamily_of_isBounded {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ)
    (hbdd : Bornology.IsBounded (paramPolytope G Z z)) :
    IsClosed (polytopicSetFamily Y G Z z) := by
  have hP_comp : IsCompact (paramPolytope G Z z) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_paramPolytope G Z z, hbdd⟩
  rw [← isSeqClosed_iff_isClosed]
  intro X X₀ hX hX₀
  have hX' : ∀ k, ∃ y ∈ paramPolytope G Z z, (X k : Set (StateSpace n)) ⊆ polytopeSet Y y :=
    fun k ↦ mem_polytopicSetFamily_iff.mp (hX k)
  choose y hy_mem hXy using hX'
  obtain ⟨y₀, hy₀_mem, φ, hφ_mono, hyφ⟩ := hP_comp.tendsto_subseq hy_mem
  refine mem_polytopicSetFamily_iff.mpr ⟨y₀, hy₀_mem, fun x hx i ↦ ?_⟩
  have hedist_tendsto : Tendsto (fun k ↦ edist (X (φ k)) X₀) atTop (𝓝 0) :=
    (tendsto_iff_edist_tendsto_0.mp hX₀).comp hφ_mono.tendsto_atTop
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let L : StateSpace n →L[ℝ] ℝ := ∑ j : Fin n, Y i j • EuclideanSpace.proj j
  have hL_apply : ∀ u : StateSpace n, L u = (Y *ᵥ u.ofLp) i := fun u ↦ by
    simp [L, Matrix.mulVec, dotProduct]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp L.continuous.continuousAt (ε / 2) (half_pos hε)
  have hev_edist : ∀ᶠ k in atTop, edist (X (φ k)) X₀ < ENNReal.ofReal δ :=
    hedist_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))
  have hev_y : ∀ᶠ k in atTop, y (φ k) i < y₀ i + ε / 2 :=
    ((continuous_apply i).continuousAt.tendsto.comp hyφ).eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hk_edist, hk_y⟩ := (hev_edist.and hev_y).exists
  have hinf_lt : infEDist x (X (φ k) : Set (StateSpace n)) < ENNReal.ofReal δ := by
    have h1 : infEDist x (X (φ k) : Set (StateSpace n)) ≤ edist (X (φ k)) X₀ := by
      rw [Compacts.edist_eq, hausdorffEDist_comm]; exact infEDist_le_hausdorffEDist_of_mem hx
    exact h1.trans_lt hk_edist
  obtain ⟨w, hw_mem, hwx⟩ := (infEDist_lt_iff).mp hinf_lt
  have hdist_w : dist w x < δ := by
    rw [edist_comm, edist_dist] at hwx; exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hwx
  have hL_diff : dist (L w) (L x) < ε / 2 := hδ hdist_w
  rw [Real.dist_eq, abs_lt] at hL_diff
  have hw_le : L w ≤ y (φ k) i := by
    rw [hL_apply]; exact (mem_polytopeSet_iff.mp (hXy (φ k) hw_mem)) i
  rw [← hL_apply]; linarith [hL_diff.1, hL_diff.2, hk_y]

/-- If `paramPolytope G Z z` is bounded and `polytopeSet Y y` is bounded for all `y`, then
`polytopicSetFamily Y G Z z` is compact in `Compacts (StateSpace n)`. -/
theorem isCompact_polytopicSetFamily_of_isBounded {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (z : Fin l → ℝ)
    (hbdd_param : Bornology.IsBounded (paramPolytope G Z z))
    (hbdd_poly : ∀ y : Fin m → ℝ, Bornology.IsBounded (polytopeSet Y y)) :
    IsCompact (polytopicSetFamily Y G Z z) := by
  obtain ⟨R, hR⟩ := hbdd_param.subset_closedBall (0 : Fin m → ℝ)
  let M : Fin m → ℝ := fun _ ↦ max R 0
  have hsub_upper : polytopicSetFamily Y G Z z ⊆ Compacts.vietorisUpper (polytopeSet Y M) := by
    intro X hX; obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp hX
    rw [Compacts.mem_vietorisUpper_iff]
    refine hXy.trans (polytopeSet_mono Y fun i ↦ ?_)
    have hdist : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hy)
    have hle : |y i| ≤ dist y 0 := by simpa [Real.dist_eq] using norm_le_pi_norm y i
    exact (le_abs_self (y i)).trans ((hle.trans hdist).trans (le_max_left R 0))
  have hPM_comp : IsCompact (polytopeSet Y M) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polytopeSet Y M, hbdd_poly M⟩
  exact (Compacts.isCompact_vietorisUpper hPM_comp).of_isClosed_subset
    (isClosed_polytopicSetFamily_of_isBounded Y G Z z hbdd_param) hsub_upper

end PolytopicEnsembles

/-! ### Section 6.4: Extreme Vertex Polytopes -/

section ExtremeVertices

/-- The meta configuration cone `ℋ = {ζ ∈ ℝ^l | H ζ ≤ 0}` (Section 6.4, line 1129). -/
def metaCone {n_H l : ℕ} (H : Matrix (Fin n_H) (Fin l) ℝ) : Set (Fin l → ℝ) :=
  {ζ | ∀ r, (H *ᵥ ζ) r ≤ 0}

/-- Unapplied unfolding of `metaCone`. -/
theorem metaCone_def {n_H l : ℕ} (H : Matrix (Fin n_H) (Fin l) ℝ) :
    metaCone H = {ζ : Fin l → ℝ | ∀ r, (H *ᵥ ζ) r ≤ 0} := by
  unfold metaCone; rfl

/-- Membership characterization for `metaCone H`. -/
@[simp, grind =]
theorem mem_metaCone_iff {n_H l : ℕ} {H : Matrix (Fin n_H) (Fin l) ℝ} {ζ : Fin l → ℝ} :
    ζ ∈ metaCone H ↔ ∀ r, (H *ᵥ ζ) r ≤ 0 := by
  unfold metaCone; rfl

/-- `metaCone H` coincides with `configCone H`. -/
theorem metaCone_eq_configCone {n_H l : ℕ} (H : Matrix (Fin n_H) (Fin l) ℝ) :
    metaCone H = configCone H := by
  ext ζ; simp

/-- The origin `0` belongs to `metaCone H`. -/
theorem zero_mem_metaCone {n_H l : ℕ} (H : Matrix (Fin n_H) (Fin l) ℝ) :
    (0 : Fin l → ℝ) ∈ metaCone H := by
  rw [metaCone_eq_configCone]; exact zero_mem_configCone H

/-- `metaCone H` is convex. -/
theorem convex_metaCone {n_H l : ℕ} (H : Matrix (Fin n_H) (Fin l) ℝ) :
    Convex ℝ (metaCone H) := by
  rw [metaCone_eq_configCone]; exact convex_configCone H

/-- `metaCone H` is closed in `Fin l → ℝ`. -/
theorem isClosed_metaCone {n_H l : ℕ} (H : Matrix (Fin n_H) (Fin l) ℝ) :
    IsClosed (metaCone H) := by
  rw [metaCone_eq_configCone]; exact isClosed_configCone H

/-- Joint halfspace/vertex representation of the meta parameter polytope `ℙ(ζ)` on `metaCone H`
(Section 6.4, line 1133): `ℙ(ζ) = conv(Ω₁ ζ, ..., Ω_{ν̄} ζ) ↔ ζ ∈ ℋ`. -/
def IsMetaVertexRepresentation {n_G l m n_H νbar : ℕ} (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (H : Matrix (Fin n_H) (Fin l) ℝ)
    (Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ) : Prop :=
  ∀ ζ : Fin l → ℝ,
    paramPolytope G Z ζ = convexHull ℝ (Set.range fun j ↦ Ω j *ᵥ ζ) ↔ ζ ∈ metaCone H

/-- Unfolding characterization of `IsMetaVertexRepresentation`. -/
theorem isMetaVertexRepresentation_iff {n_G l m n_H νbar : ℕ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Z : Matrix (Fin l) (Fin m) ℝ} {H : Matrix (Fin n_H) (Fin l) ℝ}
    {Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ} :
    IsMetaVertexRepresentation G Z H Ω ↔
      ∀ ζ : Fin l → ℝ,
        paramPolytope G Z ζ = convexHull ℝ (Set.range fun j ↦ Ω j *ᵥ ζ) ↔ ζ ∈ metaCone H := by
  unfold IsMetaVertexRepresentation; rfl

/-- Under `IsMetaVertexRepresentation G Z H Ω`, every `ζ ∈ metaCone H` has vertex hull `ℙ(ζ)`. -/
theorem paramPolytope_eq_convexHull_of_isMetaVertexRepresentation {n_G l m n_H νbar : ℕ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z : Matrix (Fin l) (Fin m) ℝ}
    {H : Matrix (Fin n_H) (Fin l) ℝ} {Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ}
    (hΩ : IsMetaVertexRepresentation G Z H Ω) {ζ : Fin l → ℝ} (hζ : ζ ∈ metaCone H) :
    paramPolytope G Z ζ = convexHull ℝ (Set.range fun j ↦ Ω j *ᵥ ζ) :=
  (isMetaVertexRepresentation_iff.mp hΩ ζ).mpr hζ

/-- Extreme vertex indices `𝕁 = {j | P(Ω_j ζ) ∈ ∂[𝔓(ζ)]}` (Section 6.4, line 1137), requiring
existence of a boundedness witness so unbounded polytopes are not vacuously included. -/
def extremeVertexIndices {m n n_G l νbar : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ)
    (Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ) (ζ : Fin l → ℝ) : Set (Fin νbar) :=
  {j : Fin νbar | ∃ h : Bornology.IsBounded (polytopeSet Y (Ω j *ᵥ ζ)),
    polytopeCompact Y (Ω j *ᵥ ζ) h ∈ extremeSets (polytopicSetFamily Y G Z ζ)}

/-- Unapplied unfolding of `extremeVertexIndices`. -/
theorem extremeVertexIndices_def {m n n_G l νbar : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ)
    (Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ) (ζ : Fin l → ℝ) :
    extremeVertexIndices Y G Z Ω ζ =
      {j : Fin νbar | ∃ h : Bornology.IsBounded (polytopeSet Y (Ω j *ᵥ ζ)),
        polytopeCompact Y (Ω j *ᵥ ζ) h ∈ extremeSets (polytopicSetFamily Y G Z ζ)} := by
  unfold extremeVertexIndices; rfl

/-- Membership characterization for `extremeVertexIndices`. -/
theorem mem_extremeVertexIndices_iff {m n n_G l νbar : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z : Matrix (Fin l) (Fin m) ℝ}
    {Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ} {ζ : Fin l → ℝ} {j : Fin νbar} :
    j ∈ extremeVertexIndices Y G Z Ω ζ ↔
      ∃ h : Bornology.IsBounded (polytopeSet Y (Ω j *ᵥ ζ)),
        polytopeCompact Y (Ω j *ᵥ ζ) h ∈ extremeSets (polytopicSetFamily Y G Z ζ) := by
  unfold extremeVertexIndices; rfl

/-- Given a boundedness proof `hbdd`, membership in `extremeVertexIndices` reduces to
`polytopeCompact Y (Ω j *ᵥ ζ) hbdd ∈ extremeSets (polytopicSetFamily Y G Z ζ)`. -/
theorem mem_extremeVertexIndices_iff_of_isBounded {m n n_G l νbar : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Z : Matrix (Fin l) (Fin m) ℝ} {Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ} {ζ : Fin l → ℝ}
    {j : Fin νbar} (hbdd : Bornology.IsBounded (polytopeSet Y (Ω j *ᵥ ζ))) :
    j ∈ extremeVertexIndices Y G Z Ω ζ ↔
      polytopeCompact Y (Ω j *ᵥ ζ) hbdd ∈ extremeSets (polytopicSetFamily Y G Z ζ) := by
  rw [mem_extremeVertexIndices_iff]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hbdd, h⟩⟩

/-- The union of all compact sets in `polytopicSetFamily Y G Z ζ` equals the union of
`polytopeSet Y y` over `y ∈ paramPolytope G Z ζ`. -/
theorem biUnion_polytopicSetFamily_eq_biUnion_polytopeSet {m n n_G l : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z : Matrix (Fin l) (Fin m) ℝ) (ζ : Fin l → ℝ) :
    (⋃ X ∈ polytopicSetFamily Y G Z ζ, (X : Set (StateSpace n))) =
      ⋃ y ∈ paramPolytope G Z ζ, polytopeSet Y y := by
  ext x
  simp only [mem_iUnion, SetLike.mem_coe, mem_polytopicSetFamily_iff]
  exact ⟨fun ⟨_, ⟨y, hy, hXy⟩, hxX⟩ ↦ ⟨y, hy, hXy hxX⟩,
    fun ⟨y, hy, hxy⟩ ↦ ⟨{x}, ⟨y, hy, by simpa using hxy⟩, mem_singleton x⟩⟩

/-- The union `⋃ X ∈ 𝔓(ζ), X` of all sets in a polytopic family is convex. -/
theorem convex_biUnion_polytopicSetFamily {m n n_G l : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n_G) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin m) ℝ) (ζ : Fin l → ℝ) :
    Convex ℝ (⋃ X ∈ polytopicSetFamily Y G Z ζ, (X : Set (StateSpace n))) := by
  rw [biUnion_polytopicSetFamily_eq_biUnion_polytopeSet]
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  simp only [mem_iUnion] at hx₁ hx₂ ⊢
  obtain ⟨y₁, hy₁, hx₁_mem⟩ := hx₁
  obtain ⟨y₂, hy₂, hx₂_mem⟩ := hx₂
  refine ⟨a • y₁ + b • y₂, convex_paramPolytope G Z ζ hy₁ hy₂ ha hb hab, fun i ↦ ?_⟩
  have h1 : (Y *ᵥ x₁.ofLp) i ≤ y₁ i := (mem_polytopeSet_iff.mp hx₁_mem) i
  have h2 : (Y *ᵥ x₂.ofLp) i ≤ y₂ i := (mem_polytopeSet_iff.mp hx₂_mem) i
  have hlin : (Y *ᵥ (a • x₁ + b • x₂).ofLp) i =
      a * (Y *ᵥ x₁.ofLp) i + b * (Y *ᵥ x₂.ofLp) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hlin, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **Equation** (Section 6.4, line 1152):
`conv({P(Ω_j ζ) | j ∈ J}) = ⋃ X ∈ 𝔓(ζ), X`. -/
theorem convexHull_extremeVertexPolytopes_eq_iUnion {m n n_G l ν νbar : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Z : Matrix (Fin l) (Fin m) ℝ} {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Fin νbar → Matrix (Fin m) (Fin l) ℝ} {ζ : Fin l → ℝ} {J : Set (Fin νbar)}
    (hΛ : IsVertexRepresentation Y G Λ)
    (hJ_sub : ∀ j ∈ J, Ω j *ᵥ ζ ∈ paramPolytope G Z ζ)
    (hdom : ∀ y ∈ paramPolytope G Z ζ,
      ∃ y' ∈ convexHull ℝ ((fun j ↦ Ω j *ᵥ ζ) '' J), polytopeSet Y y ⊆ polytopeSet Y y') :
    convexHull ℝ (⋃ j ∈ J, polytopeSet Y (Ω j *ᵥ ζ)) =
      ⋃ X ∈ polytopicSetFamily Y G Z ζ, (X : Set (StateSpace n)) := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_biUnion_polytopicSetFamily Y G Z ζ)
    rw [biUnion_polytopicSetFamily_eq_biUnion_polytopeSet]
    exact iUnion₂_subset fun j hj ↦ subset_biUnion_of_mem (hJ_sub j hj)
  · rw [biUnion_polytopicSetFamily_eq_biUnion_polytopeSet]
    refine iUnion₂_subset fun y hy ↦ ?_
    obtain ⟨y', hy'_hull, hyy'⟩ := hdom y hy
    have hs_cone : (fun j ↦ Ω j *ᵥ ζ) '' J ⊆ configCone G := by
      rintro _ ⟨j, hj, rfl⟩; exact paramPolytope_subset_configCone G Z ζ (hJ_sub j hj)
    have hsub := polytopeSet_subset_convexHull_biUnion hΛ hs_cone hy'_hull
    have hUnion : (⋃ y'' ∈ (fun j ↦ Ω j *ᵥ ζ) '' J, polytopeSet Y y'') =
        ⋃ j ∈ J, polytopeSet Y (Ω j *ᵥ ζ) := by ext x; simp
    rw [hUnion] at hsub
    exact hyy'.trans hsub

end ExtremeVertices

/-! ### Section 6.8: Numerical Illustration Matrices and Consistency Checks -/

section NumericalExample68

/-- State transition matrix `A` of the Section 6.8 illustration (line 1376). -/
noncomputable def ex68A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0 => ![3 / 2, 1] | 1 => ![1 / 4, 3 / 4]

/-- Unapplied unfolding of `ex68A`. -/
theorem ex68A_def :
    ex68A = Matrix.of (fun | 0 => ![3 / 2, 1] | 1 => ![1 / 4, 3 / 4]) := by
  unfold ex68A; rfl

/-- Control input matrix `B` of the Section 6.8 illustration (line 1381). -/
def ex68B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0 => ![0] | 1 => ![1]

/-- Unapplied unfolding of `ex68B`. -/
theorem ex68B_def : ex68B = Matrix.of (fun | 0 => ![0] | 1 => ![1]) := by
  unfold ex68B; rfl

/-- Output measurement matrix `C` of the Section 6.8 illustration (line 1386). -/
def ex68C : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ ↦ ![1, 0]

/-- Unapplied unfolding of `ex68C`. -/
theorem ex68C_def : ex68C = Matrix.of fun _ ↦ ![1, 0] := by
  unfold ex68C; rfl

/-- Facet template matrix `Y ∈ ℝ^{6×2}` of the Section 6.8 illustration (line 1394). -/
def ex68Y : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun
    | 0 => ![1, 0] | 1 => ![1, 1] | 2 => ![0, 1]
    | 3 => ![-1, 0] | 4 => ![-1, -1] | 5 => ![0, -1]

/-- Unapplied unfolding of `ex68Y`. -/
theorem ex68Y_def :
    ex68Y = Matrix.of (fun
      | 0 => ![1, 0] | 1 => ![1, 1] | 2 => ![0, 1]
      | 3 => ![-1, 0] | 4 => ![-1, -1] | 5 => ![0, -1]) := by
  unfold ex68Y; rfl

/-- Configuration constraint matrix `G ∈ ℝ^{6×6}` of the Section 6.8 illustration (line 1403). -/
def ex68G : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun
    | 0 => ![-1, 1, -1, 0, 0, 0] | 1 => ![0, -1, 1, -1, 0, 0]
    | 2 => ![0, 0, -1, 1, -1, 0] | 3 => ![0, 0, 0, -1, 1, -1]
    | 4 => ![-1, 0, 0, 0, -1, 1] | 5 => ![1, -1, 0, 0, 0, -1]

/-- Unapplied unfolding of `ex68G`. -/
theorem ex68G_def :
    ex68G = Matrix.of (fun
      | 0 => ![-1, 1, -1, 0, 0, 0] | 1 => ![0, -1, 1, -1, 0, 0]
      | 2 => ![0, 0, -1, 1, -1, 0] | 3 => ![0, 0, 0, -1, 1, -1]
      | 4 => ![-1, 0, 0, 0, -1, 1] | 5 => ![1, -1, 0, 0, 0, -1]) := by
  unfold ex68G; rfl

/-- Ensemble parameter matrix `Z ∈ ℝ^{8×6}` of the Section 6.8 illustration (line 1416). -/
def ex68Z : Matrix (Fin 8) (Fin 6) ℝ :=
  Matrix.of fun
    | 0 => ![1, 0, 0, 1, 0, 0] | 1 => ![0, 0, 1, 0, 0, 1]
    | 2 => ![1, 0, 0, 0, 0, 0] | 3 => ![0, 1, 0, 0, 0, 0]
    | 4 => ![0, 0, 1, 0, 0, 0] | 5 => ![0, 0, 0, 1, 0, 0]
    | 6 => ![0, 0, 0, 0, 1, 0] | 7 => ![0, 0, 0, 0, 0, 1]

/-- Unapplied unfolding of `ex68Z`. -/
theorem ex68Z_def :
    ex68Z = Matrix.of (fun
      | 0 => ![1, 0, 0, 1, 0, 0] | 1 => ![0, 0, 1, 0, 0, 1]
      | 2 => ![1, 0, 0, 0, 0, 0] | 3 => ![0, 1, 0, 0, 0, 0]
      | 4 => ![0, 0, 1, 0, 0, 0] | 5 => ![0, 0, 0, 1, 0, 0]
      | 6 => ![0, 0, 0, 0, 1, 0] | 7 => ![0, 0, 0, 0, 0, 1]) := by
  unfold ex68Z; rfl

/-- Sensor block row `Z₁ ∈ ℝ^{1×6}` (row 0 of `ex68Z`, line 1439). -/
def ex68Z₁ : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of fun _ j ↦ ex68Z 0 j

/-- Unapplied unfolding of `ex68Z₁`. -/
theorem ex68Z₁_def : ex68Z₁ = Matrix.of fun _ j ↦ ex68Z 0 j := by
  unfold ex68Z₁; rfl

/-- Meta configuration matrix `H ∈ ℝ^{9×8}` of the Section 6.8 illustration (line 1427). -/
def ex68H : Matrix (Fin 9) (Fin 8) ℝ :=
  Matrix.of fun
    | 0 => ![0, -1, -1, 1, 0, 0, 0, 1]
    | 1 => ![-1, 1, 1, -1, 0, 0, 0, -1]
    | 2 => ![1, 0, -1, 1, -1, 0, 0, 0]
    | 3 => ![1, 0, 1, -1, 0, 0, 0, -1]
    | 4 => ![1, 1, 0, -1, 0, 0, -1, 0]
    | 5 => ![0, -1, 0, 0, 1, -1, 1, 0]
    | 6 => ![-1, 1, 0, 0, -1, 1, -1, 0]
    | 7 => ![1, 0, 0, 0, -1, 1, -1, 0]
    | 8 => ![1, 0, 0, 0, 0, -1, 1, -1]

/-- Unapplied unfolding of `ex68H`. -/
theorem ex68H_def :
    ex68H = Matrix.of (fun
      | 0 => ![0, -1, -1, 1, 0, 0, 0, 1] | 1 => ![-1, 1, 1, -1, 0, 0, 0, -1]
      | 2 => ![1, 0, -1, 1, -1, 0, 0, 0] | 3 => ![1, 0, 1, -1, 0, 0, 0, -1]
      | 4 => ![1, 1, 0, -1, 0, 0, -1, 0] | 5 => ![0, -1, 0, 0, 1, -1, 1, 0]
      | 6 => ![-1, 1, 0, 0, -1, 1, -1, 0] | 7 => ![1, 0, 0, 0, -1, 1, -1, 0]
      | 8 => ![1, 0, 0, 0, 0, -1, 1, -1]) := by
  unfold ex68H; rfl

/-- Disturbance box parameter `w̄ = [1/2, 1, 1/2, 1/2, 1, 1/2]ᵀ` (line 1441). -/
noncomputable def ex68WBar : Fin 6 → ℝ :=
  ![1 / 2, 1, 1 / 2, 1 / 2, 1, 1 / 2]

/-- Unapplied unfolding of `ex68WBar`. -/
theorem ex68WBar_def : ex68WBar = ![1 / 2, 1, 1 / 2, 1 / 2, 1, 1 / 2] := by
  unfold ex68WBar; rfl

/-- Sensor ensemble parameter `v̄ = [2]` representing `[-1, 1]` (line 1439). -/
def ex68VBar : Fin 1 → ℝ :=
  fun _ ↦ 2

/-- Unapplied unfolding of `ex68VBar`. -/
theorem ex68VBar_def : ex68VBar = fun _ ↦ 2 := by
  unfold ex68VBar; rfl

/-- Entry characterization of `ex68VBar`. -/
@[simp, grind =]
theorem ex68VBar_apply (i : Fin 1) : ex68VBar i = 2 := by
  unfold ex68VBar; rfl

/-- Algebraic-geometric identity `G * Y = 0` (`\label{eq::agrelation}`, line 1326). -/
theorem ex68G_mul_ex68Y : ex68G * ex68Y = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex68G_def, ex68Y_def, Matrix.mul_apply, Fin.sum_univ_six]

/-- Algebraic-geometric identity `Z₁ * Y = 0` (`\label{eq::agrelation}`, line 1327). -/
theorem ex68Z₁_mul_ex68Y : ex68Z₁ * ex68Y = 0 := by
  ext i j
  fin_cases i; fin_cases j <;>
    simp [ex68Z₁_def, ex68Z_def, ex68Y_def, Matrix.mul_apply, Fin.sum_univ_six]

private lemma ex68Z_mul_ex68Y_eq :
    ex68Z * ex68Y = Matrix.of (fun
      | 0 => ![0, 0] | 1 => ![0, 0] | 2 => ![1, 0] | 3 => ![1, 1]
      | 4 => ![0, 1] | 5 => ![-1, 0] | 6 => ![-1, -1] | 7 => ![0, -1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex68Z_def, ex68Y_def, Matrix.mul_apply, Fin.sum_univ_six]

/-- Center-shift invariance identity `H * Z * Y = 0` for Rigid Dual MPC (line 1342). -/
theorem ex68H_mul_ex68Z_mul_ex68Y : ex68H * ex68Z * ex68Y = 0 := by
  rw [Matrix.mul_assoc, ex68Z_mul_ex68Y_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex68H_def, Matrix.mul_apply, Fin.sum_univ_eight]

/-- Counterexample to `H * Z = 0` in `\label{eq::agrelation}` (line 1327): in Section 6.8,
`(ex68H * ex68Z) 0 0 = -1 ≠ 0`. -/
theorem ex68H_mul_ex68Z_ne_zero : ex68H * ex68Z ≠ 0 := by
  intro h
  have h00 : (ex68H * ex68Z) 0 0 = 0 := by simp [h]
  have hval : (ex68H * ex68Z) 0 0 = -1 := by
    simp [ex68H_def, ex68Z_def, Matrix.mul_apply, Fin.sum_univ_eight]
  linarith

/-- Non-vacuity check (line 1441): `w̄ ∈ configCone G` in Section 6.8. -/
theorem ex68G_mul_ex68WBar_le_zero : ex68WBar ∈ configCone ex68G := by
  rw [mem_configCone_iff]; intro r
  fin_cases r <;>
    simp [ex68G_def, ex68WBar_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num

/-- Joint non-vacuity check: `w̄ ∈ paramPolytope ex68G ex68Z (ex68Z *ᵥ ex68WBar)`. -/
theorem ex68WBar_mem_paramPolytope :
    ex68WBar ∈ paramPolytope ex68G ex68Z (ex68Z *ᵥ ex68WBar) :=
  mem_paramPolytope_iff.mpr ⟨ex68G_mul_ex68WBar_le_zero, fun _ ↦ le_rfl⟩

/-- The polytope `P(w̄)` equals the uncertainty box `[-1/2, 1/2]^2` (line 1390 & line 1441). -/
theorem polytopeSet_ex68Y_ex68WBar :
    polytopeSet ex68Y ex68WBar =
      {x : StateSpace 2 | ∀ i : Fin 2, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
  ext x
  simp only [mem_polytopeSet_iff, mem_ofPred_eq, mem_Icc, Fin.forall_fin_two]
  constructor
  · intro h
    have h0 := h 0; have h2 := h 2; have h3 := h 3; have h5 := h 5
    simp [ex68Y_def, ex68WBar_def, Matrix.mulVec, dotProduct] at h0 h2 h3 h5
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ i
    fin_cases i <;>
      simp [ex68Y_def, ex68WBar_def, Matrix.mulVec, dotProduct] <;> linarith

/-- Boundedness of `polytopeSet ex68Y y` for every facet offset `y : Fin 6 → ℝ`. -/
theorem isBounded_polytopeSet_ex68Y (y : Fin 6 → ℝ) :
    Bornology.IsBounded (polytopeSet ex68Y y) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : StateSpace 2)]
  refine ⟨|y 0| + |y 3| + |y 2| + |y 5|, fun x hx ↦ ?_⟩
  rw [mem_polytopeSet_iff] at hx
  have h0 := hx 0; have h2 := hx 2; have h3 := hx 3; have h5 := hx 5
  simp [ex68Y_def, Matrix.mulVec, dotProduct] at h0 h2 h3 h5
  have hx0_abs : |x 0| ≤ |y 0| + |y 3| := abs_le.mpr
    ⟨by linarith [le_abs_self (y 3), abs_nonneg (y 0)],
      by linarith [le_abs_self (y 0), abs_nonneg (y 3)]⟩
  have hx1_abs : |x 1| ≤ |y 2| + |y 5| := abs_le.mpr
    ⟨by linarith [le_abs_self (y 5), abs_nonneg (y 2)],
      by linarith [le_abs_self (y 2), abs_nonneg (y 5)]⟩
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hR_nonneg : 0 ≤ |y 0| + |y 3| + |y 2| + |y 5| := by positivity
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq_le : ‖x‖ ^ 2 ≤ (|y 0| + |y 3| + |y 2| + |y 5|) ^ 2 := by
    have h0_sq : x 0 ^ 2 ≤ (|y 0| + |y 3|) ^ 2 := by
      rw [← sq_abs (x 0)]; nlinarith [abs_nonneg (x 0), abs_nonneg (y 0), abs_nonneg (y 3)]
    have h1_sq : x 1 ^ 2 ≤ (|y 2| + |y 5|) ^ 2 := by
      rw [← sq_abs (x 1)]; nlinarith [abs_nonneg (x 1), abs_nonneg (y 2), abs_nonneg (y 5)]
    have ha : 0 ≤ |y 0| + |y 3| := by positivity
    have hb : 0 ≤ |y 2| + |y 5| := by positivity
    nlinarith
  nlinarith [norm_nonneg x]

/-- Boundedness of `paramPolytope ex68G ex68Z z` for every parameter `z : Fin 8 → ℝ`. -/
theorem isBounded_paramPolytope_ex68 (z : Fin 8 → ℝ) :
    Bornology.IsBounded (paramPolytope ex68G ex68Z z) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 6 → ℝ)]
  refine ⟨∑ r : Fin 8, |z r|, fun y hy ↦ ?_⟩
  obtain ⟨hG, hZ⟩ := mem_paramPolytope_iff.mp hy
  rw [mem_configCone_iff] at hG
  have hg0 := hG 0; have hg1 := hG 1; have hg2 := hG 2
  have hg3 := hG 3; have hg4 := hG 4; have hg5 := hG 5
  have hz2 := hZ 2; have hz3 := hZ 3; have hz4 := hZ 4
  have hz5 := hZ 5; have hz6 := hZ 6; have hz7 := hZ 7
  simp [ex68G_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hg0 hg1 hg2 hg3 hg4 hg5
  simp [ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hz2 hz3 hz4 hz5 hz6 hz7
  have hsum_le : ∑ r : Fin 8, |z r| = |z 0| + |z 1| + |z 2| + |z 3| +
      |z 4| + |z 5| + |z 6| + |z 7| := by simp [Fin.sum_univ_eight]
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  intro i; rw [hsum_le, Real.norm_eq_abs, abs_le]
  fin_cases i <;> dsimp <;> constructor <;>
    linarith [le_abs_self (z 2), le_abs_self (z 3), le_abs_self (z 4), le_abs_self (z 5),
      le_abs_self (z 6), le_abs_self (z 7), neg_le_abs (z 2), neg_le_abs (z 3),
      neg_le_abs (z 4), neg_le_abs (z 5), neg_le_abs (z 6), neg_le_abs (z 7),
      abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3),
      abs_nonneg (z 4), abs_nonneg (z 5), abs_nonneg (z 6), abs_nonneg (z 7)]

/-- Compactness of `polytopicSetFamily ex68Y ex68G ex68Z z` for every `z : Fin 8 → ℝ`. -/
theorem isCompact_polytopicSetFamily_ex68 (z : Fin 8 → ℝ) :
    IsCompact (polytopicSetFamily ex68Y ex68G ex68Z z) :=
  isCompact_polytopicSetFamily_of_isBounded ex68Y ex68G ex68Z z
    (isBounded_paramPolytope_ex68 z) isBounded_polytopeSet_ex68Y

end NumericalExample68

/-! ### Joint non-vacuity witness for Sections 6.1, 6.4, and 6.7 -/

section PolytopicWitness1D

/-- Template matrix `Y = [1; -1]` for the 1D interval polytope `P(y) = [-y₁, y₀]`. -/
def ex1DY : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]

/-- Configuration cone matrix `G = [-1, -1]` enforcing `-y₁ ≤ y₀`. -/
def ex1DG : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, -1]]

/-- Vertex maps `Λ₀ = [1, 0]` (`y₀`) and `Λ₁ = [0, -1]` (`-y₁`) for `ex1DY`. -/
def ex1DΛ : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 0]], Matrix.of ![![0, -1]]]

/-- Discretization matrix `Z = [[1, 1]; [1, 0]; [0, 1]]` (`y₀ + y₁ ≤ z₀, y₀ ≤ z₁, y₁ ≤ z₂`). -/
def ex1DZ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0], ![0, 1]]

/-- Meta configuration matrix `H = [[-1, 0, 0]; [1, -1, -1]]` (`0 ≤ ζ₀ ≤ ζ₁ + ζ₂`). -/
def ex1DH : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![-1, 0, 0], ![1, -1, -1]]

/-- Four meta vertex maps `Ω₀, Ω₁, Ω₂, Ω₃` for `paramPolytope ex1DG ex1DZ`. -/
def ex1DΩ : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ :=
  ![Matrix.of ![![0, 1, 0], ![1, -1, 0]],
    Matrix.of ![![1, 0, -1], ![0, 0, 1]],
    Matrix.of ![![0, 1, 0], ![0, -1, 0]],
    Matrix.of ![![0, 0, -1], ![0, 0, 1]]]

lemma ex1DY_def : ex1DY = Matrix.of ![![1], ![-1]] := by unfold ex1DY; rfl
lemma ex1DG_def : ex1DG = Matrix.of ![![-1, -1]] := by unfold ex1DG; rfl
lemma ex1DΛ_def : ex1DΛ = ![Matrix.of ![![1, 0]], Matrix.of ![![0, -1]]] := by unfold ex1DΛ; rfl
lemma ex1DZ_def : ex1DZ = Matrix.of ![![1, 1], ![1, 0], ![0, 1]] := by unfold ex1DZ; rfl
lemma ex1DH_def : ex1DH = Matrix.of ![![-1, 0, 0], ![1, -1, -1]] := by unfold ex1DH; rfl
lemma ex1DΩ_def : ex1DΩ =
    ![Matrix.of ![![0, 1, 0], ![1, -1, 0]],
      Matrix.of ![![1, 0, -1], ![0, 0, 1]],
      Matrix.of ![![0, 1, 0], ![0, -1, 0]],
      Matrix.of ![![0, 0, -1], ![0, 0, 1]]] := by unfold ex1DΩ; rfl

/-- Membership characterization for `polytopeSet ex1DY y`. -/
theorem mem_polytopeSet_ex1DY_iff {y : Fin 2 → ℝ} {x : StateSpace 1} :
    x ∈ polytopeSet ex1DY y ↔ -y 1 ≤ x 0 ∧ x 0 ≤ y 0 := by
  rw [mem_polytopeSet_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [ex1DY_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩ i
    fin_cases i <;> dsimp <;>
      simp only [ex1DY_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_one] <;>
      linarith

/-- Boundedness of `polytopeSet ex1DY y` for every `y : Fin 2 → ℝ`. -/
theorem isBounded_polytopeSet_ex1DY (y : Fin 2 → ℝ) :
    Bornology.IsBounded (polytopeSet ex1DY y) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : StateSpace 1)]
  refine ⟨|y 0| + |y 1|, fun x hx ↦ ?_⟩
  obtain ⟨hl, hu⟩ := mem_polytopeSet_ex1DY_iff.mp hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (y 0), le_abs_self (y 1), neg_le_abs (y 0), neg_le_abs (y 1)]

/-- Membership characterization for `configCone ex1DG`. -/
theorem mem_configCone_ex1DG_iff {y : Fin 2 → ℝ} :
    y ∈ configCone ex1DG ↔ -y 1 ≤ y 0 := by
  rw [mem_configCone_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [ex1DG_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two] at h0
    linarith
  · intro hy r
    fin_cases r
    simp only [ex1DG_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two]
    linarith

/-- Membership characterization for `metaCone ex1DH`. -/
theorem mem_metaCone_ex1DH_iff {ζ : Fin 3 → ℝ} :
    ζ ∈ metaCone ex1DH ↔ 0 ≤ ζ 0 ∧ ζ 0 ≤ ζ 1 + ζ 2 := by
  rw [mem_metaCone_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [ex1DH_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩ r
    fin_cases r <;> dsimp <;>
      simp only [ex1DH_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three] <;>
      linarith

/-- Algebraic-geometric identity `ex1DG * ex1DY = 0`. -/
theorem ex1DG_mul_ex1DY : ex1DG * ex1DY = 0 := by
  ext i j; fin_cases i; fin_cases j
  change (ex1DG * ex1DY) 0 0 = 0
  simp [ex1DG_def, ex1DY_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Algebraic-geometric identity `ex1DΛ i * ex1DY = 1`. -/
theorem ex1DΛ_mul_ex1DY (i : Fin 2) : ex1DΛ i * ex1DY = 1 := by
  ext a b; fin_cases a; fin_cases b; fin_cases i <;>
    simp [ex1DΛ_def, ex1DY_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Algebraic-geometric identity `ex1DH * (ex1DZ * ex1DY) = 0`. -/
theorem ex1DH_mul_ex1DZ_mul_ex1DY : ex1DH * (ex1DZ * ex1DY) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex1DH_def, ex1DZ_def, ex1DY_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Algebraic-geometric identity `ex1DΩ j * (ex1DZ * ex1DY) = ex1DY` for all `j : Fin 4`. -/
theorem ex1DΩ_mul_ex1DZ_mul_ex1DY (j : Fin 4) : ex1DΩ j * (ex1DZ * ex1DY) = ex1DY := by
  ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [ex1DΩ_def, ex1DZ_def, ex1DY_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Counterexample note: `ex1DH * ex1DZ ≠ 0` while `ex1DH * (ex1DZ * ex1DY) = 0`. -/
theorem ex1DH_mul_ex1DZ_ne_zero : ex1DH * ex1DZ ≠ 0 := by
  intro h
  have h00 : (ex1DH * ex1DZ) 0 0 = 0 := by simp [h]
  have hval : (ex1DH * ex1DZ) 0 0 = -1 := by
    simp [ex1DH_def, ex1DZ_def, Matrix.mul_apply, Fin.sum_univ_three]
  linarith

/-- Joint halfspace/vertex representation `IsVertexRepresentation` for the 1D polytope system. -/
theorem ex1D_isVertexRepresentation : IsVertexRepresentation ex1DY ex1DG ex1DΛ := by
  intro y
  let v0 : StateSpace 1 := WithLp.toLp 2 (ex1DΛ 0 *ᵥ y)
  let v1 : StateSpace 1 := WithLp.toLp 2 (ex1DΛ 1 *ᵥ y)
  have hv0_coord : v0 0 = y 0 := by
    simp only [v0, ex1DΛ_def, Matrix.mulVec, dotProduct, Matrix.cons_val_zero,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two]
    ring
  have hv1_coord : v1 0 = -y 1 := by
    simp only [v1, ex1DΛ_def, Matrix.mulVec, dotProduct, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.sum_univ_two]
    ring
  have hrange : (Set.range fun i : Fin 2 ↦ (WithLp.toLp 2 (ex1DΛ i *ᵥ y) : StateSpace 1)) =
      {v0, v1} := by
    ext x
    simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]
    · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
  rw [hrange]
  constructor
  · intro heq
    have hv1_hull : v1 ∈ convexHull ℝ ({v0, v1} : Set (StateSpace 1)) :=
      subset_convexHull ℝ _ (by simp)
    rw [← heq, mem_polytopeSet_ex1DY_iff, hv1_coord] at hv1_hull
    exact mem_configCone_ex1DG_iff.mpr hv1_hull.2
  · intro hy
    have hle := mem_configCone_ex1DG_iff.mp hy
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx_lo, hx_hi⟩ := mem_polytopeSet_ex1DY_iff.mp hx
      rcases hle.eq_or_lt with h_eq | h_lt
      · have hx_eq : x = v0 := by
          ext i; fin_cases i; dsimp; linarith
        rw [hx_eq]
        exact subset_convexHull ℝ _ (by simp)
      · let t : ℝ := (x 0 - (-y 1)) / (y 0 - (-y 1))
        have hden : 0 < y 0 - (-y 1) := sub_pos.mpr h_lt
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_lo) hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hx_hi _)
        have hseg : (1 - t) • v1 + t • v0 ∈ convexHull ℝ ({v0, v1} : Set (StateSpace 1)) :=
          segment_subset_convexHull (by simp) (by simp) ⟨1 - t, t, sub_nonneg.mpr ht1, ht0,
            sub_add_cancel 1 t, rfl⟩
        have hx_eq : (1 - t) • v1 + t • v0 = x := by
          ext i; fin_cases i
          dsimp
          rw [hv0_coord, hv1_coord]
          dsimp only [t]
          rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
            div_eq_iff hden.ne']
          ring
        rwa [hx_eq] at hseg
    · refine convexHull_min ?_ (convex_polytopeSet ex1DY y)
      rintro z (rfl | rfl)
      · rw [mem_polytopeSet_ex1DY_iff, hv0_coord]; exact ⟨hle, le_rfl⟩
      · rw [mem_polytopeSet_ex1DY_iff, hv1_coord]; exact ⟨le_rfl, hle⟩

/-- Joint meta halfspace/vertex representation `IsMetaVertexRepresentation` for `ex1D`. -/
theorem ex1D_isMetaVertexRepresentation :
    IsMetaVertexRepresentation ex1DG ex1DZ ex1DH ex1DΩ := by
  intro ζ
  have hmem_param : ∀ y : Fin 2 → ℝ, y ∈ paramPolytope ex1DG ex1DZ ζ ↔
      -y 1 ≤ y 0 ∧ y 0 + y 1 ≤ ζ 0 ∧ y 0 ≤ ζ 1 ∧ y 1 ≤ ζ 2 := fun y ↦ by
    rw [mem_paramPolytope_iff, mem_configCone_ex1DG_iff]
    constructor
    · rintro ⟨hg, hz⟩
      have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2
      simp only [ex1DZ_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two] at hz0 hz1 hz2
      exact ⟨hg, by linarith, by linarith, by linarith⟩
    · rintro ⟨hg, hz0, hz1, hz2⟩
      refine ⟨hg, fun r ↦ ?_⟩
      fin_cases r <;> dsimp <;>
        simp only [ex1DZ_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two] <;>
        linarith
  have hΩ_eval :
      ex1DΩ 0 *ᵥ ζ = ![ζ 1, ζ 0 - ζ 1] ∧
      ex1DΩ 1 *ᵥ ζ = ![ζ 0 - ζ 2, ζ 2] ∧
      ex1DΩ 2 *ᵥ ζ = ![ζ 1, -ζ 1] ∧
      ex1DΩ 3 *ᵥ ζ = ![-ζ 2, ζ 2] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> dsimp <;>
      simp only [ex1DΩ_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three] <;>
      ring
  constructor
  · intro heq
    have h0_mem : ex1DΩ 0 *ᵥ ζ ∈ paramPolytope ex1DG ex1DZ ζ := by
      rw [heq]; exact subset_convexHull ℝ _ ⟨(0 : Fin 4), rfl⟩
    have h2_mem : ex1DΩ 2 *ᵥ ζ ∈ paramPolytope ex1DG ex1DZ ζ := by
      rw [heq]; exact subset_convexHull ℝ _ ⟨(2 : Fin 4), rfl⟩
    rw [hmem_param, hΩ_eval.1] at h0_mem
    rw [hmem_param, hΩ_eval.2.2.1] at h2_mem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0_mem h2_mem
    exact mem_metaCone_ex1DH_iff.mpr ⟨by linarith [h2_mem.2.1], by linarith [h0_mem.2.2.2]⟩
  · intro hζ
    obtain ⟨hζ0, hζ_sum⟩ := mem_metaCone_ex1DH_iff.mp hζ
    have hvert_mem : ∀ j : Fin 4, ex1DΩ j *ᵥ ζ ∈ paramPolytope ex1DG ex1DZ ζ := by
      intro j
      rw [hmem_param]
      fin_cases j
      · dsimp; rw [hΩ_eval.1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine ⟨by linarith, by linarith, le_rfl, by linarith⟩
      · dsimp; rw [hΩ_eval.2.1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine ⟨by linarith, by linarith, by linarith, le_rfl⟩
      · dsimp; rw [hΩ_eval.2.2.1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine ⟨by linarith, by linarith, le_rfl, by linarith⟩
      · dsimp; rw [hΩ_eval.2.2.2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine ⟨by linarith, by linarith, by linarith, le_rfl⟩
    apply Subset.antisymm
    · intro y hy
      obtain ⟨hy_sum0, hy_sum, hy0, hy1⟩ := (hmem_param y).mp hy
      let s : ℝ := y 0 + y 1
      let t : ℝ := if h0 : ζ 0 = 0 then 0 else s / ζ 0
      have ht0 : 0 ≤ t := by
        dsimp only [t]
        split_ifs with h0
        · exact le_rfl
        · exact div_nonneg (by linarith) hζ0
      have ht1 : t ≤ 1 := by
        dsimp only [t]
        split_ifs with h0
        · exact zero_le_one
        · exact (div_le_one (lt_of_le_of_ne hζ0 (Ne.symm h0))).mpr hy_sum
      have hts : t * ζ 0 = s := by
        dsimp only [t]
        split_ifs with h0
        · have hs0 : s = 0 := by dsimp only [s]; linarith
          simp [h0, hs0]
        · exact div_mul_cancel₀ s h0
      let pL : Fin 2 → ℝ := (1 - t) • (ex1DΩ 3 *ᵥ ζ) + t • (ex1DΩ 1 *ᵥ ζ)
      let pR : Fin 2 → ℝ := (1 - t) • (ex1DΩ 2 *ᵥ ζ) + t • (ex1DΩ 0 *ᵥ ζ)
      have hpL_hull : pL ∈ convexHull ℝ (Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ) :=
        segment_subset_convexHull
          (show ex1DΩ 3 *ᵥ ζ ∈ Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ from ⟨3, rfl⟩)
          (show ex1DΩ 1 *ᵥ ζ ∈ Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ from ⟨1, rfl⟩)
          ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
      have hpR_hull : pR ∈ convexHull ℝ (Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ) :=
        segment_subset_convexHull
          (show ex1DΩ 2 *ᵥ ζ ∈ Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ from ⟨2, rfl⟩)
          (show ex1DΩ 0 *ᵥ ζ ∈ Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ from ⟨0, rfl⟩)
          ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
      have hpL_coord : pL 0 = s - ζ 2 ∧ pL 1 = ζ 2 := by
        dsimp only [pL]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hΩ_eval.2.1, hΩ_eval.2.2.2]
        constructor
        · simp only [Matrix.cons_val_zero]; linarith
        · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      have hpR_coord : pR 0 = ζ 1 ∧ pR 1 = s - ζ 1 := by
        dsimp only [pR]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hΩ_eval.1, hΩ_eval.2.2.1]
        constructor
        · simp only [Matrix.cons_val_zero]; ring
        · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      rcases (show s - ζ 2 ≤ ζ 1 by linarith).eq_or_lt with hdeg | hlt
      · have hy_eq : y = pR := by
          ext i; fin_cases i <;> dsimp
          · rw [hpR_coord.1]; linarith
          · rw [hpR_coord.2]; dsimp only [s]; linarith
        rwa [hy_eq]
      · let α : ℝ := (y 0 - (s - ζ 2)) / (ζ 1 - (s - ζ 2))
        have hden : 0 < ζ 1 - (s - ζ 2) := sub_pos.mpr hlt
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (by dsimp only [s]; linarith)) hden.le
        have hα1 : α ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hy0 _)
        have hseg := (convex_convexHull ℝ (Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ)).segment_subset
          hpL_hull hpR_hull ⟨1 - α, α, sub_nonneg.mpr hα1, hα0, sub_add_cancel 1 α, rfl⟩
        have hy_eq : (1 - α) • pL + α • pR = y := by
          ext i; fin_cases i <;> dsimp
          · rw [hpL_coord.1, hpR_coord.1]
            dsimp only [α]
            rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
              div_eq_iff hden.ne']
            ring
          · rw [hpL_coord.2, hpR_coord.2]
            dsimp only [α]
            rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
              div_eq_iff hden.ne']
            dsimp only [s]
            ring
        rwa [hy_eq] at hseg
    · refine convexHull_min ?_ (convex_paramPolytope ex1DG ex1DZ ζ)
      rintro _ ⟨j, rfl⟩
      exact hvert_mem j

/-- Domination property for the two extreme vertex maps `{Ω₀, Ω₁}` on `metaCone ex1DH`. -/
theorem ex1D_extremeVertex_domination (ζ : Fin 3 → ℝ) (hζ : ζ ∈ metaCone ex1DH) :
    (∀ j : Fin 2, ex1DΩ (Fin.castLE (by omega) j) *ᵥ ζ ∈ paramPolytope ex1DG ex1DZ ζ) ∧
    ∀ y ∈ paramPolytope ex1DG ex1DZ ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin 2 ↦ ex1DΩ (Fin.castLE (by omega) j) *ᵥ ζ),
        polytopeSet ex1DY y ⊆ polytopeSet ex1DY y' := by
  obtain ⟨hζ0, hζ_sum⟩ := mem_metaCone_ex1DH_iff.mp hζ
  have h0_mem : ex1DΩ 0 *ᵥ ζ ∈ paramPolytope ex1DG ex1DZ ζ :=
    (ex1D_isMetaVertexRepresentation ζ).mpr hζ ▸ subset_convexHull ℝ _ ⟨(0 : Fin 4), rfl⟩
  have h1_mem : ex1DΩ 1 *ᵥ ζ ∈ paramPolytope ex1DG ex1DZ ζ :=
    (ex1D_isMetaVertexRepresentation ζ).mpr hζ ▸ subset_convexHull ℝ _ ⟨(1 : Fin 4), rfl⟩
  refine ⟨fun j ↦ by fin_cases j <;> [exact h0_mem; exact h1_mem], fun y hy ↦ ?_⟩
  rw [mem_paramPolytope_iff, mem_configCone_ex1DG_iff] at hy
  have hz0 := hy.2 0; have hz1 := hy.2 1; have hz2 := hy.2 2
  simp only [ex1DZ_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two] at hz0 hz1 hz2
  have hz0' : y 0 + y 1 ≤ ζ 0 := by linarith
  have hz1' : y 0 ≤ ζ 1 := by linarith
  have hz2' : y 1 ≤ ζ 2 := by linarith
  have hΩ0 : ex1DΩ 0 *ᵥ ζ = ![ζ 1, ζ 0 - ζ 1] := by
    ext i; fin_cases i <;> dsimp <;>
      simp only [ex1DΩ_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three] <;>
      ring
  have hΩ1 : ex1DΩ 1 *ᵥ ζ = ![ζ 0 - ζ 2, ζ 2] := by
    ext i; fin_cases i <;> dsimp <;>
      simp only [ex1DΩ_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three] <;>
      ring
  by_cases hleft : y 0 ≤ ζ 0 - ζ 2
  · refine ⟨ex1DΩ 1 *ᵥ ζ,
      subset_convexHull ℝ _ ⟨(1 : Fin 2), rfl⟩, fun x hx ↦ ?_⟩
    obtain ⟨hl, hu⟩ := mem_polytopeSet_ex1DY_iff.mp hx
    rw [mem_polytopeSet_ex1DY_iff, hΩ1]
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  · push Not at hleft
    have hlt : ζ 0 - ζ 2 < ζ 1 := lt_of_lt_of_le hleft hz1'
    let den : ℝ := ζ 1 - (ζ 0 - ζ 2)
    have hden : 0 < den := sub_pos.mpr hlt
    let t : ℝ := (y 0 - (ζ 0 - ζ 2)) / den
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hleft.le) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hz1' _)
    let y' : Fin 2 → ℝ := (1 - t) • (ex1DΩ 1 *ᵥ ζ) + t • (ex1DΩ 0 *ᵥ ζ)
    refine ⟨y',
      segment_subset_convexHull
        (show ex1DΩ (Fin.castLE (by omega) (1 : Fin 2)) *ᵥ ζ ∈
            Set.range fun j : Fin 2 ↦ ex1DΩ (Fin.castLE (by omega) j) *ᵥ ζ from ⟨1, rfl⟩)
        (show ex1DΩ (Fin.castLE (by omega) (0 : Fin 2)) *ᵥ ζ ∈
            Set.range fun j : Fin 2 ↦ ex1DΩ (Fin.castLE (by omega) j) *ᵥ ζ from ⟨0, rfl⟩)
        ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩, fun x hx ↦ ?_⟩
    obtain ⟨hl, hu⟩ := mem_polytopeSet_ex1DY_iff.mp hx
    have hy'0 : y' 0 = y 0 := by
      dsimp only [y']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hΩ0, hΩ1]
      simp only [Matrix.cons_val_zero]
      dsimp only [t, den]
      rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_iff hden.ne']
      ring
    have hy'1 : y' 1 = ζ 0 - y 0 := by
      dsimp only [y']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hΩ0, hΩ1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [t, den]
      rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_iff hden.ne']
      ring
    rw [mem_polytopeSet_ex1DY_iff, hy'0, hy'1]
    exact ⟨by linarith, by linarith⟩

/-- Concrete joint instantiation of `\label{eq::extremeConvex}`
(`convexHull_extremeVertexPolytopes_eq_iUnion`) at `ζ = ![2, 2, 2] ∈ metaCone ex1DH`. -/
theorem ex1D_convexHull_extremeVertexPolytopes_eq_iUnion :
    let ζ : Fin 3 → ℝ := ![2, 2, 2]
    convexHull ℝ (⋃ j ∈ ({0, 1} : Set (Fin 4)), polytopeSet ex1DY (ex1DΩ j *ᵥ ζ)) =
      ⋃ X ∈ polytopicSetFamily ex1DY ex1DG ex1DZ ζ, (X : Set (StateSpace 1)) := by
  intro ζ
  have hζ : ζ ∈ metaCone ex1DH := by
    rw [mem_metaCone_ex1DH_iff]; dsimp [ζ]; constructor <;> norm_num
  have hdom := ex1D_extremeVertex_domination ζ hζ
  refine convexHull_extremeVertexPolytopes_eq_iUnion ex1D_isVertexRepresentation ?_ ?_
  · intro j hj
    rcases hj with rfl | rfl
    · exact hdom.1 0
    · exact hdom.1 1
  · intro y hy
    obtain ⟨y', hy'_hull, hyy'⟩ := hdom.2 y hy
    refine ⟨y', ?_, hyy'⟩
    have hsub : (Set.range fun j : Fin 2 ↦ ex1DΩ (Fin.castLE (by omega) j) *ᵥ ζ) ⊆
        (fun j ↦ ex1DΩ j *ᵥ ζ) '' ({0, 1} : Set (Fin 4)) := by
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> [exact ⟨0, Or.inl rfl, rfl⟩; exact ⟨1, Or.inr rfl, rfl⟩]
    exact convexHull_mono hsub hy'_hull

end PolytopicWitness1D

end Papers.arxiv_2307_04146
