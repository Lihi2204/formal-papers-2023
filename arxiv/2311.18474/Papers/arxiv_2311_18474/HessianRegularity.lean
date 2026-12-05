module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.SphericalNullSpace

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pinned Reduced Newton System and $C^1$ Regularity of the Spherical Hessian

This module formalizes the pinned reduced Newton linear system `\eqref{eq:newtonstephat}`
obtained by fixing the azimuthal coordinate of a reference vertex `i₀`, constructs the
`tetrahedronSurface` counterexample showing that pinning a single longitude does not remove the
independent $x$-axis rotational null direction `tetRotXNullVec`, and establishes $C^1$ smoothness
(hence local Lipschitz continuity and local coercivity persistence) of `sphericalHessian` around
any non-degenerate spherical map, under standard Lean axioms.

## Main declarations

* `PinnedSphCoord`, `extendPinned`, `restrictPinned`, `pinnedMatrix`, `pinnedHessian`,
  `pinnedGrad`: reduced $(2|V| - 1)$-dimensional coordinate space, extension/restriction maps,
  and pinned Hessian/gradient carriers.
* `pinnedHessian_isSymm`, `pinnedHessian_eq_zero_of_not_adj`,
  `pinnedHessian_mulVec_eq_neg_pinnedGrad_iff`: symmetry, graph sparsity, and equivalence between
  the pinned linear system $\hat{H}\hat{\mathbf{s}} = -\hat{\mathbf{g}}$ and the full Newton
  equation $H\mathbf{s} = -\mathbf{g}$ (`\eqref{eq:newtonstephat}`).
* `exists_pinnedHessian_tet_singular`: singularity of `pinnedHessian` on
  `regularSphericalTetrahedron` witnessing that single-vertex longitude pinning leaves a nontrivial
  rotational kernel.
* `contDiffAt_sphericalHessian`, `exists_ball_lipschitz_coercive_of_contDiffAt`: $C^1$ regularity
  of `sphericalHessian` on the open locus of non-degenerate spherical embeddings and local
  Lipschitz/coercivity neighborhoods for matrix-valued $C^1$ families.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 4 (`\label{sec:algorithm}`, lines 896–916):
* `\label{eq:newtonstephat}`, lines 896–912: `PinnedSphCoord`, `extendPinned`, `restrictPinned`,
  `pinnedHessian`, `pinnedGrad`, `pinnedHessian_mulVec_eq_neg_pinnedGrad_iff`.

## Formalization notes

See `Papers/arxiv-2311.18474/README.md` (`## Formalization Notes` §4) on lines 896–912
(`\eqref{eq:newtonstephat}`): fixing the first azimuthal entry eliminates `latitudeNullVec`, yet
at `regularSphericalTetrahedron` the reduced Hessian $\hat{H}$ remains singular
(`exists_pinnedHessian_tet_singular`).
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Pinned Reduced Newton Linear System -/

section PinnedNewtonSystem

/-- Coordinate index type on `Fin 2 × V` with the single azimuthal entry `(0, i₀)` removed. -/
abbrev PinnedSphCoord (V : Type*) (i₀ : V) := {p : Fin 2 × V // p ≠ (0, i₀)}

/-- Zero-extension of a pinned vector `u : PinnedSphCoord V i₀ → ℝ` to `Fin 2 × V → ℝ`. -/
def extendPinned {V : Type*} [DecidableEq V] (i₀ : V) (u : PinnedSphCoord V i₀ → ℝ) :
    Fin 2 × V → ℝ :=
  fun p ↦ if hp : p = (0, i₀) then 0 else u ⟨p, hp⟩

lemma extendPinned_def {V : Type*} [DecidableEq V] (i₀ : V) (u : PinnedSphCoord V i₀ → ℝ) :
    extendPinned i₀ u = fun p ↦ if hp : p = (0, i₀) then 0 else u ⟨p, hp⟩ := by rfl

@[simp, grind =] lemma extendPinned_apply_eq {V : Type*} [DecidableEq V] (i₀ : V)
    (u : PinnedSphCoord V i₀ → ℝ) : extendPinned i₀ u (0, i₀) = 0 := by
  simp [extendPinned_def]

@[simp] lemma extendPinned_apply_ne {V : Type*} [DecidableEq V] (i₀ : V)
    (u : PinnedSphCoord V i₀ → ℝ) {p : Fin 2 × V} (hp : p ≠ (0, i₀)) :
    extendPinned i₀ u p = u ⟨p, hp⟩ := by
  simp [extendPinned_def, hp]

@[simp] lemma extendPinned_zero {V : Type*} [DecidableEq V] (i₀ : V) :
    extendPinned i₀ (0 : PinnedSphCoord V i₀ → ℝ) = 0 := by
  ext p; by_cases hp : p = (0, i₀) <;> simp [hp]

lemma extendPinned_add {V : Type*} [DecidableEq V] (i₀ : V)
    (u v : PinnedSphCoord V i₀ → ℝ) :
    extendPinned i₀ (u + v) = extendPinned i₀ u + extendPinned i₀ v := by
  ext p; by_cases hp : p = (0, i₀) <;> simp [hp]

lemma extendPinned_sub {V : Type*} [DecidableEq V] (i₀ : V)
    (u v : PinnedSphCoord V i₀ → ℝ) :
    extendPinned i₀ (u - v) = extendPinned i₀ u - extendPinned i₀ v := by
  ext p; by_cases hp : p = (0, i₀) <;> simp [hp]

lemma extendPinned_smul {V : Type*} [DecidableEq V] (i₀ : V) (c : ℝ)
    (u : PinnedSphCoord V i₀ → ℝ) :
    extendPinned i₀ (c • u) = c • extendPinned i₀ u := by
  ext p; by_cases hp : p = (0, i₀) <;> simp [hp]

/-- Restriction of `u : Fin 2 × V → ℝ` to the pinned coordinates `PinnedSphCoord V i₀`. -/
def restrictPinned {V : Type*} (i₀ : V) (u : Fin 2 × V → ℝ) : PinnedSphCoord V i₀ → ℝ :=
  fun p ↦ u p.1

lemma restrictPinned_def {V : Type*} (i₀ : V) (u : Fin 2 × V → ℝ) :
    restrictPinned i₀ u = fun p ↦ u p.1 := by rfl

@[simp, grind =] lemma restrictPinned_apply {V : Type*} (i₀ : V) (u : Fin 2 × V → ℝ)
    (p : PinnedSphCoord V i₀) : restrictPinned i₀ u p = u p.1 := by rfl

@[simp] lemma restrictPinned_extendPinned {V : Type*} [DecidableEq V] (i₀ : V)
    (u : PinnedSphCoord V i₀ → ℝ) : restrictPinned i₀ (extendPinned i₀ u) = u := by
  ext ⟨p, hp⟩; simp [hp]

lemma extendPinned_restrictPinned_of_apply_eq_zero {V : Type*} [DecidableEq V] {i₀ : V}
    {u : Fin 2 × V → ℝ} (hu : u (0, i₀) = 0) :
    extendPinned i₀ (restrictPinned i₀ u) = u := by
  ext p; by_cases hp : p = (0, i₀)
  · subst hp; simp [hu]
  · simp [hp]

/-- Exact gauge decomposition of any vector `u : Fin 2 × V → ℝ` along `latitudeNullVec` and the
pinned zero-extension of `u - u (0, i₀) • latitudeNullVec`. -/
lemma eq_extendPinned_add_latitudeNullVec {V : Type*} [DecidableEq V] (i₀ : V)
    (u : Fin 2 × V → ℝ) :
    u = extendPinned i₀ (restrictPinned i₀ (u - u (0, i₀) • latitudeNullVec)) +
      u (0, i₀) • latitudeNullVec := by
  ext p; by_cases hp : p = (0, i₀)
  · subst hp; simp
  · simp [hp]

/-- `extendPinned i₀` is an $\ell^2$ isometry from `PinnedSphCoord V i₀` to `Fin 2 × V`. -/
theorem norm_toLp_extendPinned {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V)
    (u : PinnedSphCoord V i₀ → ℝ) :
    ‖WithLp.toLp 2 (extendPinned i₀ u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, i₀)), extendPinned_apply_eq, sq,
    mul_zero, zero_add,
    Finset.sum_subtype (Finset.univ.erase (0, i₀)) (p := fun p ↦ p ≠ (0, i₀))
      (fun p ↦ by simp)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [extendPinned_apply_ne i₀ u p.2]

/-- Principal submatrix obtained by deleting the row and column `(0, i₀)`. -/
def pinnedMatrix {V : Type*} (M : Matrix (Fin 2 × V) (Fin 2 × V) ℝ) (i₀ : V) :
    Matrix (PinnedSphCoord V i₀) (PinnedSphCoord V i₀) ℝ :=
  Matrix.of fun p q ↦ M p.1 q.1

@[simp, grind =] lemma pinnedMatrix_apply {V : Type*}
    (M : Matrix (Fin 2 × V) (Fin 2 × V) ℝ) (i₀ : V) (p q : PinnedSphCoord V i₀) :
    pinnedMatrix M i₀ p q = M p.1 q.1 := by rfl

lemma mulVec_extendPinned {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix (Fin 2 × V) (Fin 2 × V) ℝ) (i₀ : V) (u : PinnedSphCoord V i₀ → ℝ)
    {p : Fin 2 × V} (hp : p ≠ (0, i₀)) :
    (M *ᵥ extendPinned i₀ u) p = (pinnedMatrix M i₀ *ᵥ u) ⟨p, hp⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, i₀)), extendPinned_apply_eq, mul_zero,
    zero_add,
    Finset.sum_subtype (Finset.univ.erase (0, i₀)) (p := fun q ↦ q ≠ (0, i₀))
      (fun q ↦ by simp)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [extendPinned_apply_ne i₀ u q.2]; rfl

lemma restrictPinned_mulVec_extendPinned {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix (Fin 2 × V) (Fin 2 × V) ℝ) (i₀ : V) (u : PinnedSphCoord V i₀ → ℝ) :
    restrictPinned i₀ (M *ᵥ extendPinned i₀ u) = pinnedMatrix M i₀ *ᵥ u :=
  funext fun p ↦ mulVec_extendPinned M i₀ u p.2

/-- Pinned spherical Hessian matrix $\hat{H}$ obtained by removing vertex `i₀`'s azimuthal row and
column from `sphericalHessian`. -/
noncomputable def pinnedHessian {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i₀ : V) :
    Matrix (PinnedSphCoord V i₀) (PinnedSphCoord V i₀) ℝ :=
  pinnedMatrix (sphericalHessian T v θ φ) i₀

/-- Pinned spherical gradient vector $\hat{\mathbf{g}}$ obtained by dropping entry `(0, i₀)` from
`sphericalGrad`. -/
noncomputable def pinnedGrad {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i₀ : V) :
    PinnedSphCoord V i₀ → ℝ :=
  restrictPinned i₀ (sphericalGrad T v θ φ)

lemma pinnedHessian_def {V : Type*} [Fintype V] [DecidableEq V] (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i₀ : V) :
    pinnedHessian T v θ φ i₀ = pinnedMatrix (sphericalHessian T v θ φ) i₀ := by rfl

lemma pinnedGrad_def {V : Type*} [Fintype V] [DecidableEq V] (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i₀ : V) :
    pinnedGrad T v θ φ i₀ = restrictPinned i₀ (sphericalGrad T v θ φ) := by rfl

section PinnedProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry of the pinned spherical Hessian $\hat{H}$ at any non-degenerate spherical map. -/
theorem pinnedHessian_isSymm (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (i₀ : V) :
    (pinnedHessian T v θ φ i₀).IsSymm := by
  ext p q; exact congrFun (congrFun (sphericalHessian_isSymm T v hf).eq p.1) q.1

/-- Preservation of the cotangent-graph sparsity pattern in the pinned Hessian $\hat{H}$. -/
theorem pinnedHessian_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i₀ : V)
    {p q : PinnedSphCoord V i₀} (hne : p.1.2 ≠ q.1.2) (hn : ¬ T.graph.Adj p.1.2 q.1.2) :
    pinnedHessian T v θ φ i₀ p q = 0 :=
  sphericalHessian_eq_zero_of_not_adj T v θ φ p.1.1 q.1.1 hne
    (mt (T.graph_adj_iff p.1.2 q.1.2).mpr hn)

/-- Equivalence `\eqref{eq:newtonstephat}`: $\hat{H}\hat{\mathbf{s}} = -\hat{\mathbf{g}}$ holds
if and only if the zero-extended step $\mathbf{s} = [0; \hat{\mathbf{s}}]$ solves the full
Newton system $H\mathbf{s} = -\mathbf{g}$. -/
theorem pinnedHessian_mulVec_eq_neg_pinnedGrad_iff (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (i₀ : V)
    (sHat : PinnedSphCoord V i₀ → ℝ) :
    pinnedHessian T v θ φ i₀ *ᵥ sHat = -pinnedGrad T v θ φ i₀ ↔
      sphericalHessian T v θ φ *ᵥ extendPinned i₀ sHat = -sphericalGrad T v θ φ := by
  set H := sphericalHessian T v θ φ
  set g := sphericalGrad T v θ φ
  set s := extendPinned i₀ sHat
  constructor
  · intro hhat
    have hrest : ∀ p : Fin 2 × V, p ≠ (0, i₀) → (H *ᵥ s + g) p = 0 := fun p hp ↦ by
      have h1 := congrFun hhat ⟨p, hp⟩
      rw [pinnedHessian_def, Pi.neg_apply, pinnedGrad_def, restrictPinned_apply,
        ← mulVec_extendPinned H i₀ sHat hp] at h1
      change (H *ᵥ s) p = -g p at h1
      rw [Pi.add_apply, h1, neg_add_cancel]
    have hsum_lat : latitudeNullVec ⬝ᵥ (H *ᵥ s + g) = 0 := by
      have hH_lat : latitudeNullVec ⬝ᵥ (H *ᵥ s) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (sphericalHessian_isSymm T v hf).eq, sphericalHessian_mulVec_latitudeNullVec T v hf,
          zero_dotProduct]
      have hg_lat : latitudeNullVec ⬝ᵥ g = 0 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, latitudeNullVec_apply,
          Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, zero_mul]
        simpa [g] using sum_sphericalGradTheta_eq_zero T v θ φ
      rw [dotProduct_add, hH_lat, hg_lat, add_zero]
    have h0 : (H *ᵥ s + g) (0, i₀) = 0 := by
      have hsing : latitudeNullVec ⬝ᵥ (H *ᵥ s + g) = (H *ᵥ s + g) (0, i₀) := by
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0, i₀))]
        simp only [latitudeNullVec_apply, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_zero fun q hq ↦ by
          rw [hrest q (Finset.ne_of_mem_erase hq), mul_zero], add_zero]
      linarith [hsum_lat]
    ext p
    by_cases hp : p = (0, i₀)
    · rw [hp]; exact eq_neg_of_add_eq_zero_left h0
    · exact eq_neg_of_add_eq_zero_left (hrest p hp)
  · intro hfull
    ext ⟨p, hp⟩
    rw [pinnedHessian_def, Pi.neg_apply, pinnedGrad_def, restrictPinned_apply,
      ← mulVec_extendPinned H i₀ sHat hp]
    exact congrFun hfull p

end PinnedProperties

/-- Counterexample to `\eqref{eq:newtonstephat}` removing rotational singularity: at the conformal
map `regularSphericalTetrahedron` (`(tetSphTheta, tetSphPhi)`), `pinnedHessian` with vertex `0`'s
azimuth pinned remains singular because `tetRotXNullVec - tetRotXNullVec (0, 0) • latitudeNullVec`
lies in its kernel and is nonzero at `(1, 0)`. -/
theorem exists_pinnedHessian_tet_singular :
    ∃ wHat : PinnedSphCoord (Fin 4) 0 → ℝ,
      wHat ≠ 0 ∧
      pinnedHessian tetrahedronSurface regularSphericalTetrahedron tetSphTheta tetSphPhi 0 *ᵥ
        wHat = 0 ∧
      ¬ IsUnit (pinnedHessian tetrahedronSurface regularSphericalTetrahedron
        tetSphTheta tetSphPhi 0) := by
  let w : Fin 2 × Fin 4 → ℝ := tetRotXNullVec - tetRotXNullVec (0, 0) • latitudeNullVec
  let wHat : PinnedSphCoord (Fin 4) 0 → ℝ := restrictPinned 0 w
  have hw0 : w (0, 0) = 0 := by simp [w]
  have hf : IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap tetSphTheta tetSphPhi) := by
    rw [sphCoordMap_tetSph]; exact isNonDegenerateEmbedding_regularSphericalTetrahedron
  have hw_null : sphericalHessian tetrahedronSurface regularSphericalTetrahedron
      tetSphTheta tetSphPhi *ᵥ w = 0 := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sphericalHessian_tet_mulVec_tetRotXNullVec,
      sphericalHessian_mulVec_latitudeNullVec _ _ hf, smul_zero, sub_zero]
  have hmul0 : pinnedHessian tetrahedronSurface regularSphericalTetrahedron
      tetSphTheta tetSphPhi 0 *ᵥ wHat = 0 := by
    rw [pinnedHessian_def, ← restrictPinned_mulVec_extendPinned,
      extendPinned_restrictPinned_of_apply_eq_zero hw0, hw_null]
    rfl
  have hne : wHat ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(1, 0), by decide⟩
    simp only [wHat, restrictPinned_apply, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      tetRotXNullVec_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, latitudeNullVec_apply,
      mul_zero, sub_zero, tetSphTheta_def, Matrix.cons_val_zero, Real.sin_pi_div_four,
      Pi.zero_apply] at hval
    linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
  refine ⟨wHat, hne, hmul0, fun hunit ↦ ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact hne (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero hmul0)

end PinnedNewtonSystem

/-! ### $C^1$ Smoothness and Local Coercivity Persistence of `sphericalHessian` -/

section HessianRegularity

private lemma contDiffAt_euclideanCross {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : G → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun t ↦ EuclideanGeometry.euclideanCross (a t) (b t)) x := by
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (EuclideanGeometry.euclideanCross u).toContinuousLinearMap
        map_add' := fun u v ↦ by ext w; simp
        map_smul' := fun r u ↦ by ext w; simp }
  exact B.isBoundedBilinearMap.contDiff.contDiffAt.comp x (ha.prodMk hb)

/-- `triArea (a t) (b t) (c t)` is smooth at every point where `(a x, b x, c x)` is a
non-degenerate triangle. -/
theorem contDiffAt_triArea {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    ContDiffAt ℝ n (fun t ↦ triArea (a t) (b t) (c t)) x := by
  let cr : G → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ EuclideanGeometry.euclideanCross (a t - b t) (b t - c t)
  have hcr : ContDiffAt ℝ n cr x := contDiffAt_euclideanCross (ha.sub hb) (hb.sub hc)
  have hnsq : ContDiffAt ℝ n (fun t ↦ ‖cr t‖ ^ 2) x := by
    simpa only [real_inner_self_eq_norm_sq] using hcr.inner ℝ hcr
  have hne : ‖cr x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (isNonDegenerateTri_iff_cross_ne_zero.mp hnd))
  have hsqrt : ContDiffAt ℝ n (fun t ↦ √(‖cr t‖ ^ 2)) x := hnsq.sqrt hne
  have heq : (fun t ↦ triArea (a t) (b t) (c t)) = fun t ↦ (1 / 2 : ℝ) * √(‖cr t‖ ^ 2) := by
    ext t; simp only [triArea_eq_norm_cross, cr, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]; exact contDiffAt_const.mul hsqrt

/-- `triCotOpp (a t) (b t) (c t)` is smooth at every non-degenerate triangle. -/
theorem contDiffAt_triCotOpp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    ContDiffAt ℝ n (fun t ↦ triCotOpp (a t) (b t) (c t)) x := by
  have hnum : ContDiffAt ℝ n (fun t ↦ -⟪b t - c t, c t - a t⟫_ℝ) x :=
    ((hb.sub hc).inner ℝ (hc.sub ha)).neg
  have hden : ContDiffAt ℝ n (fun t ↦ 2 * triArea (a t) (b t) (c t)) x :=
    contDiffAt_const.mul (contDiffAt_triArea ha hb hc hnd)
  have hden_ne : 2 * triArea (a x) (b x) (c x) ≠ 0 := (mul_pos two_pos hnd).ne'
  have heq : (fun t ↦ triCotOpp (a t) (b t) (c t)) =
      fun t ↦ -⟪b t - c t, c t - a t⟫_ℝ / (2 * triArea (a t) (b t) (c t)) :=
    funext fun t ↦ triCotOpp_def _ _ _
  rw [heq]; exact hnum.div hden hden_ne

/-- `triAreaGradI (a t) (b t) (c t)` is smooth at every non-degenerate triangle. -/
theorem contDiffAt_triAreaGradI {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    ContDiffAt ℝ n (fun t ↦ triAreaGradI (a t) (b t) (c t)) x := by
  have hc1 := contDiffAt_triCotOpp ha hb hc hnd
  have hc2 := contDiffAt_triCotOpp hc ha hb
    ((isNonDegenerateTri_cycle _ _ _).mpr ((isNonDegenerateTri_cycle _ _ _).mpr hnd))
  have heq : (fun t ↦ triAreaGradI (a t) (b t) (c t)) =
      fun t ↦ (1 / 2 : ℝ) •
        (triCotOpp (a t) (b t) (c t) • (a t - b t) - triCotOpp (c t) (a t) (b t) • (c t - a t)) :=
    funext fun t ↦ triAreaGradI_def _ _ _
  rw [heq]
  exact (contDiffAt_const (c := (1 / 2 : ℝ))).smul
    ((hc1.smul (ha.sub hb)).sub (hc2.smul (hc.sub ha)))

/-- Smoothness of `triCotOppGradI (a t) (b t) (c t)` at any non-degenerate triangle. -/
theorem contDiffAt_triCotOppGradI {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    ContDiffAt ℝ n (fun t ↦ triCotOppGradI (a t) (b t) (c t)) x := by
  have hA := contDiffAt_triArea ha hb hc hnd
  have hinv : ContDiffAt ℝ n (fun t ↦ 1 / triArea (a t) (b t) (c t)) x :=
    (contDiffAt_const (c := (1 : ℝ))).div hA hnd.ne'
  have hc1 := contDiffAt_triCotOpp ha hb hc hnd
  have hg1 := contDiffAt_triAreaGradI ha hb hc hnd
  exact (hinv.smul (((hc1.smul hg1).neg).add
      ((contDiffAt_const (c := (1 / 2 : ℝ))).smul (hb.sub hc))) :
    ContDiffAt ℝ n (fun t ↦ triCotOppGradI (a t) (b t) (c t)) x)

/-- Smoothness of `triCotOppGradJ (a t) (b t) (c t)` at any non-degenerate triangle. -/
theorem contDiffAt_triCotOppGradJ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    ContDiffAt ℝ n (fun t ↦ triCotOppGradJ (a t) (b t) (c t)) x := by
  have hA := contDiffAt_triArea ha hb hc hnd
  have hinv : ContDiffAt ℝ n (fun t ↦ 1 / triArea (a t) (b t) (c t)) x :=
    (contDiffAt_const (c := (1 : ℝ))).div hA hnd.ne'
  have hc1 := contDiffAt_triCotOpp ha hb hc hnd
  have hg2 := contDiffAt_triAreaGradI hb hc ha ((isNonDegenerateTri_cycle _ _ _).mpr hnd)
  exact (hinv.smul (((hc1.smul hg2).neg).sub
      ((contDiffAt_const (c := (1 / 2 : ℝ))).smul (hc.sub ha))) :
    ContDiffAt ℝ n (fun t ↦ triCotOppGradJ (a t) (b t) (c t)) x)

/-- Smoothness of `triCotOppGradK (a t) (b t) (c t)` at any non-degenerate triangle. -/
theorem contDiffAt_triCotOppGradK {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b c : G → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x)
    (hnd : IsNonDegenerateTri (a x) (b x) (c x)) :
    ContDiffAt ℝ n (fun t ↦ triCotOppGradK (a t) (b t) (c t)) x := by
  have hA := contDiffAt_triArea ha hb hc hnd
  have hinv : ContDiffAt ℝ n (fun t ↦ 1 / triArea (a t) (b t) (c t)) x :=
    (contDiffAt_const (c := (1 : ℝ))).div hA hnd.ne'
  have hc1 := contDiffAt_triCotOpp ha hb hc hnd
  have hg3 := contDiffAt_triAreaGradI hc ha hb
    ((isNonDegenerateTri_cycle _ _ _).mpr ((isNonDegenerateTri_cycle _ _ _).mpr hnd))
  exact (hinv.smul (((hc1.smul hg3).neg).add
      ((contDiffAt_const (c := (1 / 2 : ℝ))).smul ((hc.sub ha).sub (hb.sub hc)))) :
    ContDiffAt ℝ n (fun t ↦ triCotOppGradK (a t) (b t) (c t)) x)

private lemma oppositeVerts_tri {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) {i ℓ k : V} (he : s(i, ℓ) ∈ T.edges)
    (hk : k ∈ T.oppositeVerts i ℓ) : IsNonDegenerateTri (f i) (f ℓ) (f k) := by
  rw [TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion] at hk
  obtain ⟨F, hFinc, hkF⟩ := hk
  have hFmem := (T.mem_incidentFaces_iff s(i, ℓ) F).mp hFinc
  have hiℓ : i ≠ ℓ := T.ne_of_mem_edges he
  have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkF)
  have hkℓ : k ≠ ℓ := Finset.ne_of_mem_erase hkF
  have hFeq : ({i, ℓ, k} : Finset V) = F := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxi | hx
      · exact hxi ▸ hFmem.2 i (Sym2.mem_mk_left i ℓ)
      · rcases Finset.mem_insert.mp hx with hxℓ | hx
        · exact hxℓ ▸ hFmem.2 ℓ (Sym2.mem_mk_right i ℓ)
        · exact Finset.mem_singleton.mp hx ▸
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkF))
    · rw [T.face_card F hFmem.1, Finset.card_insert_of_notMem (by simp [hiℓ, hki.symm]),
        Finset.card_pair hkℓ.symm]
  exact hf.tri hiℓ hki.symm hkℓ.symm (hFeq ▸ hFmem.1)

/-- Entrywise $C^1$ (in fact $C^\infty$) smoothness of `cotWeight` and `cotWeightGrad` along a
smooth vertex-embedding family `f` at a non-degenerate base map. -/
theorem contDiffAt_cotWeight_and_grad {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [Fintype V] [DecidableEq V] (T : TriangulatedSurface V)
    {f : G → V → EuclideanSpace ℝ (Fin 3)} {n : WithTop ℕ∞} {x : G}
    (hf_smooth : ∀ j : V, ContDiffAt ℝ n (fun t ↦ f t j) x)
    (hf_nd : IsNonDegenerateEmbedding T (f x)) (i ℓ j : V) :
    ContDiffAt ℝ n (fun t ↦ cotWeight T (f t) i ℓ) x ∧
      ContDiffAt ℝ n (fun t ↦ cotWeightGrad T (f t) i ℓ j) x := by
  by_cases he : s(i, ℓ) ∈ T.edges
  · have hw : (fun t ↦ cotWeight T (f t) i ℓ) =
        fun t ↦ ∑ k ∈ T.oppositeVerts i ℓ, (1 / 2 : ℝ) * triCotOpp (f t i) (f t ℓ) (f t k) := by
      ext t; simp [cotWeight_def, he]
    have hg : (fun t ↦ cotWeightGrad T (f t) i ℓ j) =
        fun t ↦ ∑ k ∈ T.oppositeVerts i ℓ,
          (1 / 2 : ℝ) • triCotOppVertexGrad (f t) i ℓ k j := by
      ext t; simp [cotWeightGrad_apply, he]
    rw [hw, hg]
    refine ⟨ContDiffAt.sum fun k hk ↦ ?_, ContDiffAt.sum fun k hk ↦ ?_⟩
    · exact contDiffAt_const.mul
        (contDiffAt_triCotOpp (hf_smooth i) (hf_smooth ℓ) (hf_smooth k)
          (oppositeVerts_tri T hf_nd he hk))
    · have hnd := oppositeVerts_tri T hf_nd he hk
      have hI : ContDiffAt ℝ n (fun t ↦ if j = i then triCotOppGradI (f t i) (f t ℓ) (f t k)
          else 0) x := by
        by_cases h : j = i
        · simp only [h, ↓reduceIte]; exact contDiffAt_triCotOppGradI
            (hf_smooth i) (hf_smooth ℓ) (hf_smooth k) hnd
        · simp only [h, ↓reduceIte]; exact contDiffAt_const
      have hJ : ContDiffAt ℝ n (fun t ↦ if j = ℓ then triCotOppGradJ (f t i) (f t ℓ) (f t k)
          else 0) x := by
        by_cases h : j = ℓ
        · simp only [h, ↓reduceIte]; exact contDiffAt_triCotOppGradJ
            (hf_smooth i) (hf_smooth ℓ) (hf_smooth k) hnd
        · simp only [h, ↓reduceIte]; exact contDiffAt_const
      have hK : ContDiffAt ℝ n (fun t ↦ if j = k then triCotOppGradK (f t i) (f t ℓ) (f t k)
          else 0) x := by
        by_cases h : j = k
        · simp only [h, ↓reduceIte]; exact contDiffAt_triCotOppGradK
            (hf_smooth i) (hf_smooth ℓ) (hf_smooth k) hnd
        · simp only [h, ↓reduceIte]; exact contDiffAt_const
      exact (contDiffAt_const (c := (1 / 2 : ℝ))).smul ((hI.add hJ).add hK)
  · simp only [cotWeight_eq_zero_of_notMem _ _ he, cotWeightGrad_of_notMem _ _ he]
    exact ⟨contDiffAt_const, contDiffAt_const⟩

private lemma contDiff_sphAngleEval {V : Type*} [Fintype V] (p : Fin 2 × V) :
    ContDiff ℝ ⊤ (fun ω : EuclideanSpace ℝ (Fin 2 × V) ↦ ω p) :=
  (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin 2 × V) →L[ℝ] ℝ).contDiff

private lemma contDiff_sphCoordMap_vertex {V : Type*} [Fintype V] (i : V) :
    ContDiff ℝ ⊤ (fun ω : EuclideanSpace ℝ (Fin 2 × V) ↦
      sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) i) := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  have hvec : ContDiff ℝ ⊤ (fun ω : EuclideanSpace ℝ (Fin 2 × V) ↦
      ![Real.cos (ω (0, i)) * Real.sin (ω (1, i)),
        Real.sin (ω (0, i)) * Real.sin (ω (1, i)),
        Real.cos (ω (1, i))]) := by
    rw [contDiff_pi]; intro c; fin_cases c
    · exact (Real.contDiff_cos.comp (contDiff_sphAngleEval (0, i))).mul
        (Real.contDiff_sin.comp (contDiff_sphAngleEval (1, i)))
    · exact (Real.contDiff_sin.comp (contDiff_sphAngleEval (0, i))).mul
        (Real.contDiff_sin.comp (contDiff_sphAngleEval (1, i)))
    · exact Real.contDiff_cos.comp (contDiff_sphAngleEval (1, i))
  have heq : (fun ω : EuclideanSpace ℝ (Fin 2 × V) ↦
      sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) i) =
      L ∘ fun ω ↦ ![Real.cos (ω (0, i)) * Real.sin (ω (1, i)),
        Real.sin (ω (0, i)) * Real.sin (ω (1, i)), Real.cos (ω (1, i))] := by
    ext ω c; fin_cases c <;> simp [L, sphCoordMap_apply, sphCoordPoint_def]
  rw [heq]; exact L.contDiff.comp hvec

/-- Entrywise $C^\infty$ smoothness of `sphericalHessian` as a function of the spherical angles on
`EuclideanSpace ℝ (Fin 2 × V)` around any non-degenerate spherical embedding. -/
theorem contDiffAt_sphericalHessian_entry {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {ω : EuclideanSpace ℝ (Fin 2 × V)}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)))
    (n : WithTop ℕ∞) (p q : Fin 2 × V) :
    ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
      sphericalHessian T v (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) ω := by
  let f : EuclideanSpace ℝ (Fin 2 × V) → V → EuclideanSpace ℝ (Fin 3) :=
    fun z j ↦ sphCoordMap (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) j
  have hf_smooth : ∀ j : V, ContDiffAt ℝ n (fun z ↦ f z j) ω :=
    fun j ↦ (contDiff_sphCoordMap_vertex j).contDiffAt.of_le le_top
  have hcw : ∀ i ℓ : V, ContDiffAt ℝ n (fun z ↦ cotWeight T (f z) i ℓ) ω :=
    fun i ℓ ↦ (contDiffAt_cotWeight_and_grad T hf_smooth hf i ℓ i).1
  have hD : ∀ i j : V, ContDiffAt ℝ n (fun z ↦ diffLaplacian T v (f z) i j) ω := fun i j ↦ by
    have hL : ContDiffAt ℝ n (fun z ↦ cotLaplacian T (f z) i j) ω := by
      by_cases hij : i = j
      · subst hij; simp only [cotLaplacian_apply_diag]
        exact ContDiffAt.sum fun k _ ↦ hcw i k
      · simp only [cotLaplacian_apply_offDiag _ _ hij]
        exact (hcw i j).neg
    simpa only [diffLaplacian_def, Matrix.sub_apply] using contDiffAt_const.sub hL
  have hcomp : ∀ (j : V) (c : Fin 3), ContDiffAt ℝ n (fun z ↦ f z j c) ω :=
    fun j c ↦
      (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp ω
        (hf_smooth j)
  have hP : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphP T v (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ ContDiffAt.sum fun j _ ↦ (hD i j).mul (hcomp j 0)
  have hQ : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphQ T v (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ ContDiffAt.sum fun j _ ↦ (hD i j).mul (hcomp j 1)
  have hR : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphR T v (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ ContDiffAt.sum fun j _ ↦ (hD i j).mul (hcomp j 2)
  have hX : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphX (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ ((Real.contDiff_cos.comp (contDiff_sphAngleEval (0, i))).mul
      (Real.contDiff_sin.comp (contDiff_sphAngleEval (1, i)))).contDiffAt.of_le le_top
  have hY : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphY (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ ((Real.contDiff_sin.comp (contDiff_sphAngleEval (0, i))).mul
      (Real.contDiff_sin.comp (contDiff_sphAngleEval (1, i)))).contDiffAt.of_le le_top
  have hZ : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphZ (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ (Real.contDiff_cos.comp (contDiff_sphAngleEval (1, i))).contDiffAt.of_le le_top
  have hU : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphU (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ ((Real.contDiff_cos.comp (contDiff_sphAngleEval (0, i))).mul
      (Real.contDiff_cos.comp (contDiff_sphAngleEval (1, i)))).contDiffAt.of_le le_top
  have hV : ∀ i : V, ContDiffAt ℝ n (fun z ↦ sphV (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
    fun i ↦ ((Real.contDiff_sin.comp (contDiff_sphAngleEval (0, i))).mul
      (Real.contDiff_cos.comp (contDiff_sphAngleEval (1, i)))).contDiffAt.of_le le_top
  have hJ : ∀ (r : Fin 3 × V) (s : Fin 2 × V),
      ContDiffAt ℝ n (fun z ↦ sphericalJacobian (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) r s) ω := by
    intro ⟨c, i⟩ ⟨β, j⟩
    simp only [sphericalJacobian_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      by_cases hβ : β = 0
      · simp only [hβ, ↓reduceIte]
        fin_cases c
        · exact (((Real.contDiff_sin.comp (contDiff_sphAngleEval (0, j))).mul
            (Real.contDiff_sin.comp (contDiff_sphAngleEval (1, j)))).neg).contDiffAt.of_le le_top
        · exact ((Real.contDiff_cos.comp (contDiff_sphAngleEval (0, j))).mul
            (Real.contDiff_sin.comp (contDiff_sphAngleEval (1, j)))).contDiffAt.of_le le_top
        · exact contDiffAt_const
      · simp only [hβ, ↓reduceIte]
        fin_cases c
        · exact hU j
        · exact hV j
        · exact ((Real.contDiff_sin.comp
            (contDiff_sphAngleEval (1, j))).neg).contDiffAt.of_le le_top
    · simp only [hij, ↓reduceIte]; exact contDiffAt_const
  have hH1 : ContDiffAt ℝ n (fun z ↦
      sphericalHessianH1 T v (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) ω := by
    simp only [sphericalHessianH1_def, Matrix.mul_apply, Matrix.transpose_apply]
    refine ContDiffAt.sum fun r _ ↦ (ContDiffAt.sum fun s _ ↦ ?_).mul (hJ r q)
    refine (hJ s p).mul ?_
    by_cases hsr : s.1 = r.1
    · simpa only [cartesianHessianL1_apply, hsr, ↓reduceIte] using hD s.2 r.2
    · simp only [cartesianHessianL1_apply, hsr, ↓reduceIte]; exact contDiffAt_const
  have hH2 : ContDiffAt ℝ n (fun z ↦
      sphericalHessianH2 T (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) ω := by
    simp only [sphericalHessianH2_def, Matrix.mul_apply, Matrix.transpose_apply]
    refine ContDiffAt.sum fun r _ ↦ (ContDiffAt.sum fun s _ ↦ ?_).mul (hJ r q)
    refine (hJ s p).mul ?_
    simp only [cartesianHessianL2_apply, cartesianL2Block_apply]
    refine ContDiffAt.sum fun ℓ _ ↦ ((hcomp s.2 s.1).sub (hcomp ℓ s.1)).mul ?_
    exact (EuclideanSpace.proj r.1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp ω
      (contDiffAt_cotWeight_and_grad T hf_smooth hf s.2 ℓ r.2).2
  have hK : ContDiffAt ℝ n (fun z ↦
      sphericalHessianK T v (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) ω := by
    simp only [sphericalHessianK_apply]
    by_cases hpq : p.2 = q.2
    · simp only [hpq, ↓reduceIte]
      by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0 <;> simp only [hp0, hq0, ↓reduceIte]
      · exact ((hP q.2).mul (hX q.2)).add ((hQ q.2).mul (hY q.2))
      · exact ((hP q.2).mul (hV q.2)).sub ((hQ q.2).mul (hU q.2))
      · exact ((hP q.2).mul (hV q.2)).sub ((hQ q.2).mul (hU q.2))
      · exact (((hP q.2).mul (hX q.2)).add ((hQ q.2).mul (hY q.2))).add ((hR q.2).mul (hZ q.2))
    · simp only [hpq, ↓reduceIte]; exact contDiffAt_const
  simpa only [sphericalHessian_apply] using (hH1.sub hH2).sub hK

/-- Entrywise $C^1$ matrix families yield continuous linear operator families that are locally
Lipschitz and preserve strict positive coercivity on an open ball around `xStar`. -/
theorem exists_ball_lipschitz_coercive_of_contDiffAt {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι ℝ} {xStar : E} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hSmooth : ∀ p q : ι, ContDiffAt ℝ 1 (fun z ↦ M z p q) xStar)
    (hCoerc : ∀ v : EuclideanSpace ℝ ι,
      μ₀ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (M xStar) v⟫_ℝ) :
    let B : E → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      fun z ↦ (Matrix.toEuclideanLin (M z)).toContinuousLinearMap
    ∃ (r : ℝ) (K : NNReal), 0 < r ∧ LipschitzOnWith K B (Metric.ball xStar r) ∧
      ∀ y ∈ Metric.ball xStar r, ∀ v : EuclideanSpace ℝ ι,
        (μ₀ / 2) * ‖v‖ ^ 2 ≤ ⟪v, B y v⟫_ℝ := by
  intro B
  let L : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    { toFun := fun A ↦ (Matrix.toEuclideanLin A).toContinuousLinearMap
      map_add' := fun A₁ A₂ ↦ by ext v; simp [map_add]
      map_smul' := fun c A ↦ by ext v; simp [map_smul] }
  have hB_eq : B = fun z ↦ L.toContinuousLinearMap (M z) := rfl
  have hM_cd : ContDiffAt ℝ 1 (fun z p q ↦ M z p q) xStar :=
    contDiffAt_pi.mpr fun p ↦ contDiffAt_pi.mpr fun q ↦ hSmooth p q
  have hB_cd : ContDiffAt ℝ 1 B xStar := by
    rw [hB_eq]; exact L.toContinuousLinearMap.contDiff.contDiffAt.comp xStar hM_cd
  obtain ⟨K, t, ht_nhds, hLip⟩ := hB_cd.exists_lipschitzOnWith
  have ht_coerc : {y : E | ‖B y - B xStar‖ ≤ μ₀ / 2} ∈ 𝓝 xStar := by
    have hmem : B ⁻¹' Metric.closedBall (B xStar) (μ₀ / 2) ∈ 𝓝 xStar :=
      hB_cd.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (B xStar) (half_pos hμ₀))
    simpa only [Set.preimage, Metric.mem_closedBall, dist_eq_norm] using hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht_nhds ht_coerc)
  refine ⟨r, K, hr_pos, hLip.mono (hr_sub.trans Set.inter_subset_left), fun y hy v ↦ ?_⟩
  have hdiff : ‖B y - B xStar‖ ≤ μ₀ / 2 := (hr_sub hy).2
  have herr : |⟪v, (B y - B xStar) v⟫_ℝ| ≤ (μ₀ / 2) * ‖v‖ ^ 2 := by
    calc |⟪v, (B y - B xStar) v⟫_ℝ|
        ≤ ‖v‖ * ‖(B y - B xStar) v‖ := abs_real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖B y - B xStar‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ ≤ ‖v‖ * ((μ₀ / 2) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg v))
            (norm_nonneg v)
      _ = (μ₀ / 2) * ‖v‖ ^ 2 := by ring
  have hsub_eq : ⟪v, B y v⟫_ℝ = ⟪v, Matrix.toEuclideanLin (M xStar) v⟫_ℝ +
      ⟪v, (B y - B xStar) v⟫_ℝ := by
    simp only [B, sub_apply, inner_sub_right, LinearMap.coe_toContinuousLinearMap']
    ring
  linarith [hCoerc v, neg_le_of_abs_le herr, hsub_eq]

end HessianRegularity

end Papers.arxiv_2311_18474
