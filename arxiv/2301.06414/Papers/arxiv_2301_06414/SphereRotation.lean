module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06414.SphereGeometry

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Div
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Orthogonal Rotations and Equator Avoidance for Spheres

Isometric actions of orthogonal transformations (`EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin n)`) on spheres and finite sphere collections in $\mathbb{R}^n$,
preservation of tangency, cardinality, positive radii, and $(B, D)$-non-degeneracy, and the
coordinate and equator avoidance lemmas (`exists_linearIsometryEquiv_avoiding_coord`,
`exists_linearIsometryEquiv_avoiding_equator`, `exists_linearIsometryEquiv_avoiding_equator_succ`).

## Main declarations

* **Sphere action**:
  `Papers.arxiv_2301_06414.mapSphere`, `Papers.arxiv_2301_06414.mapSphere_def`,
  `Papers.arxiv_2301_06414.mapSphere_center`, `Papers.arxiv_2301_06414.mapSphere_radius`,
  `Papers.arxiv_2301_06414.mem_mapSphere_iff`,
  `Papers.arxiv_2301_06414.apply_mem_mapSphere_iff`,
  `Papers.arxiv_2301_06414.mapSphere_injective`,
  `Papers.arxiv_2301_06414.mapSphere_symm_mapSphere`,
  `Papers.arxiv_2301_06414.mapSphere_mapSphere_symm`,
  `Papers.arxiv_2301_06414.areTangentAt_mapSphere_iff`,
  `Papers.arxiv_2301_06414.areTangent_mapSphere_iff`.
* **Finset action and preservation of invariants**:
  `Papers.arxiv_2301_06414.mapSphereFinset`, `Papers.arxiv_2301_06414.mapSphereFinset_def`,
  `Papers.arxiv_2301_06414.mem_mapSphereFinset_iff`,
  `Papers.arxiv_2301_06414.mapSphereFinset_eq_image`,
  `Papers.arxiv_2301_06414.card_mapSphereFinset`,
  `Papers.arxiv_2301_06414.card_image_mapSphere`,
  `Papers.arxiv_2301_06414.card_tangentPairs_mapSphereFinset`,
  `Papers.arxiv_2301_06414.card_tangentPairs_image_mapSphere`,
  `Papers.arxiv_2301_06414.pos_radius_mapSphereFinset`,
  `Papers.arxiv_2301_06414.pos_radius_image_mapSphere`,
  `Papers.arxiv_2301_06414.isAlgebraicSubvarietyOfDegree_preimage_linearIsometryEquiv`,
  `Papers.arxiv_2301_06414.IsNonDegenerate.mapSphereFinset`,
  `Papers.arxiv_2301_06414.IsNonDegenerate.image_mapSphere`.
* **Coordinate and equator avoidance**:
  `Papers.arxiv_2301_06414.exists_linearIsometryEquiv_avoiding_coord`,
  `Papers.arxiv_2301_06414.exists_linearIsometryEquiv_avoiding_equator`,
  `Papers.arxiv_2301_06414.exists_linearIsometryEquiv_avoiding_equator_succ`.

## Source correspondence

Formalizes the orthogonal rotation and equator-avoidance preliminaries from Section 2
(`lines 114-130`) of `sphere_tangencies.tex`:
- Action of $O(n)$ on spheres, tangencies, algebraic subvarieties, and $(B, D)$-non-degeneracy:
  `mapSphere`, `mapSphereFinset`,
  `isAlgebraicSubvarietyOfDegree_preimage_linearIsometryEquiv`,
  `IsNonDegenerate.mapSphereFinset`.
- Generic rotation avoiding equatorial tangencies: `exists_linearIsometryEquiv_avoiding_coord`,
  `exists_linearIsometryEquiv_avoiding_equator`, `exists_linearIsometryEquiv_avoiding_equator_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial
open scoped RealInnerProductSpace

/-! ### Orthogonal rotations and equator avoidance -/

section RotationAvoidance

variable {n : ℕ}

/-- Image of a Euclidean sphere under a linear isometry equivalence `U`. -/
def mapSphere (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) : Sphere (EuclideanSpace ℝ (Fin n)) :=
  ⟨U σ.center, σ.radius⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.mapSphere`. -/
theorem mapSphere_def (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) : mapSphere U σ = ⟨U σ.center, σ.radius⟩ := by
  unfold mapSphere; rfl

@[simp, grind =]
theorem mapSphere_center (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) : (mapSphere U σ).center = U σ.center := by
  unfold mapSphere; rfl

@[simp, grind =]
theorem mapSphere_radius (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) : (mapSphere U σ).radius = σ.radius := by
  unfold mapSphere; rfl

@[simp, grind =]
theorem mem_mapSphere_iff (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ mapSphere U σ ↔ U.symm x ∈ σ := by
  simp only [mem_sphere, mapSphere_center, mapSphere_radius]
  rw [← U.symm.isometry.dist_eq, LinearIsometryEquiv.symm_apply_apply]

/-- Applying `U` preserves and reflects sphere membership via `mapSphere U`. -/
theorem apply_mem_mapSphere_iff (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    U x ∈ mapSphere U σ ↔ x ∈ σ := by simp

/-- `mapSphere U` is injective on spheres. -/
theorem mapSphere_injective (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Function.Injective (mapSphere U) := fun _ _ h ↦
  Sphere.ext (U.injective (congrArg Sphere.center h)) (congrArg (fun s ↦ s.radius) h)

@[simp]
theorem mapSphere_symm_mapSphere (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) : mapSphere U.symm (mapSphere U σ) = σ := by
  ext <;> simp

@[simp]
theorem mapSphere_mapSphere_symm (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) : mapSphere U (mapSphere U.symm σ) = σ := by
  ext <;> simp

/-- `mapSphere U` preserves and reflects `AreTangentAt`. -/
@[grind =]
theorem areTangentAt_mapSphere_iff (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    AreTangentAt (mapSphere U σ₁) (mapSphere U σ₂) (U x) ↔ AreTangentAt σ₁ σ₂ x := by
  simp only [areTangentAt_iff, apply_mem_mapSphere_iff, mapSphere_center]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun lam ↦
    and_congr_right fun _ ↦ ?_
  rw [← map_sub, ← map_sub, ← map_smul, U.injective.eq_iff]

/-- `mapSphere U` preserves and reflects `AreTangent`. -/
@[grind =]
theorem areTangent_mapSphere_iff (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} :
    AreTangent (mapSphere U σ₁) (mapSphere U σ₂) ↔ AreTangent σ₁ σ₂ := by
  simp only [areTangent_iff, (mapSphere_injective U).ne_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨U.symm y, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨U x, ?_⟩⟩
  · rwa [← areTangentAt_mapSphere_iff U, LinearIsometryEquiv.apply_symm_apply]
  · rwa [areTangentAt_mapSphere_iff]

/-- The image of a finite sphere collection `𝒞` under `mapSphere U` (without `[DecidableEq]`). -/
noncomputable def mapSphereFinset (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    Finset (Sphere (EuclideanSpace ℝ (Fin n))) := by classical exact 𝒞.image (mapSphere U)

/-- Definitional membership characterization of `mapSphereFinset`. -/
theorem mapSphereFinset_def (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    ∀ τ, τ ∈ mapSphereFinset U 𝒞 ↔ ∃ σ ∈ 𝒞, mapSphere U σ = τ := by
  classical intro τ; simp [mapSphereFinset]

@[simp, grind =]
theorem mem_mapSphereFinset_iff {U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} {τ : Sphere (EuclideanSpace ℝ (Fin n))} :
    τ ∈ mapSphereFinset U 𝒞 ↔ ∃ σ ∈ 𝒞, mapSphere U σ = τ := mapSphereFinset_def U 𝒞 τ

/-- Compatibility with `Finset.image (mapSphere U)` whenever `[DecidableEq]` is in scope. -/
theorem mapSphereFinset_eq_image {_ : DecidableEq (Sphere (EuclideanSpace ℝ (Fin n)))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    mapSphereFinset U 𝒞 = 𝒞.image (mapSphere U) := by ext τ; simp

@[simp]
theorem card_mapSphereFinset (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    (mapSphereFinset U 𝒞).card = 𝒞.card := by
  classical
  rw [mapSphereFinset_eq_image]
  exact Finset.card_image_of_injective 𝒞 (mapSphere_injective U)

@[simp]
theorem card_image_mapSphere {_ : DecidableEq (Sphere (EuclideanSpace ℝ (Fin n)))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    (𝒞.image (mapSphere U)).card = 𝒞.card :=
  Finset.card_image_of_injective 𝒞 (mapSphere_injective U)

@[simp]
theorem card_tangentPairs_mapSphereFinset
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    (tangentPairs (mapSphereFinset U 𝒞)).card = (tangentPairs 𝒞).card := by
  classical
  refine Finset.card_bij (fun p _ ↦ (mapSphere U p.1, mapSphere U p.2)) ?_ ?_ ?_ |>.symm
  · intro ⟨σ₁, σ₂⟩ hp
    rw [mem_tangentPairs_iff] at hp ⊢
    exact ⟨mem_mapSphereFinset_iff.mpr ⟨σ₁, hp.1, rfl⟩,
      mem_mapSphereFinset_iff.mpr ⟨σ₂, hp.2.1, rfl⟩, (areTangent_mapSphere_iff U).mpr hp.2.2⟩
  · intro ⟨σ₁, σ₂⟩ _ ⟨τ₁, τ₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mapSphere_injective U h.1) (mapSphere_injective U h.2)
  · intro ⟨τ₁, τ₂⟩ hτ
    rw [mem_tangentPairs_iff] at hτ
    obtain ⟨σ₁, hσ₁, rfl⟩ := mem_mapSphereFinset_iff.mp hτ.1
    obtain ⟨σ₂, hσ₂, rfl⟩ := mem_mapSphereFinset_iff.mp hτ.2.1
    exact ⟨(σ₁, σ₂),
      mem_tangentPairs_iff.mpr ⟨hσ₁, hσ₂, (areTangent_mapSphere_iff U).mp hτ.2.2⟩, rfl⟩

@[simp]
theorem card_tangentPairs_image_mapSphere {_ : DecidableEq (Sphere (EuclideanSpace ℝ (Fin n)))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    (tangentPairs (𝒞.image (mapSphere U))).card = (tangentPairs 𝒞).card := by
  rw [← mapSphereFinset_eq_image, card_tangentPairs_mapSphereFinset]

/-- Mapping `𝒞` by `mapSphereFinset U` preserves positive radii. -/
theorem pos_radius_mapSphereFinset
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) :
    ∀ τ ∈ mapSphereFinset U 𝒞, 0 < τ.radius := by
  intro τ hτ; obtain ⟨σ, hσ, rfl⟩ := mem_mapSphereFinset_iff.mp hτ; exact hpos σ hσ

/-- Mapping `𝒞` by `Finset.image (mapSphere U)` preserves positive radii. -/
theorem pos_radius_image_mapSphere {_ : DecidableEq (Sphere (EuclideanSpace ℝ (Fin n)))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) :
    ∀ τ ∈ 𝒞.image (mapSphere U), 0 < τ.radius := by
  rw [← mapSphereFinset_eq_image]; exact pos_radius_mapSphereFinset U hpos

private noncomputable def linearIsomPoly
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun j ↦ ∑ l : Fin n, C ((U (EuclideanSpace.single l 1)) j) * X l

private lemma eval_aeval_eq {σ τ : Type*} (x : τ → ℝ) (g : σ → MvPolynomial τ ℝ)
    (p : MvPolynomial σ ℝ) : eval x (aeval g p) = eval (fun i ↦ eval x (g i)) p := by
  simpa only [aeval_eq_bind₁, aeval_eq_eval] using aeval_bind₁ x g p

private lemma eval_linearIsomPoly (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    eval (fun l ↦ x l) (linearIsomPoly U j) = (U x) j := by
  have hx : x = ∑ l : Fin n, x l • EuclideanSpace.single l (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hsum : U (∑ l : Fin n, x l • EuclideanSpace.single l (1 : ℝ)) =
      ∑ l : Fin n, x l • U (EuclideanSpace.single l (1 : ℝ)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ U.map_smul _ _
  calc eval (fun l ↦ x l) (linearIsomPoly U j)
      = ∑ l : Fin n, (U (EuclideanSpace.single l 1)) j * x l := by simp [linearIsomPoly]
    _ = (∑ l : Fin n, x l • U (EuclideanSpace.single l 1)) j := by simp [mul_comm]
    _ = (U (∑ l : Fin n, x l • EuclideanSpace.single l (1 : ℝ))) j := by rw [hsum]
    _ = (U x) j := by rw [← hx]

private lemma totalDegree_aeval_linearIsomPoly_le
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    (aeval (linearIsomPoly U) p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hdeg : ∀ l : Fin n, (linearIsomPoly U l).totalDegree ≤ 1 := fun l ↦
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ by
      refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add, totalDegree_X])
  refine (Finset.sum_le_sum fun l _ ↦
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hdeg l))).trans ?_
  simpa [Finsupp.sum] using le_totalDegree hs

private lemma aeval_linearIsomPoly_ne_zero
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) : aeval (linearIsomPoly U) p ≠ 0 := by
  intro h0; apply hp; apply MvPolynomial.funext; intro y
  let x : EuclideanSpace ℝ (Fin n) := U.symm (WithLp.toLp 2 y)
  have hev : eval (fun l ↦ x l) (aeval (linearIsomPoly U) p) = 0 := by rw [h0, map_zero]
  rw [eval_aeval_eq] at hev
  have hUx : (fun j ↦ eval (fun l ↦ x l) (linearIsomPoly U j)) = y := by
    funext j; rw [eval_linearIsomPoly U x j]; simp [x]
  rw [hUx] at hev; simpa using hev

/-- Pulling back a proper algebraic subvariety `Γ ⊂ mapSphere U σ` along `U` preserves
`IsAlgebraicSubvarietyOfDegree`. -/
theorem isAlgebraicSubvarietyOfDegree_preimage_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} {d : ℝ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsAlgebraicSubvarietyOfDegree (mapSphere U σ) d Γ) :
    IsAlgebraicSubvarietyOfDegree σ d (U ⁻¹' Γ) := by
  rcases isAlgebraicSubvarietyOfDegree_iff.mp hΓ with ⟨hsub, k, f, hf_nz, hdeg, hloc⟩
  rw [isAlgebraicSubvarietyOfDegree_iff]
  refine ⟨⟨fun x hx ↦ (apply_mem_mapSphere_iff U).mp (hsub.1 hx), fun hsub' ↦ hsub.2 fun x hx ↦ ?_⟩,
      k, fun i ↦ aeval (linearIsomPoly U) (f i),
      fun i ↦ aeval_linearIsomPoly_ne_zero U (hf_nz i), ?_, ?_⟩
  · have hx_in_pre : U.symm x ∈ U ⁻¹' Γ := hsub' ((mem_mapSphere_iff U).mp hx)
    simpa only [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply] using hx_in_pre
  · have hle : ∏ i, max 1 (aeval (linearIsomPoly U) (f i)).totalDegree ≤
        ∏ i, max 1 (f i).totalDegree :=
      Finset.prod_le_prod fun i _ ↦
        max_le_max le_rfl (totalDegree_aeval_linearIsomPoly_le U (f i))
    exact le_trans (by exact_mod_cast hle) hdeg
  · ext x
    rw [Set.mem_preimage, Set.mem_preimage, TauCeti.mem_affineZeroLocus]
    have hUx : U x ∈ Γ ↔ ∀ i, eval (fun j ↦ (U x) j) (f i) = 0 := by
      rw [← hloc, Set.mem_preimage, TauCeti.mem_affineZeroLocus]
    rw [hUx]; refine forall_congr' fun i ↦ ?_
    rw [eval_aeval_eq, funext (eval_linearIsomPoly U x)]

/-- Mapping `𝒞` by `mapSphereFinset U` preserves `(B, D)`-non-degeneracy. -/
theorem IsNonDegenerate.mapSphereFinset
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} {B D : ℝ}
    (hnd : IsNonDegenerate 𝒞 B D) :
    IsNonDegenerate (Papers.arxiv_2301_06414.mapSphereFinset U 𝒞) B D := by
  rw [isNonDegenerate_iff, noThreeMutuallyTangent_iff] at hnd ⊢
  refine ⟨?_, ?_⟩
  · intro τ₁ h₁ τ₂ h₂ τ₃ h₃ y h₁₂ h₁₃ h₂₃ ⟨ht₁₂, ht₁₃, ht₂₃⟩
    obtain ⟨σ₁, hσ₁, rfl⟩ := mem_mapSphereFinset_iff.mp h₁
    obtain ⟨σ₂, hσ₂, rfl⟩ := mem_mapSphereFinset_iff.mp h₂
    obtain ⟨σ₃, hσ₃, rfl⟩ := mem_mapSphereFinset_iff.mp h₃
    have hy' : y = U (U.symm y) := (U.apply_symm_apply y).symm
    rw [hy', areTangentAt_mapSphere_iff] at ht₁₂ ht₁₃ ht₂₃
    exact hnd.1 σ₁ hσ₁ σ₂ hσ₂ σ₃ hσ₃ (U.symm y)
      (fun h ↦ h₁₂ (congrArg (mapSphere U) h)) (fun h ↦ h₁₃ (congrArg (mapSphere U) h))
      (fun h ↦ h₂₃ (congrArg (mapSphere U) h)) ⟨ht₁₂, ht₁₃, ht₂₃⟩
  · intro τ hτ Γ hΓ
    obtain ⟨σ, hσ, rfl⟩ := mem_mapSphereFinset_iff.mp hτ
    have hΓ' := isAlgebraicSubvarietyOfDegree_preimage_linearIsometryEquiv U hΓ
    have hcard : ({x ∈ Γ | ∃ τ' ∈ Papers.arxiv_2301_06414.mapSphereFinset U 𝒞,
          τ' ≠ mapSphere U σ ∧ AreTangentAt (mapSphere U σ) τ' x}.ncard : ℝ) =
        ({y ∈ U ⁻¹' Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' y}.ncard : ℝ) := by
      congr 1
      refine Set.ncard_congr (fun x _ ↦ U.symm x) ?_ (fun _ _ _ _ hxy ↦ U.symm.injective hxy) ?_
      · rintro x ⟨hxΓ, τ', hτ', hne, htan⟩
        obtain ⟨σ', hσ', rfl⟩ := mem_mapSphereFinset_iff.mp hτ'
        refine ⟨by simpa using hxΓ, σ', hσ', fun h ↦ hne (congrArg (mapSphere U) h), ?_⟩
        rwa [← areTangentAt_mapSphere_iff U, LinearIsometryEquiv.apply_symm_apply]
      · rintro y ⟨hyΓ, σ', hσ', hne, htan⟩
        exact ⟨U y, ⟨by simpa using hyΓ, mapSphere U σ',
          mem_mapSphereFinset_iff.mpr ⟨σ', hσ', rfl⟩,
          (mapSphere_injective U).ne hne, (areTangentAt_mapSphere_iff U).mpr htan⟩,
          U.symm_apply_apply y⟩
    rw [hcard]; exact hnd.2 σ hσ (U ⁻¹' Γ) hΓ'

/-- Mapping `𝒞` by `Finset.image (mapSphere U)` preserves `(B, D)`-non-degeneracy. -/
theorem IsNonDegenerate.image_mapSphere {_ : DecidableEq (Sphere (EuclideanSpace ℝ (Fin n)))}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} {B D : ℝ}
    (hnd : IsNonDegenerate 𝒞 B D) : IsNonDegenerate (𝒞.image (mapSphere U)) B D := by
  rw [← mapSphereFinset_eq_image]; exact hnd.mapSphereFinset U

private lemma exists_moment_curve_not_orthogonal (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ v ∈ S, v ≠ 0) : ∃ t : ℝ, ∀ v ∈ S, ∑ j : Fin n, v j * t ^ (j : ℕ) ≠ 0 := by
  let poly : EuclideanSpace ℝ (Fin n) → Polynomial ℝ :=
    fun v ↦ ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hpoly_nz : ∀ v ∈ S, poly v ≠ 0 := fun v hv h0 ↦ hS v hv <| by
    ext j
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (j : ℕ)) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single j] at hc
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro l _ hlj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        ite_eq_right_iff]
      exact fun h ↦ (hlj (Fin.ext h.symm)).elim
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  let P : Polynomial ℝ := ∏ v ∈ S, poly v
  have hP_nz : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hpoly_nz
  obtain ⟨t, ht⟩ : ∃ t : ℝ, P.eval t ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_nz (Polynomial.eq_zero_of_infinite_isRoot P (Set.infinite_univ.mono fun t _ ↦ hall t))
  refine ⟨t, fun v hv ↦ ?_⟩
  rw [Polynomial.eval_prod] at ht
  simpa [poly, Polynomial.eval_finsetSum] using Finset.prod_ne_zero_iff.mp ht v hv

private lemma exists_unit_vector_not_orthogonal_finset (hn : 1 ≤ n)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ∀ v ∈ S, ⟪v, u⟫ ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_moment_curve_not_orthogonal S hS
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ t ^ (j : ℕ)
  have hw0 : w ⟨0, hn⟩ = 1 := by simp [w]
  have hw_nz : w ≠ 0 := fun h0 ↦
    one_ne_zero (hw0 ▸ congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h0)
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_nz)],
    fun v hv ↦ ?_⟩
  rw [real_inner_smul_right]
  refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_nz)) ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simpa [w, mul_comm] using ht v hv

private lemma exists_linearIsometryEquiv_coord_eq_inner (k : Fin n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ z : EuclideanSpace ℝ (Fin n), (U z) k = ⟪z, u⟫ := by
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  have hek : ek ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [ek]
  have hu' : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [hu]
  obtain ⟨V, hV⟩ := MulAction.exists_smul_eq (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin n)) (⟨ek, hek⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ⟨u, hu'⟩
  have hVek : V ek = u := by
    simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hV
  refine ⟨V.symm, fun z ↦ ?_⟩
  calc (V.symm z) k = ⟪V.symm z, ek⟫ := by rw [EuclideanSpace.inner_single_right]; simp
    _ = ⟪V.symm z, V.symm (V ek)⟫ := by rw [LinearIsometryEquiv.symm_apply_apply]
    _ = ⟪z, V ek⟫ := V.symm.inner_map_map z (V ek)
    _ = ⟪z, u⟫ := by rw [hVek]

/-- **Coordinate avoidance lemma**: for any `k : Fin n` and any finite collection `𝒞` of
positive-radius spheres in `ℝⁿ` (`1 ≤ n`), there exists a linear isometry equivalence `U` such
that no tangency point between distinct spheres of `𝒞` shares the `k`-th coordinate with either
center after applying `U`. -/
theorem exists_linearIsometryEquiv_avoiding_coord (hn : 1 ≤ n) (k : Fin n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
        (U x) k ≠ (U σ₁.center) k ∧ (U x) k ≠ (U σ₂.center) k := by
  classical
  let pt : Sphere (EuclideanSpace ℝ (Fin n)) × Sphere (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) := fun p ↦
    if h : AreTangent p.1 p.2 then Classical.choose (areTangent_iff.mp h).2 else 0
  have hpt_spec : ∀ {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))},
      (h : AreTangent σ₁ σ₂) → AreTangentAt σ₁ σ₂ (pt (σ₁, σ₂)) := by
    intro σ₁ σ₂ h; dsimp only [pt]; split_ifs
    exact Classical.choose_spec (areTangent_iff.mp h).2
  let S : Finset (EuclideanSpace ℝ (Fin n)) := (tangentPairs 𝒞).image fun p ↦ pt p - p.1.center
  have hS_nz : ∀ v ∈ S, v ≠ 0 := by
    intro v hv; obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_tangentPairs_iff] at hp
    have hx := (areTangentAt_iff.mp (hpt_spec hp.2.2)).1
    rw [sub_ne_zero]; intro heq
    rw [heq, mem_sphere, dist_self] at hx; linarith [hpos σ₁ hp.1]
  obtain ⟨u, hu_norm, hu_nz⟩ := exists_unit_vector_not_orthogonal_finset hn S hS_nz
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_coord_eq_inner k hu_norm
  refine ⟨U, fun σ₁ hσ₁ σ₂ hσ₂ hne x htan ↦ ?_⟩
  have htan12 : AreTangent σ₁ σ₂ := areTangent_iff.mpr ⟨hne, x, htan⟩
  have hp : (σ₁, σ₂) ∈ tangentPairs 𝒞 := mem_tangentPairs_iff.mpr ⟨hσ₁, hσ₂, htan12⟩
  have htan' := areTangentAt_iff.mp htan
  have hpt_eq : x = pt (σ₁, σ₂) :=
    (hpt_spec htan12).eq_of_mem_inter hne (hpos σ₁ hσ₁) (hpos σ₂ hσ₂) htan'.1 htan'.2.1
  have hvS : x - σ₁.center ∈ S := Finset.mem_image.mpr ⟨(σ₁, σ₂), hp, by rw [hpt_eq]⟩
  have hcoord1 : (U x) k - (U σ₁.center) k ≠ 0 := by
    rw [show (U x) k - (U σ₁.center) k = ⟪x - σ₁.center, u⟫ by
      rw [← PiLp.sub_apply, ← map_sub, hU]]
    exact hu_nz _ hvS
  refine ⟨sub_ne_zero.mp hcoord1, ?_⟩
  rcases htan' with ⟨_, _, lam, hlam, hdiff⟩
  have hcoord2 : (U x) k - (U σ₂.center) k = lam * ((U x) k - (U σ₁.center) k) := by
    calc (U x) k - (U σ₂.center) k = (U (x - σ₂.center)) k := by rw [map_sub, PiLp.sub_apply]
      _ = (U (lam • (x - σ₁.center))) k := by rw [hdiff]
      _ = lam * ((U x) k - (U σ₁.center) k) := by
          rw [map_smul, PiLp.smul_apply, smul_eq_mul, map_sub, PiLp.sub_apply]
  exact sub_ne_zero.mp (hcoord2 ▸ mul_ne_zero hlam hcoord1)

/-- **Rotation avoidance lemma**: for any finite collection `𝒞` of positive-radius spheres in `ℝⁿ`
(`2 ≤ n`), there exists a linear isometry equivalence `U` such that no tangency point between
distinct spheres of `𝒞` shares the last coordinate `⟨n - 1, _⟩` with either sphere's center. -/
theorem exists_linearIsometryEquiv_avoiding_equator (hn : 2 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
        (U x) ⟨n - 1, by omega⟩ ≠ (U σ₁.center) ⟨n - 1, by omega⟩ ∧
        (U x) ⟨n - 1, by omega⟩ ≠ (U σ₂.center) ⟨n - 1, by omega⟩ :=
  exists_linearIsometryEquiv_avoiding_coord (by omega) ⟨n - 1, by omega⟩ 𝒞 hpos

/-- Successor-dimension specialization of `exists_linearIsometryEquiv_avoiding_equator` written
directly at `Fin.last m` for `1 ≤ m`. -/
theorem exists_linearIsometryEquiv_avoiding_equator_succ {m : ℕ} (hm : 1 ≤ m)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin (m + 1))))) (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
        (U x) (Fin.last m) ≠ (U σ₁.center) (Fin.last m) ∧
        (U x) (Fin.last m) ≠ (U σ₂.center) (Fin.last m) :=
  exists_linearIsometryEquiv_avoiding_coord (by omega) (Fin.last m) 𝒞 hpos

end RotationAvoidance

end Papers.arxiv_2301_06414

end
