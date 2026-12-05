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

public import Papers.arxiv_2302_09139.EscapeGeometry

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Implicit-Equality Reductions and Polyhedral Nearest-Point Optimality

Implicit-equality orthonormal affine-isometry reductions, polyhedral nearest-point optimality
characterizations, and
codimension-$1$ superface escape reduction from Section 1 of Marc Stromberg,
*A Class of Algorithms for Quadratic Minimization* (`arXiv:2302.09139v1`, lines 191–260).

## Main declarations

- `euclideanZeroExtend`, `euclideanTruncate`, `implicitEqEmbed`, `implicitEqProj`,
  `range_implicitEqEmbed_eq`, `implicitEqEmbed_implicitEqProj_of_mem`,
  `image_implicitEqProj_polyhedron`, `isNearestPoint_implicitEqEmbed_iff`,
  `map_affineHullProj_of_affineIsometry`, `isEscapeAlong_implicitEqEmbed_iff`.
- `isNearestPoint_iff_forall_isNonemptyFace_no_escape`, `isNearestPoint_iff_no_escape`,
  `isNearestPoint_iff_isVisibleFrom_and_no_escape`,
  `isNearestPoint_of_isVisibleFrom_of_forall_properFace`.
- `faceCodim`, `codimSuperfacesIn`, `codimSuperfaces`,
  `codimSuperfacesIn_subset_codimSuperfaces`, `exists_escape_self_or_codimOneIn_of_escape`,
  `exists_escape_self_or_codimOne_of_escape`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- Implicit-equality reduction (lines 191–194): `euclideanZeroExtend`, `euclideanTruncate`,
  `implicitEqEmbed`, `implicitEqProj`, `image_implicitEqProj_polyhedron`,
  `isNearestPoint_implicitEqEmbed_iff`, `isEscapeAlong_implicitEqEmbed_iff`.
- `\label{th:qm1p1}` (lines 197–200): `isNearestPoint_iff_isVisibleFrom_and_no_escape`.
- `\label{cl:clmp1}` (lines 210–213): `isNearestPoint_of_isVisibleFrom_of_forall_properFace`.
- `\label{th:qm1p11}` (lines 230–233): `isNearestPoint_iff_no_escape`,
  `isNearestPoint_iff_forall_isNonemptyFace_no_escape`.
- `\label{th:qm1p12}` (lines 239–260): `faceCodim`, `codimSuperfacesIn`, `codimSuperfaces`,
  `exists_escape_self_or_codimOneIn_of_escape`, `exists_escape_self_or_codimOne_of_escape`.
-/

public section

namespace Papers.arxiv_2302_09139

open Convex Set Filter Topology

/-! ### Implicit-equality orthonormal affine-isometry reduction -/

section ImplicitEqualityReduction

variable {n m : ℕ} (hnm : n ≤ m) (ξ₀ : EuclideanSpace ℝ (Fin m))
  (Λ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))

/-- Zero-padding linear isometry $\iota_{n, m} : \mathbb{R}^n \to \mathbb{R}^m$ (`hnm : n ≤ m`). -/
noncomputable def euclideanZeroExtend :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearMap :=
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin m ↦ if hi : i.1 < n then y ⟨i.1, hi⟩ else 0
      map_add' := fun _ _ ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  norm_map' := fun y ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ i : Fin m, ‖if hi : i.1 < n then y ⟨i.1, hi⟩ else (0 : ℝ)‖ ^ 2) =
      ∑ j : Fin n, ‖y j‖ ^ 2
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hnm)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hnm h)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.castLE, j.2]
    · intro i _ hi
      have hnot : ¬ i.1 < n := fun hlt ↦
        hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
      simp [hnot]

theorem euclideanZeroExtend_def (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    euclideanZeroExtend hnm y i = if hi : i.1 < n then y ⟨i.1, hi⟩ else 0 := by rfl

@[simp, grind =] theorem euclideanZeroExtend_apply_castLE (y : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : euclideanZeroExtend hnm y (Fin.castLE hnm j) = y j := by
  simp [euclideanZeroExtend_def, j.2]

/-- Coordinate truncation projection $\pi_{m, n}$ from $\mathbb{R}^m$ to $\mathbb{R}^n$. -/
noncomputable def euclideanTruncate :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun j : Fin n ↦ x (Fin.castLE hnm j)
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl

theorem euclideanTruncate_def (x : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    euclideanTruncate hnm x j = x (Fin.castLE hnm j) := by rfl
@[simp, grind =] theorem euclideanTruncate_apply (x : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    euclideanTruncate hnm x j = x (Fin.castLE hnm j) := by rfl
@[simp, grind =] theorem euclideanTruncate_comp_zeroExtend (y : EuclideanSpace ℝ (Fin n)) :
    euclideanTruncate hnm (euclideanZeroExtend hnm y) = y := by ext j; simp

/-- Orthonormal affine isometric embedding $I = \tau_{\xi_0} \circ \Lambda \circ \iota_{n, m}$. -/
noncomputable def implicitEqEmbed :
    EuclideanSpace ℝ (Fin n) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (AffineIsometryEquiv.vaddConst ℝ ξ₀).toAffineIsometry.comp
    (Λ.toLinearIsometry.comp (euclideanZeroExtend hnm)).toAffineIsometry

theorem implicitEqEmbed_def (y : EuclideanSpace ℝ (Fin n)) :
    implicitEqEmbed hnm ξ₀ Λ y = Λ (euclideanZeroExtend hnm y) + ξ₀ := by rfl
@[simp, grind =] theorem implicitEqEmbed_apply (y : EuclideanSpace ℝ (Fin n)) :
    implicitEqEmbed hnm ξ₀ Λ y = Λ (euclideanZeroExtend hnm y) + ξ₀ := by rfl

/-- Left-inverse affine projection $P = \pi_{m, n} \circ \Lambda^* \circ \tau_{-\xi_0}$. -/
noncomputable def implicitEqProj :
    EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((euclideanTruncate hnm).comp Λ.symm.toLinearMap).toAffineMap.comp
    (AffineIsometryEquiv.vaddConst ℝ (-ξ₀)).toAffineMap

theorem implicitEqProj_def (x : EuclideanSpace ℝ (Fin m)) :
    implicitEqProj hnm ξ₀ Λ x = euclideanTruncate hnm (Λ.symm (x - ξ₀)) := by
  simp [implicitEqProj, sub_eq_add_neg]
@[simp, grind =] theorem implicitEqProj_apply (x : EuclideanSpace ℝ (Fin m)) :
    implicitEqProj hnm ξ₀ Λ x = euclideanTruncate hnm (Λ.symm (x - ξ₀)) :=
  implicitEqProj_def hnm ξ₀ Λ x
@[grind =] theorem implicitEqProj_implicitEqEmbed (y : EuclideanSpace ℝ (Fin n)) :
    implicitEqProj hnm ξ₀ Λ (implicitEqEmbed hnm ξ₀ Λ y) = y := by
  simp [implicitEqProj_apply, implicitEqEmbed_apply]

/-- Range of `implicitEqEmbed` equals `AffineSubspace.mk' ξ₀ K` when `Λ` carries the zero-extended
subspace onto `K`. -/
theorem range_implicitEqEmbed_eq {K : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ x, x ∈ K ↔ ∀ i : Fin m, ¬ i.1 < n → Λ.symm x i = 0) :
    Set.range (implicitEqEmbed hnm ξ₀ Λ) = (AffineSubspace.mk' ξ₀ K : Set _) := by
  ext x
  simp only [Set.mem_range, implicitEqEmbed_apply, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, hΛ]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩ i hi
    rw [add_sub_cancel_right, Λ.symm_apply_apply, euclideanZeroExtend_def]; simp [hi]
  · refine ⟨euclideanTruncate hnm (Λ.symm (x - ξ₀)), ?_⟩
    have hzero : euclideanZeroExtend hnm (euclideanTruncate hnm (Λ.symm (x - ξ₀))) =
        Λ.symm (x - ξ₀) := by
      ext i; rw [euclideanZeroExtend_def]; split_ifs with hi
      · rfl
      · exact (hx i hi).symm
    rw [hzero, Λ.apply_symm_apply, sub_add_cancel]

/-- On `AffineSubspace.mk' ξ₀ K`, `implicitEqEmbed ∘ implicitEqProj = id`. -/
theorem implicitEqEmbed_implicitEqProj_of_mem {K : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ x, x ∈ K ↔ ∀ i : Fin m, ¬ i.1 < n → Λ.symm x i = 0)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ AffineSubspace.mk' ξ₀ K) :
    implicitEqEmbed hnm ξ₀ Λ (implicitEqProj hnm ξ₀ Λ x) = x := by
  have hmem : x ∈ Set.range (implicitEqEmbed hnm ξ₀ Λ) := by
    rw [range_implicitEqEmbed_eq hnm ξ₀ Λ hΛ]; exact hx
  obtain ⟨y, rfl⟩ := hmem; rw [implicitEqProj_implicitEqEmbed]

/-- Image of an equality-constrained polyhedron in `EuclideanSpace ℝ (Fin m)` under `implicitEqProj`
equals the reduced inequality polyhedron in `EuclideanSpace ℝ (Fin n)`. -/
theorem image_implicitEqProj_polyhedron {k r : ℕ}
    (aHat : Fin k → EuclideanSpace ℝ (Fin m)) (bHat : Fin k → ℝ)
    (aTilde : Matrix (Fin r) (Fin m) ℝ) (bTilde : Fin r → ℝ)
    (hξ₀ : aTilde.mulVec (WithLp.ofLp ξ₀) = bTilde)
    (hΛ : ∀ v : EuclideanSpace ℝ (Fin m),
      aTilde.mulVec (WithLp.ofLp v) = 0 ↔ ∀ i : Fin m, ¬ i.1 < n → Λ.symm v i = 0) :
    implicitEqProj hnm ξ₀ Λ ''
        {x : EuclideanSpace ℝ (Fin m) |
          (∀ i, inner ℝ (aHat i) x ≤ bHat i) ∧ aTilde.mulVec (WithLp.ofLp x) = bTilde} =
      {y : EuclideanSpace ℝ (Fin n) |
        ∀ i, inner ℝ (euclideanTruncate hnm (Λ.symm (aHat i))) y ≤
          bHat i - inner ℝ (aHat i) ξ₀} := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.ker (Matrix.toEuclideanLin aTilde)
  have hK_iff (v : EuclideanSpace ℝ (Fin m)) :
      v ∈ K ↔ ∀ i : Fin m, ¬ i.1 < n → Λ.symm v i = 0 := by
    rw [LinearMap.mem_ker, ← hΛ]
    exact ⟨fun h ↦ funext fun j ↦ congrArg (fun z : EuclideanSpace ℝ (Fin r) ↦ z j) h,
      fun h ↦ by ext j; exact congrFun h j⟩
  have hinner_eq (a : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
      inner ℝ a (Λ (euclideanZeroExtend hnm y)) =
        inner ℝ (euclideanTruncate hnm (Λ.symm a)) y := by
    rw [← Λ.symm.inner_map_map, Λ.symm_apply_apply]
    simp only [PiLp.inner_apply, real_inner_eq_re_inner, RCLike.re_to_real]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hnm)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hnm h)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [euclideanZeroExtend_apply_castLE, euclideanTruncate_apply]
    · intro i _ hi
      have hnot : ¬ i.1 < n := fun hlt ↦
        hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
      simp [euclideanZeroExtend_def, hnot]
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hle, heq⟩, rfl⟩ i
    have hxK : x ∈ AffineSubspace.mk' ξ₀ K := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, hK_iff, ← hΛ (x - ξ₀)]
      change aTilde.mulVec (WithLp.ofLp x - WithLp.ofLp ξ₀) = 0
      rw [Matrix.mulVec_sub, heq, hξ₀, sub_self]
    have hi := hle i
    rw [← implicitEqEmbed_implicitEqProj_of_mem hnm ξ₀ Λ hK_iff hxK, implicitEqEmbed_apply,
      inner_add_right, hinner_eq] at hi; linarith
  · intro hy
    refine ⟨implicitEqEmbed hnm ξ₀ Λ y, ⟨fun i ↦ ?_, ?_⟩, implicitEqProj_implicitEqEmbed ..⟩
    · rw [implicitEqEmbed_apply, inner_add_right, hinner_eq]; linarith [hy i]
    · have hv0 : aTilde.mulVec (WithLp.ofLp (Λ (euclideanZeroExtend hnm y))) = 0 := by
        rw [hΛ]; intro i hi; rw [Λ.symm_apply_apply, euclideanZeroExtend_def]; simp [hi]
      rw [implicitEqEmbed_apply]
      change aTilde.mulVec (WithLp.ofLp (Λ (euclideanZeroExtend hnm y)) + WithLp.ofLp ξ₀) = bTilde
      rw [Matrix.mulVec_add, hv0, hξ₀, zero_add]

/-- `implicitEqEmbed` preserves nearest points on subsets of `EuclideanSpace ℝ (Fin n)`. -/
theorem isNearestPoint_implicitEqEmbed_iff
    (Q : Set (EuclideanSpace ℝ (Fin n))) (p e : EuclideanSpace ℝ (Fin n)) :
    IsNearestPoint (implicitEqEmbed hnm ξ₀ Λ '' Q)
        (implicitEqEmbed hnm ξ₀ Λ p) (implicitEqEmbed hnm ξ₀ Λ e) ↔ IsNearestPoint Q p e := by
  set I := implicitEqEmbed hnm ξ₀ Λ
  simp only [isNearestPoint_iff, Set.mem_image, I.injective.eq_iff, exists_eq_right]
  exact and_congr_right fun _ ↦
    ⟨fun h y hy ↦ by simpa [← dist_eq_norm, I.dist_map] using h (I y) ⟨y, hy, rfl⟩,
     fun h y ⟨z, hz, hzy⟩ ↦ hzy ▸ by simpa [← dist_eq_norm, I.dist_map] using h z hz⟩

omit hnm ξ₀ Λ in
/-- Any affine isometry preserves `affineHullProj` on nonempty subsets. -/
theorem map_affineHullProj_of_affineIsometry {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (I : E₁ →ᵃⁱ[ℝ] E₂) {X : Set E₁} (hX : X.Nonempty) (p : E₁) :
    affineHullProj (I '' X) (I p) = I (affineHullProj X p) := by
  have hspan_eq : (affineSpan ℝ (I '' X) : Set E₂) = I '' (affineSpan ℝ X : Set E₁) := by
    simpa [AffineSubspace.coe_map] using congrArg
      (fun s : AffineSubspace ℝ E₂ ↦ (s : Set E₂)) (AffineSubspace.map_span I.toAffineMap X).symm
  rw [eq_affineHullProj_iff (hX.image I)]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · change I (affineHullProj X p) ∈ (affineSpan ℝ (I '' X) : Set E₂)
    rw [hspan_eq]; exact ⟨affineHullProj X p, affineHullProj_mem_affineSpan hX p, rfl⟩
  · have hy' : y ∈ I '' (affineSpan ℝ X : Set E₁) := by rw [← hspan_eq]; exact hy
    obtain ⟨z, hz, rfl⟩ := hy'
    have h1 : I p - I (affineHullProj X p) = I.linearIsometry (p - affineHullProj X p) := by
      simpa [vsub_eq_sub] using (I.map_vsub p (affineHullProj X p)).symm
    have h2 : I z - I (affineHullProj X p) = I.linearIsometry (z - affineHullProj X p) := by
      simpa [vsub_eq_sub] using (I.map_vsub z (affineHullProj X p)).symm
    rw [h1, h2, I.linearIsometry.inner_map_map, inner_sub_affineHullProj_eq_zero hX p hz]

/-- `implicitEqEmbed` preserves escapes `IsEscapeAlong` on subsets of `EuclideanSpace ℝ (Fin n)`. -/
theorem isEscapeAlong_implicitEqEmbed_iff
    (Q F : Set (EuclideanSpace ℝ (Fin n))) (e p e' : EuclideanSpace ℝ (Fin n)) :
    IsEscapeAlong (implicitEqEmbed hnm ξ₀ Λ '' Q) (implicitEqEmbed hnm ξ₀ Λ '' F)
        (implicitEqEmbed hnm ξ₀ Λ e) (implicitEqEmbed hnm ξ₀ Λ p)
        (implicitEqEmbed hnm ξ₀ Λ e') ↔ IsEscapeAlong Q F e p e' := by
  set I := implicitEqEmbed hnm ξ₀ Λ
  have hpoint_eq (hF : F.Nonempty) (t : ℝ) :
      I e + t • (affineHullProj (I '' F) (I p) - I e) = I (e + t • (affineHullProj F p - e)) := by
    rw [map_affineHullProj_of_affineIsometry I hF p]
    have hsub : I (affineHullProj F p) - I e = I.linearIsometry (affineHullProj F p - e) := by
      simpa [vsub_eq_sub] using (I.map_vsub (affineHullProj F p) e).symm
    have hadd : I (e + t • (affineHullProj F p - e)) =
        I.linearIsometry (t • (affineHullProj F p - e)) + I e := by
      simpa [vadd_eq_add, add_comm] using I.map_vadd e (t • (affineHullProj F p - e))
    rw [hsub, hadd, map_smul, add_comm]
  simp only [isEscapeAlong_iff, Set.image_nonempty, ne_eq, I.injective.eq_iff]
  refine and_congr_right fun hF ↦ and_congr_right fun _ ↦ exists_congr fun t₀ ↦
    and_congr_right fun _ ↦ ?_
  have hset : {t ∈ Ioc (0 : ℝ) 1 | I e + t • (affineHullProj (I '' F) (I p) - I e) ∈ I '' Q} =
      {t ∈ Ioc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ Q} := by
    ext t; simp only [Set.mem_ofPred_eq, hpoint_eq hF t, I.injective.mem_set_image]
  rw [hset, hpoint_eq hF t₀, I.injective.eq_iff]

end ImplicitEqualityReduction

/-! ### Nearest-point optimality theorems -/

private lemma activeLocus_affineSpan_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (g : Fin r → E →ᴬ[ℝ] ℝ) {J : Set (Fin r)} {x₁ : E}
    (hx₁ : x₁ ∈ polyhedronActiveLocus g J) (hstrict : ∀ i ∉ J, g i x₁ < 0) :
    (affineSpan ℝ (polyhedronActiveLocus g J) : Set E) = {x : E | ∀ i ∈ J, g i x = 0} := by
  classical
  let FJ := polyhedronActiveLocus g J
  let B : Finset (Fin r) := Finset.univ.filter (· ∉ J)
  refine Subset.antisymm (fun x hx i hi ↦
      AffineMap.eqOn_affineSpan (f := (g i).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ))
        (fun q (hq : q ∈ FJ) ↦ hq.2 i hi) hx) fun y hy ↦ ?_
  have hcont_line : Continuous (fun s : ℝ ↦ AffineMap.lineMap x₁ y s) := by
    rw [show (fun s : ℝ ↦ AffineMap.lineMap x₁ y s) = fun s ↦ s • (y - x₁) + x₁ from
      funext fun s ↦ by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]]
    exact (continuous_id.smul continuous_const).add continuous_const
  have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ∀ i ∈ B, g i (AffineMap.lineMap x₁ y s) < 0 :=
    (Filter.eventually_all_finset B).mpr fun i hi ↦
      ((g i).continuous.comp hcont_line).continuousAt (x := (0 : ℝ)) |>.eventually_lt
        continuousAt_const (by simpa using hstrict i (Finset.mem_filter.mp hi).2)
  have hpos_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs_pos, hs_lt⟩ := (hpos_ev.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hz_FJ : AffineMap.lineMap x₁ y s ∈ FJ := by
    rw [mem_polyhedronActiveLocus_iff]
    have hact (i : Fin r) (hi : i ∈ J) : g i (AffineMap.lineMap x₁ y s) = 0 := by
      have hm := AffineMap.apply_lineMap (g i).toAffineMap x₁ y s
      change g i (AffineMap.lineMap x₁ y s) = AffineMap.lineMap (g i x₁) (g i y) s at hm
      rw [hm, hx₁.2 i hi, hy i hi, AffineMap.lineMap_same, AffineMap.const_apply]
    exact ⟨fun i ↦ if hi : i ∈ J then (hact i hi).le
      else (hs_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).le, hact⟩
  have hy_eq : AffineMap.lineMap x₁ (AffineMap.lineMap x₁ y s) s⁻¹ = y := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub,
      vadd_eq_add, vadd_eq_add, add_sub_cancel_right, inv_smul_smul₀ hs_pos.ne', sub_add_cancel]
  exact hy_eq ▸ AffineMap.lineMap_mem s⁻¹ (subset_affineSpan ℝ FJ hx₁)
    (subset_affineSpan ℝ FJ hz_FJ)

section Optimality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Polyhedral nearest-point optimality via escapes**: `e ∈ P` is nearest to `p` iff `e` has no
escape toward `p` along any nonempty face `F` of `P` containing `e` (including `P` itself). -/
theorem isNearestPoint_iff_forall_isNonemptyFace_no_escape {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (p : E) {e : E} (he : e ∈ P) :
    IsNearestPoint P p e ↔ ∀ F, IsNonemptyFace P F → e ∈ F → ¬ HasEscapeAlong P F e p := by
  classical
  refine ⟨fun hnear F _ heF ⟨e', hesc⟩ ↦
      not_lt_of_ge (hnear.norm_sub_le hesc.mem) (hesc.norm_sub_lt heF), fun hno ↦ ?_⟩
  by_contra hnot; rw [isNearestPoint_iff_inner_le_zero hP.convex] at hnot
  have hnot' : ¬ ∀ y ∈ P, inner ℝ (y - e) (p - e) ≤ 0 := fun h ↦ hnot ⟨he, h⟩
  push Not at hnot'; obtain ⟨z, hzP, hinner_pos⟩ := hnot'
  obtain ⟨r, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  have he_le : ∀ i, g i e ≤ 0 := fun i ↦ (hPeq ▸ he) i
  let Ie : Set (Fin r) := {i | g i e = 0}
  let Ce : Set E := {v : E | ∀ i ∈ Ie, (g i).contLinear v ≤ 0}
  have hCe_eq : Ce = ⋂ i ∈ Ie, {v : E | (g i).contLinear v ≤ 0} := by ext v; simp [Ce]
  have hCe_cl : IsClosed Ce :=
    hCe_eq ▸ isClosed_biInter fun i _ ↦ isClosed_le (g i).contLinear.continuous continuous_const
  have hCe_conv : Convex ℝ Ce :=
    hCe_eq ▸ convex_iInter₂ fun i _ ↦ (convex_Iic 0).linear_preimage (g i).contLinear.toLinearMap
  have h0_Ce : (0 : E) ∈ Ce := fun _ _ ↦ by simp
  have hze_Ce : z - e ∈ Ce := fun i hi ↦ by
    have hv := (g i).contLinear_apply_vsub z e; have hie : g i e = 0 := hi
    rw [vsub_eq_sub, vsub_eq_sub, hie, sub_zero] at hv; rw [hv]; exact (hPeq ▸ hzP) i
  set w := GameTheory.hilbertProjection Ce ⟨0, h0_Ce⟩ hCe_cl.isComplete hCe_conv (p - e)
  have hw_Ce : w ∈ Ce := GameTheory.hilbertProjection_mem ..
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hi := GameTheory.inner_hilbertProjection_le_zero ⟨0, h0_Ce⟩ hCe_cl.isComplete
      hCe_conv (p - e) hze_Ce
    change inner ℝ (p - e - w) (z - e - w) ≤ 0 at hi
    rw [hw0, sub_zero, sub_zero, real_inner_comm] at hi; linarith
  let J : Set (Fin r) := {i ∈ Ie | (g i).contLinear w = 0}
  let FJ : Set E := polyhedronActiveLocus g J
  have hFJ_face : IsFace P FJ := isFace_polyhedronActiveLocus g hPeq J
  have he_FJ : e ∈ FJ := ⟨he_le, fun _ hi ↦ hi.1⟩
  let B : Finset (Fin r) := Finset.univ.filter (· ∉ J)
  have hgt_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ B, g i (e + t • w) < 0 := by
    rw [Filter.eventually_all_finset]; intro i hiB
    have hiJ : i ∉ J := (Finset.mem_filter.mp hiB).2
    have hval (t : ℝ) : g i (e + t • w) = g i e + t * (g i).contLinear w := by
      have hv := (g i).contLinear_apply_vsub (e + t • w) e
      simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul] at hv; linarith
    by_cases hiIe : i ∈ Ie
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hval t, hiIe, zero_add]
      exact mul_neg_of_pos_of_neg ht (lt_of_le_of_ne (hw_Ce i hiIe) fun h0 ↦ hiJ ⟨hiIe, h0⟩)
    · have hcont : Continuous (fun t : ℝ ↦ g i (e + t • w)) :=
        (g i).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact ((hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
        (by simpa using lt_of_le_of_ne (he_le i) hiIe)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t₁, ht₁_lt, ht₁_ioc⟩ := (hgt_lt.and (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  have hx₁_FJ : e + t₁ • w ∈ FJ := by
    rw [mem_polyhedronActiveLocus_iff]
    have hact (i : Fin r) (hi : i ∈ J) : g i (e + t₁ • w) = 0 := by
      have hv := (g i).contLinear_apply_vsub (e + t₁ • w) e; have hie : g i e = 0 := hi.1
      rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul, hi.2, mul_zero,
        hie, sub_zero] at hv; exact hv.symm
    exact ⟨fun i ↦ if hi : i ∈ J then (hact i hi).le
      else (ht₁_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).le, hact⟩
  have hspan_FJ : (affineSpan ℝ FJ : Set E) = {x : E | ∀ i ∈ J, g i x = 0} :=
    activeLocus_affineSpan_eq g hx₁_FJ fun i hi ↦
      ht₁_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hproj_eq : affineHullProj FJ p = e + w := by
    rw [eq_affineHullProj_iff ⟨e, he_FJ⟩]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · change e + w ∈ (affineSpan ℝ FJ : Set E); rw [hspan_FJ]; intro i hi
      have hv := (g i).contLinear_apply_vsub (e + w) e; have hie : g i e = 0 := hi.1
      rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, hi.2, hie, sub_zero] at hv; exact hv.symm
    · set u := y - (e + w)
      have hyJ : ∀ i ∈ J, g i y = 0 := by
        have hy' : y ∈ (affineSpan ℝ FJ : Set E) := hy; rwa [hspan_FJ] at hy'
      have hu_J : ∀ i ∈ J, (g i).contLinear u = 0 := fun i hi ↦ by
        have hv1 := (g i).contLinear_apply_vsub y e; have hie : g i e = 0 := hi.1
        rw [vsub_eq_sub, vsub_eq_sub, hyJ i hi, hie, sub_self] at hv1
        rw [show u = (y - e) - w by dsimp [u]; abel, map_sub, hv1, hi.2, sub_self]
      let BIe : Finset (Fin r) := Finset.univ.filter (fun i ↦ i ∈ Ie ∧ i ∉ J)
      have hev_Ce : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), w + δ • u ∈ Ce := by
        have hev_lt : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), ∀ i ∈ BIe, (g i).contLinear (w + δ • u) < 0 :=
          (Filter.eventually_all_finset BIe).mpr fun i hi ↦ by
            have hmem := (Finset.mem_filter.mp hi).2
            have hlt : (g i).contLinear w < 0 :=
              lt_of_le_of_ne (hw_Ce i hmem.1) fun h0 ↦ hmem.2 ⟨hmem.1, h0⟩
            have hcont : Continuous (fun δ : ℝ ↦ (g i).contLinear (w + δ • u)) :=
              (g i).contLinear.continuous.comp
                (continuous_const.add (continuous_id.smul continuous_const))
            exact (hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
              (by simpa using hlt)
        filter_upwards [hev_lt] with δ hδ i hiIe
        by_cases hiJ : i ∈ J
        · rw [map_add, map_smul, hiJ.2, hu_J i hiJ, smul_zero, add_zero]
        · exact (hδ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiIe, hiJ⟩)).le
      have hev_Ce_neg : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), w + (-δ) • u ∈ Ce :=
        (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hev_Ce
      have hpos_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      obtain ⟨δ, ⟨hpos_δ, hδ_plus⟩, hδ_minus⟩ :=
        ((hpos_ev.and (hev_Ce.filter_mono nhdsWithin_le_nhds)).and
          (hev_Ce_neg.filter_mono nhdsWithin_le_nhds)).exists
      have h1 := GameTheory.inner_hilbertProjection_le_zero ⟨0, h0_Ce⟩ hCe_cl.isComplete
        hCe_conv (p - e) hδ_plus
      have h2 := GameTheory.inner_hilbertProjection_le_zero ⟨0, h0_Ce⟩ hCe_cl.isComplete
        hCe_conv (p - e) (by simpa [neg_smul] using hδ_minus)
      change inner ℝ (p - e - w) ((w + δ • u) - w) ≤ 0 at h1
      change inner ℝ (p - e - w) ((w + -(δ • u)) - w) ≤ 0 at h2
      rw [add_sub_cancel_left, inner_smul_right] at h1
      rw [add_sub_cancel_left, inner_neg_right, inner_smul_right] at h2
      rw [show p - (e + w) = p - e - w by abel]
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 hpos_δ)
        (nonneg_of_mul_nonneg_right (by linarith) hpos_δ)
  refine hno FJ ⟨hFJ_face, ⟨e, he_FJ⟩⟩ he_FJ ?_
  rw [hasEscapeAlong_iff_exists_pos hP.isClosed ⟨e, he_FJ⟩ he, hproj_eq]
  exact ⟨by simpa using hw_ne, t₁, ht₁_ioc,
    by simpa [add_sub_cancel_left] using (isFace_iff.mp hFJ_face).subset hx₁_FJ⟩

/-- **Nearest-point optimality (ambient and proper faces)**: `e ∈ P` is nearest to `p` iff `e` has
no escape along `P` and no escape along any proper nonempty face of `P` containing `e`. -/
theorem isNearestPoint_iff_no_escape {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (p : E)
    {e : E} (he : e ∈ P) :
    IsNearestPoint P p e ↔ ¬ HasEscapeAlong P P e p ∧
      ∀ F, IsProperNonemptyFace P F → e ∈ F → ¬ HasEscapeAlong P F e p := by
  rw [isNearestPoint_iff_forall_isNonemptyFace_no_escape hP p he]
  refine ⟨fun h ↦ ⟨h P (isNonemptyFace_self ⟨e, he⟩) he, fun F hF heF ↦ h F hF.isNonemptyFace heF⟩,
    fun ⟨hself, hprop⟩ F hF heF ↦
      if hFP : F = P then hFP ▸ hself else hprop F ⟨hF.1, hF.2, hFP⟩ heF⟩

/-- **Full-dimensional nearest-point optimality**: for `p ∈ affineSpan ℝ P \ P` and `e ∈ P`, `e` is
nearest to `p` iff `e` is $p$-visible and has no escape along any proper nonempty face containing
`e`. -/
theorem isNearestPoint_iff_isVisibleFrom_and_no_escape {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) {p e : E} (hp : p ∈ (affineSpan ℝ P : Set E) \ P)
    (he : e ∈ P) : IsNearestPoint P p e ↔ IsVisibleFrom P p e ∧
      ∀ F, IsProperNonemptyFace P F → e ∈ F → ¬ HasEscapeAlong P F e p := by
  rw [isNearestPoint_iff_no_escape hP p he, isVisibleFrom_iff_not_hasEscapeAlong hP.isClosed hp he]

/-- **Proper-face nearest-point sufficiency**: if `p ∈ affineSpan ℝ P \ P`, `e ∈ P` is $p$-visible,
and `e` is nearest to `p` on every proper nonempty face containing `e`, then `e` is nearest on
`P`. -/
theorem isNearestPoint_of_isVisibleFrom_of_forall_properFace {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) {p e : E} (hp : p ∈ (affineSpan ℝ P : Set E) \ P)
    (he : e ∈ P) (hvis : IsVisibleFrom P p e)
    (hfaces : ∀ F, IsProperNonemptyFace P F → e ∈ F → IsNearestPoint F p e) :
    IsNearestPoint P p e := by
  rw [isNearestPoint_iff_isVisibleFrom_and_no_escape hP hp he]
  refine ⟨hvis, fun F hF heF hesc ↦ ?_⟩
  obtain ⟨e', he'⟩ := (hasEscapeAlong_iff_self_of_isFace hP hF.1 heF).mp hesc
  exact not_lt_of_ge ((hfaces F hF heF).norm_sub_le he'.mem) (he'.norm_sub_lt heF)
end Optimality

/-! ### Codimension superfaces and codimension-1 escape reduction -/

section CodimDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Relative codimension $\mathcal{D}(K, F) = \dim(F) - \dim(K)$ of a face `K` in `F`. -/
noncomputable def faceCodim (K F : Set E) : ℕ := affineDim F - affineDim K
theorem faceCodim_def (K F : Set E) : faceCodim K F = affineDim F - affineDim K := by rfl

variable [TopologicalSpace E]

/-- Superfaces of `K` inside `F` of relative codimension `d`: $\mathcal{F}_d(K, F)$. -/
@[expose] def codimSuperfacesIn (P K F : Set E) (d : ℕ) : Set (Set E) :=
  {G | IsNonemptyFace P G ∧ K ⊆ G ∧ G ⊆ F ∧ faceCodim K G = d}
theorem codimSuperfacesIn_def (P K F : Set E) (d : ℕ) :
    codimSuperfacesIn P K F d = {G | IsNonemptyFace P G ∧ K ⊆ G ∧ G ⊆ F ∧ faceCodim K G = d} := rfl
@[simp, grind =] theorem mem_codimSuperfacesIn_iff {P K F G : Set E} {d : ℕ} :
    G ∈ codimSuperfacesIn P K F d ↔ IsNonemptyFace P G ∧ K ⊆ G ∧ G ⊆ F ∧ faceCodim K G = d :=
  Iff.rfl

/-- Superfaces of `K` in `P` of relative codimension `d`: $\mathcal{F}_d(K)$. -/
@[expose] def codimSuperfaces (P K : Set E) (d : ℕ) : Set (Set E) :=
  {G | IsNonemptyFace P G ∧ K ⊆ G ∧ faceCodim K G = d}
theorem codimSuperfaces_def (P K : Set E) (d : ℕ) :
    codimSuperfaces P K d = {G | IsNonemptyFace P G ∧ K ⊆ G ∧ faceCodim K G = d} := rfl
@[simp, grind =] theorem mem_codimSuperfaces_iff {P K G : Set E} {d : ℕ} :
    G ∈ codimSuperfaces P K d ↔ IsNonemptyFace P G ∧ K ⊆ G ∧ faceCodim K G = d := Iff.rfl

/-- Every relative codimension-`d` superface in `F` is a codimension-`d` superface in `P`. -/
theorem codimSuperfacesIn_subset_codimSuperfaces (P K F : Set E) (d : ℕ) :
    codimSuperfacesIn P K F d ⊆ codimSuperfaces P K d := fun _ hG ↦ ⟨hG.1, hG.2.1, hG.2.2.2⟩
end CodimDefs

section CodimOneEscapeTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma add_scaled_mem_ball {e v : E} {ε s : ℝ} (hε : 0 < ε) (hs_pos : 0 < s)
    (hs_le : s ≤ (ε / 2) / (‖v‖ + 1)) : e + s • v ∈ Metric.ball e ε := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
  have h2 : s * (‖v‖ + 1) ≤ ε / 2 := (le_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hs_le
  nlinarith [hs_pos, norm_nonneg v]

private lemma halfBall_subset_of_disjoint_facets {M : Set E} (hMpoly : TauCeti.IsConvexPolyhedron M)
    {e π : E} (heM : e ∈ M) (hπ_ne : π ≠ e) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (ht₀_mem : e + t₀ • (π - e) ∈ M) {ε : ℝ} (hε : 0 < ε)
    (hdisj : ∀ G, IsFacet M G →
      Disjoint (Metric.ball e ε ∩ {x | x ∈ affineSpan ℝ M ∧ 0 < inner ℝ (x - e) (π - e)}) G) :
    Metric.ball e ε ∩ {x | x ∈ affineSpan ℝ M ∧ 0 < inner ℝ (x - e) (π - e)} ⊆ M := by
  let Hplus := {x | x ∈ affineSpan ℝ M ∧ 0 < inner ℝ (x - e) (π - e)}
  let t₁ := min t₀ ((ε / 2) / (‖π - e‖ + 1))
  have ht₁_pos : 0 < t₁ := lt_min ht₀.1 (div_pos (half_pos hε) (by positivity))
  let x₀ := e + t₁ • (π - e)
  have hx₀_M : x₀ ∈ M := by
    have hconv_eq : x₀ = (1 - t₁ / t₀) • e + (t₁ / t₀) • (e + t₀ • (π - e)) := by
      dsimp [x₀]
      calc e + t₁ • (π - e) = e + ((t₁ / t₀) * t₀) • (π - e) := by rw [div_mul_cancel₀ _ ht₀.1.ne']
        _ = (1 - t₁ / t₀) • e + (t₁ / t₀) • (e + t₀ • (π - e)) := by module
    exact hconv_eq ▸ hMpoly.convex heM ht₀_mem
      (sub_nonneg.mpr ((div_le_one ht₀.1).mpr (min_le_left _ _)))
      (div_nonneg ht₁_pos.le ht₀.1.le) (sub_add_cancel 1 (t₁ / t₀))
  have hx₀_ball : x₀ ∈ Metric.ball e ε := add_scaled_mem_ball hε ht₁_pos (min_le_right _ _)
  have hx₀_H : x₀ ∈ Hplus := ⟨subset_affineSpan ℝ M hx₀_M, by
    dsimp [x₀]; rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    exact mul_pos ht₁_pos (pow_pos (norm_sub_pos_iff.mpr hπ_ne) 2)⟩
  intro y ⟨hy_ball, hy_H⟩; by_contra hy_notM
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | (1 - s) • x₀ + s • y ∈ M}
  have hScl : IsClosed S := isClosed_Icc.inter <| hMpoly.isClosed.preimage <|
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hs₀_mem : sSup S ∈ S :=
    hScl.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hx₀_M⟩ ⟨1, fun _ hs ↦ hs.1.2⟩
  have hs₀_lt1 : sSup S < 1 := lt_of_le_of_ne hs₀_mem.1.2 fun h1 ↦
    hy_notM (by simpa [h1] using hs₀_mem.2)
  set z := (1 - sSup S) • x₀ + sSup S • y
  have hz_H : z ∈ Hplus := ⟨subset_affineSpan ℝ M hs₀_mem.2, by
    rw [show z - e = (1 - sSup S) • (x₀ - e) + sSup S • (y - e) by dsimp [z]; module,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    linarith [mul_pos (sub_pos.mpr hs₀_lt1) hx₀_H.2, mul_nonneg hs₀_mem.1.1 hy_H.2.le]⟩
  have hz_not_int : z ∉ intrinsicInterior ℝ M := fun hzint ↦ by
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hzint
      (AffineSubspace.vsub_mem_direction hy_H.1 hx₀_H.1)
    obtain ⟨δ, hmemM, hδ⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (sub_pos.mpr hs₀_lt1))).exists
    have hle : sSup S + δ ≤ sSup S := le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩
      ⟨⟨by linarith [hs₀_mem.1.1, hδ.1], by linarith [hδ.2]⟩,
        by convert hmemM using 1; dsimp [z]; module⟩
    linarith [hδ.1]
  obtain ⟨G, hG, hsub⟩ := hMpoly.exists_isFacet_superset (hMpoly.isFace_minimalFace hs₀_mem.2)
    (minimalFace_nonempty M z)
    (fun hEq ↦ hz_not_int (hEq ▸ hMpoly.mem_intrinsicInterior_minimalFace hs₀_mem.2))
  exact Set.disjoint_left.mp (hdisj G hG)
    ⟨(convex_ball e ε) hx₀_ball hy_ball (sub_nonneg.mpr hs₀_mem.1.2) hs₀_mem.1.1
      (sub_add_cancel 1 _), hz_H⟩ (hsub (mem_minimalFace M z))

private lemma facet_affineSpan_eq_orthHyperplane {M G : Set E}
    (hMpoly : TauCeti.IsConvexPolyhedron M) (hG : IsFacet M G) {e π : E} (heG : e ∈ G)
    (hπM : π ∈ affineSpan ℝ M) (hπ_ne : π ≠ e) {ε : ℝ} (hε : 0 < ε)
    (hB_sub : Metric.ball e ε ∩ {x | x ∈ affineSpan ℝ M ∧ 0 < inner ℝ (x - e) (π - e)} ⊆ M)
    (hdisj : ∀ x ∈ G, x ∉ {x | x ∈ affineSpan ℝ M ∧ 0 < inner ℝ (x - e) (π - e)}) :
    (affineSpan ℝ G : Set E) = {x | x ∈ affineSpan ℝ M ∧ inner ℝ (x - e) (π - e) = 0} := by
  let He := {x | x ∈ affineSpan ℝ M ∧ inner ℝ (x - e) (π - e) = 0}
  have hGface : IsFace M G := (isFacet_iff.mp hG).1
  have hGsubM : G ⊆ M := (isFace_iff.mp hGface).subset; have heM : e ∈ M := hGsubM heG
  have hno_pos : ∀ x ∈ affineSpan ℝ G, ¬ 0 < inner ℝ (x - e) (π - e) := fun x hxA hpos ↦ by
    let s := (ε / 2) / (‖x - e‖ + 1)
    have hs_pos : 0 < s := div_pos (half_pos hε) (by positivity)
    let g := e + s • (x - e)
    have hg_AG : g ∈ affineSpan ℝ G := by
      simpa [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using
        AffineMap.lineMap_mem s (subset_affineSpan ℝ G heG) hxA
    have hg_H : g ∈ {x | x ∈ affineSpan ℝ M ∧ 0 < inner ℝ (x - e) (π - e)} :=
      ⟨affineSpan_mono ℝ hGsubM hg_AG, by
        dsimp [g]; rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real]
        exact mul_pos hs_pos hpos⟩
    have hg_G : g ∈ G := by
      have hmem : g ∈ M ∩ (affineSpan ℝ G : Set E) :=
        ⟨hB_sub ⟨add_scaled_mem_ball hε hs_pos le_rfl, hg_H⟩, hg_AG⟩
      rwa [hMpoly.inter_affineSpan_eq_of_isFace hGface ⟨e, heG⟩] at hmem
    exact hdisj g hg_G hg_H
  have hsub : (affineSpan ℝ G : Set E) ⊆ He := fun x hxA ↦ ⟨affineSpan_mono ℝ hGsubM hxA, by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hy_sub : AffineMap.lineMap e x (-1 : ℝ) - e = -(x - e) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
      exact hno_pos _ (AffineMap.lineMap_mem (-1 : ℝ) (subset_affineSpan ℝ G heG) hxA)
        (by rw [hy_sub, inner_neg_left]; linarith)
    · exact hno_pos x hxA hpos⟩
  let L : (affineSpan ℝ M).direction →ₗ[ℝ] ℝ :=
    (innerSL ℝ (π - e)).toLinearMap.domRestrict (affineSpan ℝ M).direction
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hv := LinearMap.congr_fun h0 ⟨π - e,
      AffineSubspace.vsub_mem_direction hπM (subset_affineSpan ℝ M heM)⟩
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, LinearMap.zero_apply] at hv
    exact hπ_ne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv)))
  let KerMap : Submodule ℝ E := (LinearMap.ker L).map (affineSpan ℝ M).direction.subtype
  have hHe_eq : He = (AffineSubspace.mk' e KerMap : Set E) := by
    ext x; simp only [He, Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      KerMap, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    refine ⟨fun ⟨hxA, hinner⟩ ↦ ⟨⟨x - e, AffineSubspace.vsub_mem_direction hxA
        (subset_affineSpan ℝ M heM)⟩,
        by change inner ℝ (π - e) (x - e) = 0; rw [real_inner_comm]; exact hinner, rfl⟩,
      fun ⟨⟨v, hv⟩, hv0, hvx⟩ ↦ ?_⟩
    have hvx' : v = x - e := hvx
    have hx_eq : x = v +ᵥ e := by rw [vadd_eq_add, hvx', sub_add_cancel]
    refine ⟨hx_eq ▸ AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ M heM), ?_⟩
    change inner ℝ (π - e) v = 0 at hv0; rw [← hvx', real_inner_comm]; exact hv0
  have hle_dir : (affineSpan ℝ G).direction ≤ KerMap := fun v hv ↦ by
    have hxHe : v +ᵥ e ∈ (AffineSubspace.mk' e KerMap : Set E) := hHe_eq ▸ hsub
      (AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ G heG))
    simpa [AffineSubspace.mem_mk', vadd_vsub] using hxHe
  have hfin_ker : Module.finrank ℝ KerMap + 1 = affineDim M := by
    rw [Submodule.finrank_map_subtype_eq, affineDim_eq_finrank_direction_affineSpan]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
  have hfin_G : Module.finrank ℝ (affineSpan ℝ G).direction = Module.finrank ℝ KerMap := by
    have hdimG := (isFacet_iff.mp hG).2.2.2
    rw [affineDim_eq_finrank_direction_affineSpan] at hdimG; omega
  have hsub_eq : affineSpan ℝ G = AffineSubspace.mk' e KerMap :=
    AffineSubspace.ext_of_direction_eq
      (by rw [Submodule.eq_of_le_of_finrank_eq hle_dir hfin_G, AffineSubspace.direction_mk'])
      ⟨e, subset_affineSpan ℝ G heG, AffineSubspace.self_mem_mk' e KerMap⟩
  exact (congrArg (fun s : AffineSubspace ℝ E ↦ (s : Set E)) hsub_eq).trans hHe_eq.symm

/-- **Codimension-1 superface escape reduction (relative form)**: if `K ⊂ F` are nonempty faces of
a convex polyhedron `P`, `e ∈ intrinsicInterior ℝ K`, and `HasEscapeAlong P F e p`, then there is
an escape from `e` toward `p` along `K` or along some `K' ∈ codimSuperfacesIn P K F 1`. -/
theorem exists_escape_self_or_codimOneIn_of_escape {P F K : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hF : IsNonemptyFace P F) (hK : IsNonemptyFace P K)
    (hKF : K ⊂ F) {e p : E} (he : e ∈ intrinsicInterior ℝ K)
    (hesc : HasEscapeAlong P F e p) :
    HasEscapeAlong P K e p ∨ ∃ K' ∈ codimSuperfacesIn P K F 1, HasEscapeAlong P K' e p := by
  classical
  have heK : e ∈ K := intrinsicInterior_subset he; have heP : e ∈ P := hK.subset heK
  by_contra hno; push Not at hno; obtain ⟨hnoK, hno1⟩ := hno
  let 𝒮 : Set (Set E) := {M | IsNonemptyFace P M ∧ K ⊂ M ∧ M ⊆ F ∧ HasEscapeAlong P M e p}
  have h𝒮fin : 𝒮.Finite := hP.finite_faces.subset fun _ hM ↦ hM.1.1
  obtain ⟨M, hM𝒮_fin, hMmin⟩ := Finset.exists_min_image h𝒮fin.toFinset affineDim
    ⟨F, h𝒮fin.mem_toFinset.mpr ⟨hF, hKF, Subset.rfl, hesc⟩⟩
  obtain ⟨hM, hKM, hMF, hescM⟩ := h𝒮fin.mem_toFinset.mp hM𝒮_fin
  have hMpoly : TauCeti.IsConvexPolyhedron M := hP.of_isFace hM.1
  have hdim_lt : affineDim K < affineDim M := hMpoly.affineDim_lt_of_isFace_ne
    (isFace_iff.mpr ((isFace_iff.mp hK.1).mono hM.subset hKM.subset)) hK.2 hKM.ne
  have hcodim2 : affineDim K + 2 ≤ affineDim M := by
    by_contra hlt2; exact hno1 M ⟨hM, hKM.subset, hMF, by rw [faceCodim_def]; omega⟩ hescM
  have hno_proper_M : ∀ G, IsProperNonemptyFace M G → e ∈ G → ¬ HasEscapeAlong P G e p := by
    intro G hG heG hescG
    have hPG : IsFace P G := hP.isFace_trans hM.1 hG.1
    have hKG : K ⊆ G := ((hP.eq_minimalFace_iff_mem_intrinsicInterior hK.1 heP).mpr he) ▸
      minimalFace_subset hPG heG
    by_cases hKG_eq : K = G
    · exact hnoK (hKG_eq ▸ hescG)
    · have hle := hMmin G (h𝒮fin.mem_toFinset.mpr
        ⟨⟨hPG, hG.2.1⟩, hKG.ssubset_of_ne hKG_eq, hG.isNonemptyFace.subset.trans hMF, hescG⟩)
      have hlt := hMpoly.affineDim_lt_of_isFace_ne hG.1 hG.2.1 hG.2.2; omega
  have hnear_facet : ∀ G, IsFacet M G → e ∈ G → IsNearestPoint G p e := by
    intro G hG heG
    have hGpoly : TauCeti.IsConvexPolyhedron G := hMpoly.of_isFace (isFacet_iff.mp hG).1
    rw [isNearestPoint_iff_forall_isNonemptyFace_no_escape hGpoly p heG]
    intro L hL heL hescL
    have hML : IsFace M L := hMpoly.isFace_trans (isFacet_iff.mp hG).1 hL.1
    have hPL : IsFace P L := hP.isFace_trans hM.1 hML
    have hL_ne_M : L ≠ M := fun hLM ↦
      (isFacet_iff.mp hG).2.2.1 (Subset.antisymm (isFace_iff.mp (isFacet_iff.mp hG).1).subset
        (hLM ▸ hL.subset))
    rw [hasEscapeAlong_iff_self_of_isFace hGpoly hL.1 heL,
      ← hasEscapeAlong_iff_self_of_isFace hP hPL heL] at hescL
    exact hno_proper_M L ⟨hML, hL.2, hL_ne_M⟩ heL hescL
  set π := affineHullProj M p; have heM : e ∈ M := hKM.subset heK
  obtain ⟨hπ_ne, t₀, ht₀_ioc, ht₀_memP⟩ :=
    (hasEscapeAlong_iff_exists_pos hP.isClosed hM.2 heP).mp hescM
  let Hplus : Set E := {x | x ∈ affineSpan ℝ M ∧ 0 < inner ℝ (x - e) (π - e)}
  have hfacet_disj_Hplus : ∀ G, IsFacet M G → e ∈ G → ∀ x ∈ G, x ∉ Hplus := by
    intro G hG heG x hxG hxH
    have hnear_π : IsNearestPoint G π e :=
      (isNearestPoint_iff_isNearestPoint_affineHullProj hM.2
        ((isFace_iff.mp (isFacet_iff.mp hG).1).subset.trans (subset_affineSpan ℝ M))).mp
        (hnear_facet G hG heG)
    have hle := ((isNearestPoint_iff_inner_le_zero
      (hMpoly.of_isFace (isFacet_iff.mp hG).1).convex).mp hnear_π).2 x hxG
    linarith [hxH.2]
  have hFacets_fin : {G : Set E | IsFacet M G}.Finite :=
    hMpoly.finite_faces.subset fun _ hG ↦ (isFacet_iff.mp hG).1
  let FacetsNotE : Finset (Set E) := hFacets_fin.toFinset.filter (fun G ↦ e ∉ G)
  have hUcl : IsClosed (⋃ G ∈ FacetsNotE, G) := isClosed_biUnion_finset fun G hG ↦
    (hMpoly.of_isFace (isFacet_iff.mp (hFacets_fin.mem_toFinset.mp
      (Finset.mem_filter.mp hG).1)).1).isClosed
  have he_notU : e ∉ ⋃ G ∈ FacetsNotE, G := by
    simp only [Set.mem_iUnion, not_exists]; intro G hG; exact (Finset.mem_filter.mp hG).2
  obtain ⟨ε, hε_pos, hballU⟩ := Metric.isOpen_iff.mp hUcl.isOpen_compl e he_notU
  have hB_disj : ∀ G, IsFacet M G → Disjoint (Metric.ball e ε ∩ Hplus) G := fun G hG ↦
    Set.disjoint_left.mpr fun x ⟨hxB, hxH⟩ hxG ↦ by
      by_cases heG : e ∈ G
      · exact hfacet_disj_Hplus G hG heG x hxG hxH
      · exact hballU hxB (Set.mem_biUnion
          (Finset.mem_filter.mpr ⟨hFacets_fin.mem_toFinset.mpr hG, heG⟩) hxG)
  have hB_sub := halfBall_subset_of_disjoint_facets hMpoly heM hπ_ne ht₀_ioc
    ((add_smul_affineHullProj_mem_iff_of_isFace hP hM.1 heM p t₀).mp ht₀_memP) hε_pos hB_disj
  obtain ⟨G₁, G₂, hG₁, hG₂, hGne, hKG₁, hKG₂⟩ :=
    hP.exists_two_facets_of_codim_ge_two hM.1 hK.1 hK.2 hKM.subset hcodim2
  have hG_eq (G : Set E) (hG : IsFacet M G) (heG : e ∈ G) :
      G = M ∩ {x | x ∈ affineSpan ℝ M ∧ inner ℝ (x - e) (π - e) = 0} := by
    rw [← facet_affineSpan_eq_orthHyperplane hMpoly hG heG (affineHullProj_mem_affineSpan hM.2 p)
      hπ_ne hε_pos hB_sub (hfacet_disj_Hplus G hG heG)]
    exact (hMpoly.inter_affineSpan_eq_of_isFace (isFacet_iff.mp hG).1 ⟨e, heG⟩).symm
  exact hGne ((hG_eq G₁ hG₁ (hKG₁ heK)).trans (hG_eq G₂ hG₂ (hKG₂ heK)).symm)

/-- **Codimension-1 superface escape reduction**: if `K ⊂ F` are nonempty faces of a convex
polyhedron `P`, `e ∈ intrinsicInterior ℝ K`, and `HasEscapeAlong P F e p`, then there is an escape
from `e` toward `p` along `K` or along some `K' ∈ codimSuperfaces P K 1`. -/
theorem exists_escape_self_or_codimOne_of_escape {P F K : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hF : IsNonemptyFace P F) (hK : IsNonemptyFace P K)
    (hKF : K ⊂ F) {e p : E} (he : e ∈ intrinsicInterior ℝ K)
    (hesc : HasEscapeAlong P F e p) :
    HasEscapeAlong P K e p ∨ ∃ K' ∈ codimSuperfaces P K 1, HasEscapeAlong P K' e p :=
  (exists_escape_self_or_codimOneIn_of_escape hP hF hK hKF he hesc).imp_right fun ⟨K', h1, h2⟩ ↦
    ⟨K', codimSuperfacesIn_subset_codimSuperfaces P K F 1 h1, h2⟩
end CodimOneEscapeTheorem

end Papers.arxiv_2302_09139
