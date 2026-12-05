module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Exposedness of elementary
   positive maps between matrix algebras", arXiv:2301.05788 (v1),
   https://arxiv.org/abs/2301.05788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05788.Duality

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Proposition 2.1, Cone Automorphisms, and Reduction to the Identity Map

This module proves the structural reductions in Section 2 of Kye (`arXiv:2301.05788v1`):
* Invariance of exposedness under invertible congruences `Ad_{vᴴ} ∘ φ ∘ Ad_u`, adjoints `φ*`,
  and transpose composition `φ ∘ t`,
* **Proposition 2.1** (`prop-dual-exposed`): if `φ : M_m → M_r` is exposed then
  `S ∘ φ : M_m → M_n` is exposed,
* Rank normal form `s = u σ_r vᴴ` with invertible `u ∈ GL_m(ℂ)` and `v ∈ GL_n(ℂ)`,
* Reduction from exposedness of `id_r` to exposedness of `Ad_s` and `Ad_s ∘ t`.
-/

namespace Papers.arxiv_2301_05788

open scoped Matrix ComplexOrder

noncomputable section

public section

/-- Any continuous real-linear equivalence mapping `ℙ₁[M_m, M_n]` onto `ℙ₁[M_{m'}, M_{n'}]`
preserves exposed positive maps. -/
lemma isExposedPositiveMap_of_cone_equiv {m n m' n' : ℕ}
    (E : MatMap m n ≃L[ℝ] MatMap m' n')
    (hE : ∀ φ, φ ∈ positiveMapCone m n ↔ E φ ∈ positiveMapCone m' n')
    {φ : MatMap m n} :
    IsExposedPositiveMap (E φ) ↔ IsExposedPositiveMap φ := by
  have forward : ∀ {a b c d : ℕ} (F : MatMap a b ≃L[ℝ] MatMap c d)
      (_hF : ∀ x, x ∈ positiveMapCone a b ↔ F x ∈ positiveMapCone c d)
      {x : MatMap a b}, IsExposedPositiveMap x → IsExposedPositiveMap (F x) := by
    intro a b c d F hF x hxExp
    rw [isExposedPositiveMap_def] at hxExp ⊢
    rcases hxExp with ⟨hx, hexp⟩
    refine ⟨(hF x).mp hx, fun _ ↦ ?_⟩
    obtain ⟨l, hl⟩ := hexp ⟨0, zero_mem_nonnegRay x⟩
    refine ⟨l.comp (F.symm : MatMap c d →L[ℝ] MatMap a b), ?_⟩
    ext y
    constructor
    · intro hy
      rw [mem_nonnegRay_iff] at hy
      rcases hy with ⟨t, ht, rfl⟩
      have htx_mem : t • x ∈ positiveMapCone a b := by
        by_cases ht0 : t = 0
        · rw [ht0, zero_smul]; exact zero_mem_positiveMapCone a b
        · exact (positiveMapCone a b).smul_mem (lt_of_le_of_ne ht (Ne.symm ht0)) hx
      refine ⟨by simpa [map_smul] using (hF (t • x)).mp htx_mem, fun z hz ↦ ?_⟩
      have htx : t • x ∈ nonnegRay x := mem_nonnegRay_iff.mpr ⟨t, ht, rfl⟩
      rw [hl] at htx
      have hFz : F.symm z ∈ positiveMapCone a b := by
        rw [hF]; simpa using hz
      have hle := htx.2 (F.symm z) hFz
      simpa [map_smul] using hle
    · rintro ⟨hy, hmax⟩
      have hFy : F.symm y ∈ nonnegRay x := by
        rw [hl]
        refine ⟨(hF (F.symm y)).mpr (by simpa using hy), fun w hw ↦ ?_⟩
        have hFw : F w ∈ positiveMapCone c d := (hF w).mp hw
        simpa using hmax (F w) hFw
      rw [mem_nonnegRay_iff] at hFy ⊢
      rcases hFy with ⟨t, ht, hEq⟩
      refine ⟨t, ht, ?_⟩
      have := congr_arg F hEq
      simpa [map_smul] using this
  constructor
  · intro h
    have := forward E.symm (fun y ↦ by simpa using (hE (E.symm y)).symm) h
    simpa using this
  · exact forward E hE

/-- Congruence invariance: for invertible `u ∈ GL_m(ℂ)` and `v ∈ GL_n(ℂ)`,
`Ad_{vᴴ} ∘ φ ∘ Ad_u` is exposed iff `φ` is exposed (Section 2, L283–288). -/
theorem isExposedPositiveMap_adMap_comp_iff {m n : ℕ}
    (u : GL (Fin m) ℂ) (v : GL (Fin n) ℂ) (φ : MatMap m n) :
    IsExposedPositiveMap ((adMap (v : Matrix (Fin n) (Fin n) ℂ)ᴴ).comp
      (φ.comp (adMap (u : Matrix (Fin m) (Fin m) ℂ)))) ↔
      IsExposedPositiveMap φ := by
  let fwd : MatMap m n →ₗ[ℂ] MatMap m n :=
    { toFun := fun ψ ↦ (adMap (v : Matrix (Fin n) (Fin n) ℂ)ᴴ).comp
        (ψ.comp (adMap (u : Matrix (Fin m) (Fin m) ℂ)))
      map_add' := fun ψ₁ ψ₂ ↦ by ext x i j; simp
      map_smul' := fun c ψ ↦ by ext x i j; simp }
  let inv : MatMap m n →ₗ[ℂ] MatMap m n :=
    { toFun := fun ψ ↦ (adMap ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ).comp
        (ψ.comp (adMap ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)))
      map_add' := fun ψ₁ ψ₂ ↦ by ext x i j; simp
      map_smul' := fun c ψ ↦ by ext x i j; simp }
  have hu_inv_mul : ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
      (u : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    change ((u⁻¹ * u : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1
    rw [inv_mul_cancel]; rfl
  have hu_mul_inv : (u : Matrix (Fin m) (Fin m) ℂ) *
      ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    change ((u * u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1
    rw [mul_inv_cancel]; rfl
  have hv_inv_mul : ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (v : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    change ((v⁻¹ * v : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [inv_mul_cancel]; rfl
  have hv_mul_inv : (v : Matrix (Fin n) (Fin n) ℂ) *
      ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    change ((v * v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [mul_inv_cancel]; rfl
  have hli : Function.LeftInverse inv fwd := fun ψ ↦ by
    ext x i j
    simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
      adMap_apply, Matrix.conjTranspose_conjTranspose]
    have hu1 : (u : Matrix (Fin m) (Fin m) ℂ)ᴴ *
        ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hu_inv_mul, Matrix.conjTranspose_one]
    have hu : ((u : Matrix (Fin m) (Fin m) ℂ)ᴴ *
        (((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ * x *
          ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) *
        (u : Matrix (Fin m) (Fin m) ℂ)) = x := by
      calc (u : Matrix (Fin m) (Fin m) ℂ)ᴴ *
            (((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ * x *
              ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) *
            (u : Matrix (Fin m) (Fin m) ℂ)
          = ((u : Matrix (Fin m) (Fin m) ℂ)ᴴ *
              ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ) * x *
            (((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
              (u : Matrix (Fin m) (Fin m) ℂ)) := by simp [Matrix.mul_assoc]
        _ = x := by rw [hu1, hu_inv_mul, Matrix.one_mul, Matrix.mul_one]
    have hv2 : (v : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hv_inv_mul, Matrix.conjTranspose_one]
    rw [hu]
    have hmul : ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        ((v : Matrix (Fin n) (Fin n) ℂ) * ψ x * (v : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
        ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ = ψ x := by
      calc ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((v : Matrix (Fin n) (Fin n) ℂ) * ψ x * (v : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ
          = (((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
              (v : Matrix (Fin n) (Fin n) ℂ)) * ψ x *
            ((v : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by simp [Matrix.mul_assoc]
        _ = ψ x := by rw [hv_inv_mul, hv2, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
  have hri : Function.RightInverse inv fwd := fun ψ ↦ by
    ext x i j
    simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
      adMap_apply, Matrix.conjTranspose_conjTranspose]
    have hu2 : ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ *
        (u : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hu_mul_inv, Matrix.conjTranspose_one]
    have hu : (((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ *
        ((u : Matrix (Fin m) (Fin m) ℂ)ᴴ * x * (u : Matrix (Fin m) (Fin m) ℂ)) *
        ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) = x := by
      calc (((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ *
            ((u : Matrix (Fin m) (Fin m) ℂ)ᴴ * x * (u : Matrix (Fin m) (Fin m) ℂ)) *
            ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))
          = (((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ *
              (u : Matrix (Fin m) (Fin m) ℂ)ᴴ) * x *
            ((u : Matrix (Fin m) (Fin m) ℂ) *
              ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) := by simp [Matrix.mul_assoc]
        _ = x := by rw [hu2, hu_mul_inv, Matrix.one_mul, Matrix.mul_one]
    have hv2 : ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (v : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hv_mul_inv, Matrix.conjTranspose_one]
    rw [hu]
    have hmul : (v : Matrix (Fin n) (Fin n) ℂ) *
        (((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ψ x *
          ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
        (v : Matrix (Fin n) (Fin n) ℂ)ᴴ = ψ x := by
      calc (v : Matrix (Fin n) (Fin n) ℂ) *
            (((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ψ x *
              ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            (v : Matrix (Fin n) (Fin n) ℂ)ᴴ
          = ((v : Matrix (Fin n) (Fin n) ℂ) *
              ((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) * ψ x *
            (((v⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              (v : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by simp [Matrix.mul_assoc]
        _ = ψ x := by rw [hv_mul_inv, hv2, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
  let E : MatMap m n ≃L[ℝ] MatMap m n :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (fwd.restrictScalars ℝ) (inv.restrictScalars ℝ)
        (LinearMap.ext hri) (LinearMap.ext hli)
      continuous_toFun := fwd.continuous_of_finiteDimensional
      continuous_invFun := inv.continuous_of_finiteDimensional }
  refine isExposedPositiveMap_of_cone_equiv E (fun ψ ↦ ?_)
  simp only [mem_positiveMapCone_iff]
  constructor
  · intro hψ
    exact (isPositiveMap_adMap _).comp (hψ.comp (isPositiveMap_adMap _))
  · intro hEψ
    have h1 : IsPositiveMap (inv (fwd ψ)) :=
      (isPositiveMap_adMap _).comp (hEψ.comp (isPositiveMap_adMap _))
    rwa [hli ψ] at h1

/-- Adjoint invariance: `φ*` is exposed iff `φ` is exposed (Section 2, L336). -/
theorem isExposedPositiveMap_adjointMap_iff {m n : ℕ} (φ : MatMap m n) :
    IsExposedPositiveMap (adjointMap φ) ↔ IsExposedPositiveMap φ := by
  let fwd : MatMap m n →ₗ[ℂ] MatMap n m :=
    { toFun := adjointMap
      map_add' := adjointMap_add
      map_smul' := adjointMap_smul }
  let inv : MatMap n m →ₗ[ℂ] MatMap m n :=
    { toFun := adjointMap
      map_add' := adjointMap_add
      map_smul' := adjointMap_smul }
  let E : MatMap m n ≃L[ℝ] MatMap n m :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (fwd.restrictScalars ℝ) (inv.restrictScalars ℝ)
        (LinearMap.ext fun ψ ↦ adjointMap_adjointMap ψ)
        (LinearMap.ext fun ψ ↦ adjointMap_adjointMap ψ)
      continuous_toFun := fwd.continuous_of_finiteDimensional
      continuous_invFun := inv.continuous_of_finiteDimensional }
  have hE : ∀ ψ : MatMap m n, E ψ = adjointMap ψ := fun _ ↦ rfl
  refine isExposedPositiveMap_of_cone_equiv E (fun ψ ↦ ?_)
  simp only [mem_positiveMapCone_iff, hE]
  exact ⟨isPositiveMap_adjointMap, fun h ↦ by
    simpa [adjointMap_adjointMap] using isPositiveMap_adjointMap h⟩

/-- Transpose invariance: `φ ∘ t` is exposed iff `φ` is exposed (Section 2, L340–341). -/
theorem isExposedPositiveMap_comp_transposeMap_iff {m n : ℕ} (φ : MatMap m n) :
    IsExposedPositiveMap (φ.comp (transposeMap m)) ↔ IsExposedPositiveMap φ := by
  let fwd : MatMap m n →ₗ[ℂ] MatMap m n :=
    { toFun := fun ψ ↦ ψ.comp (transposeMap m)
      map_add' := fun ψ₁ ψ₂ ↦ by ext x i j; simp
      map_smul' := fun c ψ ↦ by ext x i j; simp }
  let E : MatMap m n ≃L[ℝ] MatMap m n :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (fwd.restrictScalars ℝ) (fwd.restrictScalars ℝ)
        (LinearMap.ext fun ψ ↦ by ext x i j; simp [fwd])
        (LinearMap.ext fun ψ ↦ by ext x i j; simp [fwd])
      continuous_toFun := fwd.continuous_of_finiteDimensional
      continuous_invFun := fwd.continuous_of_finiteDimensional }
  have hE : ∀ ψ : MatMap m n, E ψ = ψ.comp (transposeMap m) := fun _ ↦ rfl
  refine isExposedPositiveMap_of_cone_equiv E (fun ψ ↦ ?_)
  simp only [mem_positiveMapCone_iff, hE]
  constructor
  · intro hψ; exact hψ.comp (isPositiveMap_transposeMap m)
  · intro hψ
    have h1 := hψ.comp (isPositiveMap_transposeMap m)
    have h2 : (ψ.comp (transposeMap m)).comp (transposeMap m) = ψ := by
      ext x i j; simp
    rwa [h2] at h1

/-- If a positive semidefinite matrix `B` has zero `(k, k)` diagonal entry, then its `k`-th row
and `k`-th column vanish identically. -/
lemma posSemidef_row_col_eq_zero_of_diag_eq_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) {k : Fin n} (hk : B k k = 0) :
    (∀ j, B k j = 0) ∧ (∀ i, B i k = 0) := by
  have hdot : star (Pi.single k (1 : ℂ)) ⬝ᵥ (B *ᵥ Pi.single k (1 : ℂ)) = 0 := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hk
  have hmv : B *ᵥ Pi.single k (1 : ℂ) = 0 := hB.dotProduct_mulVec_zero_iff.mp hdot
  have hcol : ∀ i, B i k = 0 := fun i ↦ by
    have hi := congr_fun hmv i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hrow : ∀ j, B k j = 0 := fun j ↦ by
    have hh : star (B j k) = B k j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.isHermitian k) j
    rw [← hh, hcol j, star_zero]
  exact ⟨hrow, hcol⟩

private lemma sum_fin_eq_sum_castLE {r n : ℕ} (h : r ≤ n) {f : Fin n → ℂ}
    (hf : ∀ i : Fin n, ¬ i.1 < r → f i = 0) :
    ∑ i : Fin n, f i = ∑ i : Fin r, f (Fin.castLE h i) := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE h)
  have hsub : ∑ i : Fin n, f i = ∑ i ∈ S, f i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    apply hf i
    intro hlt
    apply hi
    exact Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hsub, Finset.sum_image]
  intro a _ b _ hab
  exact Fin.castLE_injective h hab

/-- **Proposition 2.1** (`prop-dual-exposed`, Section 2, L295–311):
If `φ : M_m → M_r` is exposed and `r ≤ n`, then `S ∘ φ : M_m → M_n` is also exposed. -/
theorem prop_dual_exposed {m r n : ℕ} (h : r ≤ n) {φ : MatMap m r}
    (hφ : IsExposedPositiveMap φ) :
    IsExposedPositiveMap ((embedMap h).comp φ) := by
  rw [isExposedPositiveMap_iff_bidualFace_eq_ray] at hφ ⊢
  have hφ_pos : IsPositiveMap φ := mem_positiveMapCone_iff.mp hφ.1
  have hSφ_pos : (embedMap h).comp φ ∈ positiveMapCone m n :=
    mem_positiveMapCone_iff.mpr ((isPositiveMap_embedMap h).comp hφ_pos)
  refine ⟨hSφ_pos, Set.Subset.antisymm ?_ ?_⟩
  · intro ψ hψ
    have hψ_mem : ψ ∈ positiveMapCone m n := (mem_bidualFace_iff.mp hψ).1
    have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ_mem
    have hSTψ : (embedMap h).comp ((compressMap h).comp ψ) = ψ := by
      have hpos_eq : ∀ a : Matrix (Fin m) (Fin m) ℂ, a.PosSemidef →
          embedMap h (compressMap h (ψ a)) = ψ a := by
        intro a ha
        have hzero_diag : ∀ k : Fin n, ¬ k.1 < r → ψ a k k = 0 := by
          intro k hk
          have hsingle : vecProj (Pi.single k (1 : ℂ)) = Matrix.single k k 1 := by
            ext i j
            simp only [vecProj_apply, Pi.single_apply, Matrix.single, Matrix.of_apply]
            by_cases hi : i = k <;> by_cases hj : j = k
            · subst hi; subst hj; simp
            · subst hi; simp [hj, Ne.symm hj]
            · subst hj; simp [hi, Ne.symm hi]
            · simp [hi, hj, Ne.symm hi, Ne.symm hj]
          have h0 : tensorMapPairing (Matrix.kronecker a (vecProj (Pi.single k 1)))
              ((embedMap h).comp φ) = 0 := by
            rw [tensorMapPairing_kronecker, ContinuousLinearMap.comp_apply,
              hsingle, matrixPairing_single_left, embedMap_apply]
            simp [hk]
          have h1 := ((mem_bidualFace_iff_posSemidef_vec hSφ_pos hψ_mem).mp hψ)
            a (Pi.single k 1) ha h0
          rw [tensorMapPairing_kronecker, hsingle, matrixPairing_single_left] at h1
          exact h1
        ext i j
        simp only [embedMap_apply, compressMap_apply]
        by_cases hi : i.1 < r
        · by_cases hj : j.1 < r
          · simp [hi, hj, Fin.castLE]
          · simp only [hi, hj, ↓reduceDIte]
            exact ((posSemidef_row_col_eq_zero_of_diag_eq_zero (hψ_pos.apply ha)
              (hzero_diag j hj)).2 i).symm
        · simp only [hi, ↓reduceDIte]
          exact ((posSemidef_row_col_eq_zero_of_diag_eq_zero (hψ_pos.apply ha)
            (hzero_diag i hi)).1 j).symm
      ext a i j
      obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, rfl⟩ := eq_linear_comb_posSemidef a
      simp only [ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul,
        hpos_eq a₁ ha₁, hpos_eq a₂ ha₂, hpos_eq a₃ ha₃, hpos_eq a₄ ha₄]
    have hTψ_bi : (compressMap h).comp ψ ∈ bidualFace φ := by
      have hTψ_pos : (compressMap h).comp ψ ∈ positiveMapCone m r :=
        mem_positiveMapCone_iff.mpr ((isPositiveMap_compressMap h).comp hψ_pos)
      rw [mem_bidualFace_iff_posSemidef_vec hφ.1 hTψ_pos]
      intro a ζ ha h0
      rw [tensorMapPairing_kronecker] at h0 ⊢
      let ζStar : Fin n → ℂ := fun k ↦ if hk : k.1 < r then ζ ⟨k.1, hk⟩ else 0
      have hS_pair : matrixPairing (vecProj ζStar) (embedMap h (φ a)) =
          matrixPairing (vecProj ζ) (φ a) := by
        simp only [matrixPairing_eq_sum, vecProj_apply, embedMap_apply, ζStar]
        rw [sum_fin_eq_sum_castLE h]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_fin_eq_sum_castLE h]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Fin.castLE]
          · intro j hj; simp [hj]
        · intro i hi
          refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      have h0' : tensorMapPairing (Matrix.kronecker a (vecProj ζStar))
          ((embedMap h).comp φ) = 0 := by
        rw [tensorMapPairing_kronecker, ContinuousLinearMap.comp_apply, hS_pair, h0]
      have h1 := ((mem_bidualFace_iff_posSemidef_vec hSφ_pos hψ_mem).mp hψ) a ζStar ha h0'
      rw [tensorMapPairing_kronecker] at h1
      have hT_pair : matrixPairing (vecProj ζStar) (ψ a) =
          matrixPairing (vecProj ζ) (compressMap h (ψ a)) := by
        simp only [matrixPairing_eq_sum, vecProj_apply, compressMap_apply, ζStar]
        rw [sum_fin_eq_sum_castLE h]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_fin_eq_sum_castLE h]
          · refine Finset.sum_congr rfl fun j _ ↦ by simp [Fin.castLE]
          · intro j hj; simp [hj]
        · intro i hi
          refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      simpa [hT_pair] using h1
    rw [hφ.2, mem_nonnegRay_iff] at hTψ_bi
    rcases hTψ_bi with ⟨t, ht, hEq⟩
    rw [mem_nonnegRay_iff]
    refine ⟨t, ht, ?_⟩
    rw [← hSTψ, hEq]
    ext a i j
    simp [Complex.real_smul]
  · intro ψ hψ
    rw [mem_nonnegRay_iff] at hψ
    rcases hψ with ⟨t, ht, rfl⟩
    rw [mem_bidualFace_iff]
    refine ⟨?_, fun ϱ hϱ ↦ ?_⟩
    · by_cases ht0 : t = 0
      · rw [ht0, zero_smul]; exact zero_mem_positiveMapCone m n
      · exact (positiveMapCone m n).smul_mem (lt_of_le_of_ne ht (Ne.symm ht0)) hSφ_pos
    · rw [mem_dualFace_iff] at hϱ
      rw [mapPairing_def, choiMatrix_real_smul, matrixPairing_smul_right,
        ← mapPairing_def, mapPairing_comm, hϱ.2, mul_zero]

/-! ### Rank Normal Form `s = u σ vᴴ` and Reduction to `id_r` -/

/-- The canonical rank-`r` matrix `σ_r = ∑_{i < r} |i⟩⟨i| ∈ M_{m × n}(ℂ)` (Section 2, L280). -/
def canonicalRankMatrix (m n r : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 ∧ i.1 < r then 1 else 0

@[simp]
lemma canonicalRankMatrix_apply (m n r : ℕ) (i : Fin m) (j : Fin n) :
    canonicalRankMatrix m n r i j = if i.1 = j.1 ∧ i.1 < r then 1 else 0 := by
  rfl

lemma adMap_canonicalRankMatrix {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) :
    adMap (canonicalRankMatrix m n r) = (embedMap hrn).comp (compressMap hrm) := by
  ext a i j
  simp only [adMap_apply, ContinuousLinearMap.comp_apply, embedMap_apply, compressMap_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, canonicalRankMatrix_apply]
  by_cases hi : i.1 < r
  · by_cases hj : j.1 < r
    · simp only [hi, hj, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨j.1, lt_of_lt_of_le hj hrm⟩ : Fin m)]
      · rw [Finset.sum_eq_single (⟨i.1, lt_of_lt_of_le hi hrm⟩ : Fin m)]
        · simp [hi, hj, Fin.castLE]
        · intro x _ hx
          have hne : x.1 ≠ i.1 := fun he ↦ hx (Fin.ext he)
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro y _ hy
        have hne : y.1 ≠ j.1 := fun he ↦ hy (Fin.ext he)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hcond : ¬ (y.1 = j.1 ∧ y.1 < r) := by omega
      simp [hcond]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have h0 : ∑ x : Fin m, star (if x.1 = i.1 ∧ x.1 < r then (1 : ℂ) else 0) * a x y = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hcond : ¬ (x.1 = i.1 ∧ x.1 < r) := by omega
      simp [hcond]
    rw [h0, zero_mul]

/-- Every `m × n` complex matrix `s` of rank `r` factors as `s = u * σ_r * vᴴ` with invertible
`u ∈ GL_m(ℂ)` and `v ∈ GL_n(ℂ)` (Section 2, L276–282). -/
theorem exists_rank_normal_form {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (u : GL (Fin m) ℂ) (v : GL (Fin n) ℂ),
      s = (u : Matrix (Fin m) (Fin m) ℂ) * canonicalRankMatrix m n s.rank *
        (v : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) := s.mulVecLin
  have hrank : Module.finrank ℂ (LinearMap.range f) = s.rank := rfl
  let r := s.rank
  have hrm : r ≤ m := Matrix.rank_le_height s
  have hrn : r ≤ n := Matrix.rank_le_width s
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hfinQ : Module.finrank ℂ Q = m - r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hQ
    rw [hrank, Module.finrank_fin_fun] at hsum
    omega
  let bR : Module.Basis (Fin r) ℂ (LinearMap.range f) :=
    (Module.finBasis ℂ (LinearMap.range f)).reindex (finCongr hrank)
  let bQ : Module.Basis (Fin (m - r)) ℂ Q :=
    (Module.finBasis ℂ Q).reindex (finCongr hfinQ)
  let eM : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hrm))
  let bM : Module.Basis (Fin m) ℂ (Fin m → ℂ) :=
    (bR.prod bQ).map (Submodule.prodEquivOfIsCompl (LinearMap.range f) Q hQ) |>.reindex eM
  have hw_ex : ∀ k : Fin r, ∃ x : Fin n → ℂ, f x = (bR k : Fin m → ℂ) := fun k ↦ (bR k).2
  choose w hw using hw_ex
  let W : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range w)
  have hw_li : LinearIndependent ℂ w := by
    have hcomp : f ∘ w = fun k ↦ (bR k : Fin m → ℂ) := funext hw
    have hliR : LinearIndependent ℂ (fun k : Fin r ↦ (bR k : Fin m → ℂ)) :=
      bR.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    rw [← hcomp] at hliR
    exact LinearIndependent.of_comp f hliR
  have hdisj : Disjoint W (LinearMap.ker f) := by
    rw [Submodule.disjoint_def]
    intro x hxW hxK
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxW
    obtain ⟨c, rfl⟩ := hxW
    rw [LinearMap.mem_ker, map_finsuppSum] at hxK
    have h0 : (c.sum fun k a ↦ a • (bR k : Fin m → ℂ)) = 0 := by
      simpa [map_smul, hw] using hxK
    have hliR : LinearIndependent ℂ (fun k : Fin r ↦ (bR k : Fin m → ℂ)) :=
      bR.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    rw [linearIndependent_iff] at hliR
    have hc0 : c = 0 := hliR c (by simpa [Finsupp.linearCombination_apply] using h0)
    simp [hc0]
  have hfinW : Module.finrank ℂ W = r := by
    rw [finrank_span_eq_card hw_li, Fintype.card_fin]
  have hfinK : Module.finrank ℂ (LinearMap.ker f) = n - r := by
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [hrank, Module.finrank_fin_fun] at hnull
    omega
  have hcompl : IsCompl W (LinearMap.ker f) := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hfinW, hfinK,
      Nat.add_sub_of_le hrn] at hsup
    rw [Module.finrank_fin_fun]
    exact hsup
  let bW : Module.Basis (Fin r) ℂ W :=
    Module.Basis.span hw_li |>.map (LinearEquiv.ofEq _ _ rfl)
  let bK : Module.Basis (Fin (n - r)) ℂ (LinearMap.ker f) :=
    (Module.finBasis ℂ (LinearMap.ker f)).reindex (finCongr hfinK)
  let eN : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hrn))
  let bN : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
    (bW.prod bK).map (Submodule.prodEquivOfIsCompl W (LinearMap.ker f) hcompl) |>.reindex eN
  let U : Matrix (Fin m) (Fin m) ℂ := (Pi.basisFun ℂ (Fin m)).toMatrix bM
  let V₀ : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix bN
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, bM.toMatrix (Pi.basisFun ℂ (Fin m)), ?_, ?_⟩, rfl⟩
    · exact Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ (Fin m)) bM
    · exact Module.Basis.toMatrix_mul_toMatrix_flip bM (Pi.basisFun ℂ (Fin m))
  have hV₀_unit : IsUnit V₀ := by
    refine ⟨⟨V₀, bN.toMatrix (Pi.basisFun ℂ (Fin n)), ?_, ?_⟩, rfl⟩
    · exact Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ (Fin n)) bN
    · exact Module.Basis.toMatrix_mul_toMatrix_flip bN (Pi.basisFun ℂ (Fin n))
  let u : GL (Fin m) ℂ := hU_unit.unit
  let v₀ : GL (Fin n) ℂ := hV₀_unit.unit
  have hmul : s * V₀ = U * canonicalRankMatrix m n r := by
    have hcol : ∀ j : Fin n, (s * V₀) *ᵥ Pi.single j 1 =
        (U * canonicalRankMatrix m n r) *ᵥ Pi.single j 1 := by
      intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hV₀_col : V₀ *ᵥ Pi.single j 1 = bN j := by
        ext i
        simp [V₀, Matrix.mulVec, dotProduct, Pi.single_apply, Module.Basis.toMatrix_apply]
      have hU_col : ∀ k : Fin m, U *ᵥ Pi.single k 1 = bM k := fun k ↦ by
        ext i
        simp [U, Matrix.mulVec, dotProduct, Pi.single_apply, Module.Basis.toMatrix_apply]
      rw [hV₀_col]
      by_cases hj : j.1 < r
      · have hj_eq : j = eN (Sum.inl ⟨j.1, hj⟩) := by
          ext; simp [eN, finSumFinEquiv]
        have hj_m : (⟨j.1, lt_of_lt_of_le hj hrm⟩ : Fin m) = eM (Sum.inl ⟨j.1, hj⟩) := by
          ext; simp [eM, finSumFinEquiv]
        have hbN_eq : bN j = w ⟨j.1, hj⟩ := by
          rw [congr_arg bN hj_eq]
          simp only [bN, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
            Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
            LinearMap.coe_inl]
          change (bW ⟨j.1, hj⟩ : Fin n → ℂ) + (0 : Fin n → ℂ) = w ⟨j.1, hj⟩
          simp [bW]
        have hbM_eq : bM ⟨j.1, lt_of_lt_of_le hj hrm⟩ = (bR ⟨j.1, hj⟩ : Fin m → ℂ) := by
          rw [congr_arg bM hj_m]
          simp only [bM, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
            Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
            LinearMap.coe_inl]
          change (bR ⟨j.1, hj⟩ : Fin m → ℂ) + (0 : Fin m → ℂ) = (bR ⟨j.1, hj⟩ : Fin m → ℂ)
          simp
        have hLHS : s *ᵥ bN j = bM ⟨j.1, lt_of_lt_of_le hj hrm⟩ := by
          rw [hbN_eq, hbM_eq]
          exact hw ⟨j.1, hj⟩
        have hRHS : canonicalRankMatrix m n r *ᵥ Pi.single j 1 =
            Pi.single (⟨j.1, lt_of_lt_of_le hj hrm⟩ : Fin m) 1 := by
          ext i
          simp only [Matrix.mulVec, dotProduct, canonicalRankMatrix_apply, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hEq : i.1 = j.1
          · have hi : i = ⟨j.1, lt_of_lt_of_le hj hrm⟩ := Fin.ext hEq
            simp [hi, hj]
          · have hi : i ≠ ⟨j.1, lt_of_lt_of_le hj hrm⟩ := fun he ↦ hEq (congr_arg Fin.val he)
            simp [hEq, hi]
        rw [hLHS, hRHS, hU_col]
      · have hj_ge : r ≤ j.1 := Nat.le_of_not_lt hj
        have hj_sub : j.1 - r < n - r := by omega
        have hj_eq : j = eN (Sum.inr ⟨j.1 - r, hj_sub⟩) := by
          ext; simp [eN, finSumFinEquiv, Nat.add_sub_of_le hj_ge]
        have hLHS : s *ᵥ bN j = 0 := by
          rw [congr_arg bN hj_eq]
          simp only [bN, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
            Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
            LinearMap.coe_inr]
          change s *ᵥ ((0 : Fin n → ℂ) + (bK ⟨j.1 - r, hj_sub⟩ : Fin n → ℂ)) = 0
          rw [zero_add]
          exact (bK ⟨j.1 - r, hj_sub⟩).2
        have hRHS : canonicalRankMatrix m n r *ᵥ Pi.single j 1 = 0 := by
          ext i
          simp only [Matrix.mulVec, dotProduct, canonicalRankMatrix_apply, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Pi.zero_apply]
          have hcond : ¬ (i.1 = j.1 ∧ i.1 < r) := by omega
          simp [hcond]
        rw [hLHS, hRHS, Matrix.mulVec_zero]
    ext i j
    have hij := congr_fun (hcol j) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
  have hv_unit : IsUnit (((v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp v₀⁻¹.isUnit).map (starRingEnd ℂ)
  refine ⟨u, hv_unit.unit, ?_⟩
  have hv_eq : (hv_unit.unit : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      ((v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    change (((v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ = _
    exact Matrix.conjTranspose_conjTranspose _
  rw [hv_eq]
  have hv0_mul : (v₀ : Matrix (Fin n) (Fin n) ℂ) *
      ((v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    change ((v₀ * v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [mul_inv_cancel]; rfl
  have hmul' : s * (v₀ : Matrix (Fin n) (Fin n) ℂ) =
      (u : Matrix (Fin m) (Fin m) ℂ) * canonicalRankMatrix m n r := hmul
  calc s = s * ((v₀ : Matrix (Fin n) (Fin n) ℂ) *
            ((v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by rw [hv0_mul, Matrix.mul_one]
    _ = (s * (v₀ : Matrix (Fin n) (Fin n) ℂ)) *
          ((v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by rw [Matrix.mul_assoc]
    _ = (u : Matrix (Fin m) (Fin m) ℂ) * canonicalRankMatrix m n r *
          ((v₀⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by rw [hmul']

/-- Reduction of Theorem 3.4 to exposedness of `id_r` (Section 2, L276–288 & L334–342). -/
theorem isExposedPositiveMap_adMap_of_id_exposed {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ)
    (hid : IsExposedPositiveMap (ContinuousLinearMap.id ℂ (Matrix (Fin s.rank) (Fin s.rank) ℂ))) :
    IsExposedPositiveMap (adMap s) := by
  have hrm : s.rank ≤ m := Matrix.rank_le_height s
  have hrn : s.rank ≤ n := Matrix.rank_le_width s
  have hSm : IsExposedPositiveMap (embedMap hrm) := by
    simpa using prop_dual_exposed hrm hid
  have hTm : IsExposedPositiveMap (compressMap hrm) := by
    rw [← adjointMap_embedMap hrm]
    exact (isExposedPositiveMap_adjointMap_iff (embedMap hrm)).mpr hSm
  have hσ : IsExposedPositiveMap (adMap (canonicalRankMatrix m n s.rank)) := by
    rw [adMap_canonicalRankMatrix hrm hrn]
    exact prop_dual_exposed hrn hTm
  obtain ⟨u, v, hs⟩ := exists_rank_normal_form s
  have hcomp : adMap s = (adMap (v : Matrix (Fin n) (Fin n) ℂ)ᴴ).comp
      ((adMap (canonicalRankMatrix m n s.rank)).comp
        (adMap (u : Matrix (Fin m) (Fin m) ℂ))) := by
    rw [adMap_comp, adMap_comp, ← hs]
  rw [hcomp]
  exact (isExposedPositiveMap_adMap_comp_iff u v _).mpr hσ

theorem isExposedPositiveMap_adMap_comp_transpose_of_id_exposed {m n : ℕ}
    (s : Matrix (Fin m) (Fin n) ℂ)
    (hid : IsExposedPositiveMap (ContinuousLinearMap.id ℂ (Matrix (Fin s.rank) (Fin s.rank) ℂ))) :
    IsExposedPositiveMap ((adMap s).comp (transposeMap m)) :=
  (isExposedPositiveMap_comp_transposeMap_iff (adMap s)).mpr
    (isExposedPositiveMap_adMap_of_id_exposed s hid)

end

end

end Papers.arxiv_2301_05788
