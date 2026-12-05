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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2301_05788.Reduction

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Woronowicz's Method and Exposedness of the Identity Map

This module formalizes Section 4 (through the proof for `id_r`) of Kye (`arXiv:2301.05788v1`):
* Bi-dual face characterization via Woronowicz's subspace `N_φ`,
* Factoring `ψ̂ = X ∘ φ̂` from `ker φ̂ ≤ ker ψ̂`,
* **Theorem 4.1** (`woro-th`, Woronowicz): unital irreducible positive maps with `ker φ̂ = N_φ`
  are exposed,
* Linear independence of complex monomials in `α_k` and `conj α_k`,
* Verification of `ker id̂_r = N_{id_r}` via the subspaces `V_i`, their orthogonal complements
  `V_iᗮ`, and the intersection `⋂ V_iᗮ = span {|ζ_1⟩, ..., |ζ_r⟩}`,
* Exposedness of `id_r`, `Ad_s`, and `Ad_s ∘ t` via Woronowicz's method.
-/

namespace Papers.arxiv_2301_05788

open scoped Matrix ComplexOrder TensorProduct InnerProductSpace

noncomputable section

public section

/-! ### Woronowicz Subspace, Bi-Dual Face, and Theorem 4.1 -/

/-- Pairing identity `⟨a ⊗ |η̄⟩⟨η̄|, φ⟩ = ⟨η | φ(a) | η⟩` (Section 4, L593–596). -/
lemma tensorMapPairing_vecProj_star_eq_dotProduct {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) ℂ) (η : Fin n → ℂ) (φ : MatMap m n) :
    tensorMapPairing (Matrix.kronecker a (vecProj (star η))) φ = star η ⬝ᵥ (φ a *ᵥ η) := by
  rw [tensorMapPairing_kronecker, matrixPairing_vecProj_star]

/-- For `φ ∈ ℙ₁`, `a ∈ M_m^+`, and `|η⟩ ∈ ℂ^n`, `⟨a ⊗ |η̄⟩⟨η̄|, φ⟩ = 0 ↔ a ⊗ |η⟩ ∈ N_φ`
(Section 4, L598–602). -/
theorem mem_woronowiczSubspace_iff_pair_zero {m n : ℕ} {φ : MatMap m n}
    (hφ : φ ∈ positiveMapCone m n) {a : Matrix (Fin m) (Fin m) ℂ} (ha : a.PosSemidef)
    (η : Fin n → ℂ) :
    tensorMapPairing (Matrix.kronecker a (vecProj (star η))) φ = 0 ↔
      a ⊗ₜ[ℂ] η ∈ woronowiczSubspace φ := by
  rw [tensorMapPairing_vecProj_star_eq_dotProduct]
  have hφa : (φ a).PosSemidef := (mem_positiveMapCone_iff.mp hφ).apply ha
  constructor
  · intro h0
    have hmv : φ a *ᵥ η = 0 := hφa.dotProduct_mulVec_zero_iff.mp h0
    rw [woronowiczSubspace_def]
    exact Submodule.subset_span ⟨a, η, ha, hmv, rfl⟩
  · intro hmem
    have hker := woronowiczSubspace_le_ker_woronowiczHat φ hmem
    rw [LinearMap.mem_ker, woronowiczHat_tmul] at hker
    simp [hker]

/-- Bi-dual face criterion via Woronowicz subspaces: `ψ ∈ φ'' ↔ N_φ ⊆ N_ψ` (Section 4,
L603–604). -/
theorem mem_bidualFace_iff_woronowiczSubspace_le {m n : ℕ} {φ ψ : MatMap m n}
    (hφ : φ ∈ positiveMapCone m n) (hψ : ψ ∈ positiveMapCone m n) :
    ψ ∈ bidualFace φ ↔ woronowiczSubspace φ ≤ woronowiczSubspace ψ := by
  rw [mem_bidualFace_iff_posSemidef_vec hφ hψ]
  constructor
  · intro h
    rw [woronowiczSubspace_def, Submodule.span_le]
    rintro t ⟨a, η, ha, h0, rfl⟩
    have hφ0 : tensorMapPairing (Matrix.kronecker a (vecProj (star η))) φ = 0 := by
      rw [tensorMapPairing_vecProj_star_eq_dotProduct, h0, dotProduct_zero]
    exact (mem_woronowiczSubspace_iff_pair_zero hψ ha η).mp (h a (star η) ha hφ0)
  · intro hle a ζ ha hφ0
    have hstar : star (star ζ) = ζ := star_star ζ
    rw [← hstar] at hφ0 ⊢
    exact (mem_woronowiczSubspace_iff_pair_zero hψ ha (star ζ)).mpr
      (hle ((mem_woronowiczSubspace_iff_pair_zero hφ ha (star ζ)).mp hφ0))

/-- If `ker φ̂ ≤ ker ψ̂`, then `ψ̂ = X ∘ φ̂` for a matrix `X ∈ M_n`, i.e., `ψ(a) = X φ(a)` for all
`a ∈ M_m` (Section 4, L608–612). -/
lemma exists_left_mul_of_ker_woronowiczHat_le {m n : ℕ} {φ ψ : MatMap m n}
    (hle : LinearMap.ker (woronowiczHat φ) ≤ LinearMap.ker (woronowiczHat ψ)) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, ∀ a : Matrix (Fin m) (Fin m) ℂ, ψ a = X * φ a := by
  let g : LinearMap.range (woronowiczHat φ) →ₗ[ℂ] (Fin n → ℂ) :=
    (Submodule.liftQ (LinearMap.ker (woronowiczHat φ)) (woronowiczHat ψ) hle).comp
      (LinearMap.quotKerEquivRange (woronowiczHat φ)).symm.toLinearMap
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range (woronowiczHat φ))
  let G : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := g.comp (Submodule.projectionOnto _ Q hQ)
  have hG : ∀ t, G (woronowiczHat φ t) = woronowiczHat ψ t := by
    intro t
    have hmem : woronowiczHat φ t ∈ LinearMap.range (woronowiczHat φ) := ⟨t, rfl⟩
    change g (Submodule.projectionOnto _ Q hQ (woronowiczHat φ t)) = woronowiczHat ψ t
    have hproj : Submodule.projectionOnto _ Q hQ (woronowiczHat φ t) =
        ⟨woronowiczHat φ t, hmem⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨woronowiczHat φ t, hmem⟩
    rw [hproj]
    have hsymm : (LinearMap.quotKerEquivRange (woronowiczHat φ)).symm ⟨woronowiczHat φ t, hmem⟩ =
        Submodule.Quotient.mk t := by
      apply (LinearMap.quotKerEquivRange (woronowiczHat φ)).injective
      simp
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, Submodule.liftQ_apply]
  refine ⟨LinearMap.toMatrix' G, fun a ↦ ?_⟩
  ext i j
  have hev := congr_fun (hG (a ⊗ₜ[ℂ] Pi.single j (1 : ℂ))) i
  rw [woronowiczHat_tmul, woronowiczHat_tmul] at hev
  have hGmul : ∀ v : Fin n → ℂ, G v = LinearMap.toMatrix' G *ᵥ v := fun v ↦ by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [hGmul, Matrix.mulVec_mulVec] at hev
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hev.symm

/-- Nonnegative ray membership from left multiplication `ψ(a) = X φ(a)` when `φ` is unital and
irreducible (Section 4, L614–616). -/
lemma mem_nonnegRay_of_exists_left_mul {m n : ℕ} {φ ψ : MatMap m n}
    (hφ : IsPositiveMap φ) (hψ : IsPositiveMap ψ)
    (hunital : IsUnitalMap φ) (hirred : IsIrreducibleMap φ)
    (hX : ∃ X : Matrix (Fin n) (Fin n) ℂ, ∀ a : Matrix (Fin m) (Fin m) ℂ, ψ a = X * φ a) :
    ψ ∈ nonnegRay φ := by
  rw [isUnitalMap_def] at hunital
  rw [isIrreducibleMap_def] at hirred
  have hψH : ∀ a : Matrix (Fin m) (Fin m) ℂ, ψ aᴴ = (ψ a)ᴴ :=
    (isHermitianPreserving_def ψ).mp hψ.isHermitianPreserving
  have hφH : ∀ a : Matrix (Fin m) (Fin m) ℂ, φ aᴴ = (φ a)ᴴ :=
    (isHermitianPreserving_def φ).mp hφ.isHermitianPreserving
  obtain ⟨X, hX⟩ := hX
  have hcomm_star : ∀ a : Matrix (Fin m) (Fin m) ℂ, X * φ a = φ a * Xᴴ := by
    intro a
    calc X * φ a = ψ a := (hX a).symm
      _ = (ψ aᴴ)ᴴ := by rw [hψH a, Matrix.conjTranspose_conjTranspose]
      _ = (X * φ aᴴ)ᴴ := by rw [hX aᴴ]
      _ = (φ aᴴ)ᴴ * Xᴴ := Matrix.conjTranspose_mul X (φ aᴴ)
      _ = φ a * Xᴴ := by rw [hφH a, Matrix.conjTranspose_conjTranspose]
  have hXherm : X = Xᴴ := by
    have h1 := hcomm_star 1
    rw [hunital, Matrix.mul_one, Matrix.one_mul] at h1
    exact h1
  have hcomm : ∀ a : Matrix (Fin m) (Fin m) ℂ, X * φ a = φ a * X := fun a ↦ by
    rw [hcomm_star a, ← hXherm]
  obtain ⟨c, rfl⟩ := hirred X hcomm
  rw [mem_nonnegRay_iff]
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, le_rfl, ?_⟩
    ext a i
    exact Fin.elim0 i
  · have hpos1 : (ψ 1).PosSemidef := hψ.apply Matrix.PosSemidef.one
    have hψ1 : ψ 1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hX 1, hunital, Matrix.mul_one]
    let e0 : Fin n → ℂ := Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℂ)
    have hc_nonneg : (0 : ℂ) ≤ c := by
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos1).2 e0
      rw [hψ1] at hq
      simpa [e0, dotProduct, Matrix.mulVec, Pi.single_apply] using hq
    rw [Complex.le_def] at hc_nonneg
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hc_nonneg.2.symm
    refine ⟨c.re, hc_nonneg.1, ?_⟩
    ext a i j
    rw [hX a, hc_eq]
    simp [Complex.real_smul]

/-- **Theorem 4.1** (`woro-th`, Woronowicz; Section 4, L618–621):
A unital irreducible positive linear map `φ : M_m → M_n` satisfying `ker φ̂ = N_φ` is exposed. -/
theorem theorem_woronowicz {m n : ℕ} {φ : MatMap m n}
    (hpos : IsPositiveMap φ) (hunital : IsUnitalMap φ) (hirred : IsIrreducibleMap φ)
    (hworo : LinearMap.ker (woronowiczHat φ) = woronowiczSubspace φ) :
    IsExposedPositiveMap φ := by
  rw [isExposedPositiveMap_iff_bidualFace_eq_ray]
  have hφ_mem : φ ∈ positiveMapCone m n := mem_positiveMapCone_iff.mpr hpos
  refine ⟨hφ_mem, Set.Subset.antisymm ?_ ?_⟩
  · intro ψ hψ
    have hψ_mem : ψ ∈ positiveMapCone m n := (mem_bidualFace_iff.mp hψ).1
    have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ_mem
    have hsub : woronowiczSubspace φ ≤ woronowiczSubspace ψ :=
      (mem_bidualFace_iff_woronowiczSubspace_le hφ_mem hψ_mem).mp hψ
    have hker : LinearMap.ker (woronowiczHat φ) ≤ LinearMap.ker (woronowiczHat ψ) := by
      rw [hworo]
      exact hsub.trans (woronowiczSubspace_le_ker_woronowiczHat ψ)
    exact mem_nonnegRay_of_exists_left_mul hpos hψ_pos hunital hirred
      (exists_left_mul_of_ker_woronowiczHat_le hker)
  · intro ψ hψ
    rw [mem_nonnegRay_iff] at hψ
    rcases hψ with ⟨t, ht, rfl⟩
    rw [mem_bidualFace_iff]
    refine ⟨?_, fun ϱ hϱ ↦ ?_⟩
    · by_cases ht0 : t = 0
      · rw [ht0, zero_smul]; exact zero_mem_positiveMapCone m n
      · exact (positiveMapCone m n).smul_mem (lt_of_le_of_ne ht (Ne.symm ht0)) hφ_mem
    · rw [mem_dualFace_iff] at hϱ
      rw [mapPairing_def, choiMatrix_real_smul, matrixPairing_smul_right,
        ← mapPairing_def, mapPairing_comm, hϱ.2, mul_zero]

/-! ### Coordinate Identification `M_m ⊗_ℂ ℂ^n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m × Fin m × Fin n)` -/

/-- Canonical `ℂ`-linear equivalence identifying `M_m ⊗_ℂ ℂ^n` with
`EuclideanSpace ℂ (Fin m × Fin m × Fin n)` via `a ⊗ |η⟩ ↦ ((x, y, z) ↦ a_{x,y} η_z)`
(Section 4, eq. `V_i`, L637–640). -/
def tensorCoordEquiv (m n : ℕ) :
    (Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin m × Fin n) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun η ↦ WithLp.toLp 2 fun p : Fin m × Fin m × Fin n ↦ a p.1 p.2.1 * η p.2.2
            map_add' := fun η₁ η₂ ↦ by ext ⟨x, y, z⟩; simp [mul_add]
            map_smul' := fun c η ↦ by ext ⟨x, y, z⟩; simp [mul_left_comm] }
        map_add' := fun a₁ a₂ ↦ by ext η ⟨x, y, z⟩; simp [add_mul]
        map_smul' := fun c a ↦ by ext η ⟨x, y, z⟩; simp [mul_assoc] })
    { toFun := fun v ↦
        ∑ p : Fin m × Fin m × Fin n,
          v p • (Matrix.single p.1 p.2.1 (1 : ℂ) ⊗ₜ[ℂ] Pi.single p.2.2 (1 : ℂ))
      map_add' := fun v₁ v₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum, smul_smul] }
    (by
      ext v ⟨x, y, z⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, TensorProduct.lift.tmul, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
        Pi.single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single z]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro w _ hw; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hw]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro w _ hw
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hw]
      · intro hm; exact (hm (Finset.mem_univ _)).elim)
    (by
      apply TensorProduct.ext'
      intro a η
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul, Fintype.sum_prod_type]
      conv_rhs => rw [matrix_eq_sum_single a]
      have hη : η = ∑ z : Fin n, η z • Pi.single z (1 : ℂ) := by
        ext z; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hη]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, Finset.smul_sum, smul_smul]
      calc ∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin n,
              ((a x y * η z) • Matrix.single x y (1 : ℂ)) ⊗ₜ[ℂ] Pi.single z (1 : ℂ)
          = ∑ x : Fin m, ∑ z : Fin n, ∑ y : Fin m,
              ((η z * a x y) • Matrix.single x y (1 : ℂ)) ⊗ₜ[ℂ] Pi.single z (1 : ℂ) := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [mul_comm]
        _ = ∑ z : Fin n, ∑ x : Fin m, ∑ y : Fin m,
              ((η z * a x y) • Matrix.single x y (1 : ℂ)) ⊗ₜ[ℂ] Pi.single z (1 : ℂ) :=
            Finset.sum_comm)

@[simp]
lemma tensorCoordEquiv_tmul_apply {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) ℂ) (η : Fin n → ℂ) (x y : Fin m) (z : Fin n) :
    tensorCoordEquiv m n (a ⊗ₜ[ℂ] η) (x, y, z) = a x y * η z := by
  rfl

lemma tensorCoordEquiv_vecProj_tmul_apply {m n : ℕ}
    (ξ : Fin m → ℂ) (η : Fin n → ℂ) (x y : Fin m) (z : Fin n) :
    tensorCoordEquiv m n (vecProj ξ ⊗ₜ[ℂ] η) (x, y, z) = ξ x * star (ξ y) * η z := by
  rw [tensorCoordEquiv_tmul_apply, vecProj_apply]

@[simp]
lemma tensorCoordEquiv_symm_single {m n : ℕ} (x y : Fin m) (z : Fin n) :
    (tensorCoordEquiv m n).symm (EuclideanSpace.single (x, y, z) (1 : ℂ)) =
      Matrix.single x y (1 : ℂ) ⊗ₜ[ℂ] Pi.single z (1 : ℂ) := by
  apply (tensorCoordEquiv m n).injective
  rw [LinearEquiv.apply_symm_apply]
  ext ⟨a, b, c⟩
  simp only [tensorCoordEquiv_tmul_apply, PiLp.single_apply, Matrix.single, Matrix.of_apply,
    Pi.single_apply]
  by_cases h1 : a = x <;> by_cases h2 : b = y <;> by_cases h3 : c = z
  · subst h1; subst h2; subst h3; simp
  · subst h1; subst h2; simp [h3]
  · subst h1; subst h3; simp [h2, Ne.symm h2]
  · subst h1; simp [h2, h3, Ne.symm h2]
  · subst h2; subst h3; simp [h1, Ne.symm h1]
  · subst h2; simp [h1, h3, Ne.symm h1]
  · subst h3; simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2]

/-! ### Linear Independence of Complex Monomials in `α_k` and `star (α_k)` -/

private lemma complex_monomial_coeff_eq_zero_one
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (h : ∀ z : ℂ, ∑ p ∈ s, c p * (z ^ p.1 * star z ^ p.2) = 0) :
    ∀ p ∈ s, c p = 0 := by
  let D : ℕ := s.sup Prod.snd
  let u : ℕ → ℂ := fun n ↦ ((n : ℂ) + Complex.I) / ((n : ℂ) - Complex.I)
  have hden_ne : ∀ n : ℕ, (n : ℂ) - Complex.I ≠ 0 := fun n heq ↦ by
    have him := congr_arg Complex.im heq
    simp at him
  have hnum_ne : ∀ n : ℕ, (n : ℂ) + Complex.I ≠ 0 := fun n heq ↦ by
    have him := congr_arg Complex.im heq
    simp at him
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ div_ne_zero (hnum_ne n) (hden_ne n)
  have hu_star : ∀ n : ℕ, star (u n) = (u n)⁻¹ := fun n ↦ by
    simp only [u, Complex.star_def, map_div₀, map_add, map_sub, Complex.conj_natCast,
      Complex.conj_I, inv_div]
    ring
  have hu_inj : Function.Injective u := by
    intro a b hab
    have hcross : ((a : ℂ) + Complex.I) * ((b : ℂ) - Complex.I) =
        ((b : ℂ) + Complex.I) * ((a : ℂ) - Complex.I) :=
      (div_eq_div_iff (hden_ne a) (hden_ne b)).mp hab
    have him := congr_arg Complex.im hcross
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im, add_zero, sub_zero,
      zero_add, zero_sub] at him
    have heq : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective heq
  have hQ_zero : ∀ k : ℕ, ∀ m : ℕ,
      ∑ p ∈ s.filter (fun p ↦ p.1 + (D - p.2) = k), c p * (m : ℂ) ^ (p.1 + p.2) = 0 := by
    intro k m
    let P : Polynomial ℂ :=
      ∑ p ∈ s, Polynomial.C (c p * (m : ℂ) ^ (p.1 + p.2)) * Polynomial.X ^ (p.1 + (D - p.2))
    have hP_eval : ∀ n : ℕ, P.eval (u n) = 0 := by
      intro n
      have hterm : ∀ p ∈ s,
          c p * (m : ℂ) ^ (p.1 + p.2) * (u n) ^ (p.1 + (D - p.2)) =
            (u n) ^ D * (c p * (((m : ℂ) * u n) ^ p.1 * star ((m : ℂ) * u n) ^ p.2)) := by
        intro p hp
        have hpD : p.2 ≤ D := Finset.le_sup (f := Prod.snd) hp
        have hst : star ((m : ℂ) * u n) = (m : ℂ) * (u n)⁻¹ := by
          rw [star_mul', Complex.star_def, Complex.conj_natCast, ← Complex.star_def, hu_star,
            mul_comm]
        rw [hst, mul_pow, mul_pow, pow_add, pow_add]
        have hpow : (u n) ^ D * ((u n) ^ p.1 * ((u n)⁻¹) ^ p.2) =
            (u n) ^ p.1 * (u n) ^ (D - p.2) := by
          have hD : D = (D - p.2) + p.2 := (Nat.sub_add_cancel hpD).symm
          conv_lhs => rw [hD, pow_add]
          have hinv : (u n) ^ p.2 * ((u n)⁻¹) ^ p.2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (hu_ne n), one_pow]
          calc (u n) ^ (D - p.2) * (u n) ^ p.2 * ((u n) ^ p.1 * ((u n)⁻¹) ^ p.2)
              = (u n) ^ p.1 * (u n) ^ (D - p.2) * ((u n) ^ p.2 * ((u n)⁻¹) ^ p.2) := by ring
            _ = (u n) ^ p.1 * (u n) ^ (D - p.2) := by rw [hinv, mul_one]
        calc c p * ((m : ℂ) ^ p.1 * (m : ℂ) ^ p.2) * ((u n) ^ p.1 * (u n) ^ (D - p.2))
            = c p * ((m : ℂ) ^ p.1 * (m : ℂ) ^ p.2) *
                ((u n) ^ D * ((u n) ^ p.1 * ((u n)⁻¹) ^ p.2)) := by rw [hpow]
          _ = (u n) ^ D * (c p * ((m : ℂ) ^ p.1 * (u n) ^ p.1 *
                ((m : ℂ) ^ p.2 * ((u n)⁻¹) ^ p.2))) := by ring
      calc P.eval (u n)
          = ∑ p ∈ s, c p * (m : ℂ) ^ (p.1 + p.2) * (u n) ^ (p.1 + (D - p.2)) := by
            change Polynomial.evalRingHom (u n) P = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by
              simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        _ = ∑ p ∈ s, (u n) ^ D *
              (c p * (((m : ℂ) * u n) ^ p.1 * star ((m : ℂ) * u n) ^ p.2)) :=
            Finset.sum_congr rfl hterm
        _ = (u n) ^ D * ∑ p ∈ s,
              c p * (((m : ℂ) * u n) ^ p.1 * star ((m : ℂ) * u n) ^ p.2) :=
            (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [h ((m : ℂ) * u n), mul_zero]
    have hP0 : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective hu_inj).mono fun x hx ↦ ?_
      rcases hx with ⟨n, rfl⟩
      exact hP_eval n
    have hcoeff : Polynomial.lcoeff ℂ k P = 0 := by rw [hP0, map_zero]
    rw [map_sum] at hcoeff
    have hsum : ∑ p ∈ s, Polynomial.lcoeff ℂ k
        (Polynomial.C (c p * (m : ℂ) ^ (p.1 + p.2)) * Polynomial.X ^ (p.1 + (D - p.2))) =
        ∑ p ∈ s.filter (fun p ↦ p.1 + (D - p.2) = k), c p * (m : ℂ) ^ (p.1 + p.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      simp [eq_comm]
    rwa [hsum] at hcoeff
  intro p₀ hp₀
  let k : ℕ := p₀.1 + (D - p₀.2)
  let Q : Polynomial ℂ :=
    ∑ p ∈ s.filter (fun p ↦ p.1 + (D - p.2) = k),
      Polynomial.C (c p) * Polynomial.X ^ (p.1 + p.2)
  have hQ0 : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono fun x hx ↦ ?_
    rcases hx with ⟨m, rfl⟩
    change Polynomial.evalRingHom (m : ℂ) Q = 0
    rw [map_sum]
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using
      hQ_zero k m
  have hcoeff : Polynomial.lcoeff ℂ (p₀.1 + p₀.2) Q = 0 := by rw [hQ0, map_zero]
  rw [map_sum] at hcoeff
  have huniq : ∑ p ∈ s.filter (fun p ↦ p.1 + (D - p.2) = k),
      Polynomial.lcoeff ℂ (p₀.1 + p₀.2) (Polynomial.C (c p) * Polynomial.X ^ (p.1 + p.2)) =
      c p₀ := by
    rw [Finset.sum_eq_single p₀]
    · simp [Polynomial.lcoeff_apply]
    · intro p hp hne
      have hp_s : p ∈ s := (Finset.mem_filter.mp hp).1
      have hp_k : p.1 + (D - p.2) = p₀.1 + (D - p₀.2) := (Finset.mem_filter.mp hp).2
      have hpD : p.2 ≤ D := Finset.le_sup (f := Prod.snd) hp_s
      have hp₀D : p₀.2 ≤ D := Finset.le_sup (f := Prod.snd) hp₀
      have hne_sum : p₀.1 + p₀.2 ≠ p.1 + p.2 := fun hsum ↦
        hne (Prod.ext (by omega) (by omega))
      simp [Polynomial.lcoeff_apply, hne_sum]
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hp₀, rfl⟩)).elim
  rwa [huniq] at hcoeff

private lemma complex_monomial_linearIndependent_fin :
    ∀ (n : ℕ) (s : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (c : (Fin n → ℕ) × (Fin n → ℕ) → ℂ),
      (∀ α : Fin n → ℂ,
        ∑ p ∈ s, c p * (∏ k : Fin n, α k ^ p.1 k * star (α k) ^ p.2 k) = 0) →
      ∀ p ∈ s, c p = 0
  | 0, s, c, h, p₀, hp₀ => by
    have h0 := h Fin.elim0
    have huniq : ∀ p ∈ s, p = p₀ := fun p _ ↦
      Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
    rw [Finset.sum_eq_single p₀] at h0
    · simpa using h0
    · intro p hp hne; exact (hne (huniq p hp)).elim
    · intro hnot; exact (hnot hp₀).elim
  | n + 1, s, c, h, p₀, hp₀ => by
    let head : ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)) → ℕ × ℕ := fun p ↦ (p.1 0, p.2 0)
    let tail : ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)) → ((Fin n → ℕ) × (Fin n → ℕ)) :=
      fun p ↦ (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ)
    let q₀ : ℕ × ℕ := head p₀
    let sq : Finset ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)) :=
      s.filter (fun p ↦ head p = q₀)
    have hβ : ∀ β : Fin n → ℂ,
        ∑ p ∈ sq, c p * (∏ k : Fin n, β k ^ (tail p).1 k * star (β k) ^ (tail p).2 k) = 0 := by
      intro β
      let s₀ : Finset (ℕ × ℕ) := s.image head
      let c₀ : ℕ × ℕ → ℂ := fun q ↦
        ∑ p ∈ s.filter (fun p ↦ head p = q),
          c p * (∏ k : Fin n, β k ^ (tail p).1 k * star (β k) ^ (tail p).2 k)
      have hz : ∀ z : ℂ, ∑ q ∈ s₀, c₀ q * (z ^ q.1 * star z ^ q.2) = 0 := by
        intro z
        have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (t := s₀) (g := head)
          (fun p hp ↦ Finset.mem_image_of_mem head hp)
          (fun p ↦ c p * ∏ k : Fin (n + 1),
            (Fin.cons z β) k ^ p.1 k * star ((Fin.cons z β) k) ^ p.2 k)
        have hsum0 := h (Fin.cons z β)
        rw [← hfib] at hsum0
        rw [← hsum0]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [c₀, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hq : head p = q := (Finset.mem_filter.mp hp).2
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, tail, Function.comp_apply]
        have h1 : p.1 0 = q.1 := congr_arg Prod.fst hq
        have h2 : p.2 0 = q.2 := congr_arg Prod.snd hq
        rw [h1, h2]
        ring
      exact complex_monomial_coeff_eq_zero_one s₀ c₀ hz q₀ (Finset.mem_image_of_mem head hp₀)
    have htail_inj : Set.InjOn tail (sq : Set _) := by
      intro p₁ hp₁ p₂ hp₂ hteq
      have hh₁ : head p₁ = q₀ := (Finset.mem_filter.mp hp₁).2
      have hh₂ : head p₂ = q₀ := (Finset.mem_filter.mp hp₂).2
      have hfst : p₁.1 = p₂.1 := by
        funext i
        refine Fin.cases ?_ ?_ i
        · exact (congr_arg Prod.fst hh₁).trans (congr_arg Prod.fst hh₂).symm
        · intro k; exact congr_fun (congr_arg Prod.fst hteq) k
      have hsnd : p₁.2 = p₂.2 := by
        funext i
        refine Fin.cases ?_ ?_ i
        · exact (congr_arg Prod.snd hh₁).trans (congr_arg Prod.snd hh₂).symm
        · intro k; exact congr_fun (congr_arg Prod.snd hteq) k
      exact Prod.ext hfst hsnd
    let c' : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun r ↦
      ∑ p ∈ sq.filter (fun p ↦ tail p = r), c p
    have hβ' : ∀ β : Fin n → ℂ,
        ∑ r ∈ sq.image tail, c' r * (∏ k : Fin n, β k ^ r.1 k * star (β k) ^ r.2 k) = 0 := by
      intro β
      have hfib := Finset.sum_fiberwise_of_maps_to (s := sq) (t := sq.image tail) (g := tail)
        (fun p hp ↦ Finset.mem_image_of_mem tail hp)
        (fun p ↦ c p * ∏ k : Fin n, β k ^ (tail p).1 k * star (β k) ^ (tail p).2 k)
      rw [← hβ β, ← hfib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [c', Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hp₀_sq : p₀ ∈ sq := Finset.mem_filter.mpr ⟨hp₀, rfl⟩
    have hc'0 := complex_monomial_linearIndependent_fin n (sq.image tail) c' hβ'
      (tail p₀) (Finset.mem_image_of_mem tail hp₀_sq)
    have hc'_eq : c' (tail p₀) = c p₀ := by
      simp only [c']
      rw [Finset.sum_eq_single p₀]
      · intro p hp hne
        exact (hne (htail_inj (Finset.mem_filter.mp hp).1 hp₀_sq (Finset.mem_filter.mp hp).2)).elim
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hp₀_sq, rfl⟩)).elim
    rwa [hc'_eq] at hc'0

/-- Linear independence of complex monomials `∏ k, α_k^{a_k} (conj α_k)^{b_k}` over `ℂ`
(Section 4, L645). -/
theorem complex_monomial_linearIndependent {ι : Type*} [Fintype ι]
    (s : Finset ((ι → ℕ) × (ι → ℕ))) (c : (ι → ℕ) × (ι → ℕ) → ℂ)
    (h : ∀ α : ι → ℂ, ∑ p ∈ s, c p * (∏ k : ι, α k ^ p.1 k * star (α k) ^ p.2 k) = 0) :
    ∀ p ∈ s, c p = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let mapP : ((ι → ℕ) × (ι → ℕ)) → ((Fin (Fintype.card ι) → ℕ) × (Fin (Fintype.card ι) → ℕ)) :=
    fun p ↦ (p.1 ∘ e.symm, p.2 ∘ e.symm)
  have hmap_inj : Function.Injective mapP := by
    intro p₁ p₂ heq
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · simpa [mapP] using congr_fun (congr_arg Prod.fst heq) (e k)
    · simpa [mapP] using congr_fun (congr_arg Prod.snd heq) (e k)
  let invP : ((Fin (Fintype.card ι) → ℕ) × (Fin (Fintype.card ι) → ℕ)) → ((ι → ℕ) × (ι → ℕ)) :=
    fun q ↦ (q.1 ∘ e, q.2 ∘ e)
  have hfin : ∀ α : Fin (Fintype.card ι) → ℂ,
      ∑ q ∈ s.image mapP, c (invP q) *
        (∏ k : Fin (Fintype.card ι), α k ^ q.1 k * star (α k) ^ q.2 k) = 0 := by
    intro α
    rw [Finset.sum_image (fun _ _ _ _ heq ↦ hmap_inj heq)]
    have hα := h (α ∘ e)
    rw [← hα]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinv : invP (mapP p) = p := Prod.ext (funext fun k ↦ by simp [invP, mapP])
      (funext fun k ↦ by simp [invP, mapP])
    rw [hinv]
    congr 1
    exact (Fintype.prod_equiv e _ _ (fun k ↦ by simp [mapP])).symm
  intro p hp
  have hc0 := complex_monomial_linearIndependent_fin (Fintype.card ι) (s.image mapP)
    (fun q ↦ c (invP q)) hfin (mapP p) (Finset.mem_image_of_mem mapP hp)
  have hinv : invP (mapP p) = p := Prod.ext (funext fun k ↦ by simp [invP, mapP])
    (funext fun k ↦ by simp [invP, mapP])
  rwa [hinv] at hc0

/-! ### Woronowicz's Proof that `id_r` Satisfies `ker id̂_r = N_{id_r}` -/

/-- The vector `|ξ⟩ = (1, α_2, ..., α_r)ᵀ ∈ ℂ^r` (Section 4, eq. `xi`, L630). -/
def woroXi (r : ℕ) (α : Fin r → ℂ) : Fin r → ℂ :=
  fun k ↦ if k.1 = 0 then 1 else α k

@[simp]
lemma woroXi_apply (r : ℕ) (α : Fin r → ℂ) (k : Fin r) :
    woroXi r α k = if k.1 = 0 then 1 else α k := by
  rfl

/-- The vector `|η_i⟩ = (ᾱ_i, 0, ..., -1, ..., 0)ᵀ ∈ ℂ^r` with `-1` at coordinate `i`
(Section 4, eq. `eta`, L634). -/
def woroEta {r : ℕ} (i : Fin r) (α : Fin r → ℂ) : Fin r → ℂ :=
  fun k ↦ if k.1 = 0 then star (α i) else if k = i then -1 else 0

@[simp]
lemma woroEta_apply {r : ℕ} (i : Fin r) (α : Fin r → ℂ) (k : Fin r) :
    woroEta i α k = if k.1 = 0 then star (α i) else if k = i then -1 else 0 := by
  rfl

/-- The subspace `V_i = span{|ξ⟩ ⊗ |ξ̄⟩ ⊗ |η_i⟩ : α_2, ..., α_r ∈ ℂ}` (Section 4, L641–644). -/
def woroVi {r : ℕ} (i : Fin r) : Submodule ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin r)) :=
  Submodule.span ℂ
    {v | ∃ α : Fin r → ℂ, v = tensorCoordEquiv r r (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEta i α)}

lemma woroVi_def {r : ℕ} (i : Fin r) :
    woroVi i = Submodule.span ℂ
      {v | ∃ α : Fin r → ℂ,
        v = tensorCoordEquiv r r (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEta i α)} := by
  rfl

/-- The spanning vectors `|ζ_j⟩ = ∑_k |j, k, k⟩` of `N_{id_r}ᗮ` (Section 4, L680–685). -/
def zetaVec (r : ℕ) (j : Fin r) : EuclideanSpace ℂ (Fin r × Fin r × Fin r) :=
  ∑ k : Fin r, EuclideanSpace.single (j, k, k) (1 : ℂ)

lemma zetaVec_def (r : ℕ) (j : Fin r) :
    zetaVec r j = ∑ k : Fin r, EuclideanSpace.single (j, k, k) (1 : ℂ) := by
  rfl

lemma woroVi_le_map_woronowiczSubspace_id {r : ℕ} {i : Fin r} (hi : i.1 ≠ 0) :
    woroVi i ≤
      (woronowiczSubspace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))).map
        (tensorCoordEquiv r r).toLinearMap := by
  rw [woroVi, Submodule.span_le]
  rintro v ⟨α, rfl⟩
  refine ⟨vecProj (woroXi r α) ⊗ₜ[ℂ] woroEta i α, ?_, rfl⟩
  rw [woronowiczSubspace_def]
  refine Submodule.subset_span ⟨vecProj (woroXi r α), woroEta i α, vecProj_posSemidef _, ?_, rfl⟩
  ext x
  simp only [ContinuousLinearMap.id_apply, Matrix.mulVec, dotProduct, vecProj_apply, Pi.zero_apply]
  let z0 : Fin r := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩
  have hne : z0 ≠ i := fun h ↦ hi (congr_arg Fin.val h).symm
  calc ∑ y : Fin r, woroXi r α x * star (woroXi r α y) * woroEta i α y
      = woroXi r α x * star (woroXi r α z0) * woroEta i α z0 +
          woroXi r α x * star (woroXi r α i) * woroEta i α i := by
        rw [← Finset.sum_subset (s₁ := {z0, i}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro y _ hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          have hy0 : y.1 ≠ 0 := fun h0 ↦ hy.1 (Fin.ext h0)
          simp [woroEta_apply, hy0, hy.2]
    _ = 0 := by
        simp [woroXi_apply, woroEta_apply, z0, hi]

private lemma finrank_span_pairwise_orthogonal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) (hne : ∀ a, v a ≠ 0) (horth : ∀ a b, a ≠ b → inner ℂ (v a) (v b) = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = Fintype.card ι :=
  finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth)

private lemma mem_woroVi_orthogonal_iff {r : ℕ} (hr : 2 ≤ r) {i : Fin r} (hi : i.1 ≠ 0)
    (v : EuclideanSpace ℂ (Fin r × Fin r × Fin r)) :
    v ∈ (woroVi i)ᗮ ↔
      (∀ x : Fin r, v (x, ⟨0, by omega⟩, ⟨0, by omega⟩) = v (x, i, i)) ∧
      (∀ x y : Fin r, y.1 ≠ 0 → v (x, y, ⟨0, by omega⟩) = 0) ∧
      (∀ x y : Fin r, y ≠ i → v (x, y, i) = 0) := by
  let z0 : Fin r := ⟨0, by omega⟩
  have hmem_iff : v ∈ (woroVi i)ᗮ ↔
      ∀ α : Fin r → ℂ,
        inner ℂ (tensorCoordEquiv r r (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEta i α)) v = 0 := by
    rw [woroVi, Submodule.mem_orthogonal]
    constructor
    · intro h α; exact h _ (Submodule.subset_span ⟨α, rfl⟩)
    · intro h u hu
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
        rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨α, rfl⟩; exact h α
  rw [hmem_iff]
  have hinner : ∀ α : Fin r → ℂ,
      inner ℂ (tensorCoordEquiv r r (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEta i α)) v =
        ∑ x : Fin r, ∑ y : Fin r,
          (star (woroXi r α x) * woroXi r α y * α i * v (x, y, z0) -
           star (woroXi r α x) * woroXi r α y * v (x, y, i)) := by
    intro α
    rw [PiLp.inner_apply]
    simp only [Fintype.sum_prod_type, tensorCoordEquiv_vecProj_tmul_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hne : z0 ≠ i := fun h ↦ hi (congr_arg Fin.val h).symm
    rw [← Finset.sum_subset (s₁ := {z0, i}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp only [woroEta_apply, z0, ↓reduceIte, hi, map_mul, map_neg, map_one, ← Complex.star_def,
        star_star]
      ring
    · intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hz0 : z.1 ≠ 0 := fun h0 ↦ hz.1 (Fin.ext h0)
      simp [woroEta_apply, hz0, hz.2]
  constructor
  · intro hv
    let degH : Fin r → (Fin r → ℕ) := fun y ↦ if y.1 = 0 then 0 else Pi.single y 1
    let mon0 : Fin r × Fin r → (Fin r → ℕ) × (Fin r → ℕ) :=
      fun p ↦ (degH p.2 + Pi.single i 1, degH p.1)
    let monI : Fin r × Fin r → (Fin r → ℕ) × (Fin r → ℕ) :=
      fun p ↦ (degH p.2, degH p.1)
    let S : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
      Finset.univ.image mon0 ∪ Finset.univ.image monI
    let coeff : (Fin r → ℕ) × (Fin r → ℕ) → ℂ := fun q ↦
      (∑ p : Fin r × Fin r, if mon0 p = q then v (p.1, p.2, z0) else 0) -
      (∑ p : Fin r × Fin r, if monI p = q then v (p.1, p.2, i) else 0)
    have hprod_degH : ∀ (α : Fin r → ℂ) (y : Fin r),
        ∏ k : Fin r, α k ^ degH y k = woroXi r α y := by
      intro α y
      by_cases hy : y.1 = 0
      · simp [degH, hy, woroXi_apply]
      · simp only [degH, hy, ↓reduceIte, woroXi_apply]
        rw [Finset.prod_eq_single y]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hprod_degH_star : ∀ (α : Fin r → ℂ) (x : Fin r),
        ∏ k : Fin r, star (α k) ^ degH x k = star (woroXi r α x) := by
      intro α x
      simpa [star_prod] using congr_arg star (hprod_degH α x)
    have hprod_mon0 : ∀ (α : Fin r → ℂ) (p : Fin r × Fin r),
        (∏ k : Fin r, α k ^ (mon0 p).1 k * star (α k) ^ (mon0 p).2 k) =
          star (woroXi r α p.1) * woroXi r α p.2 * α i := by
      intro α p
      rw [Finset.prod_mul_distrib, hprod_degH_star]
      simp only [mon0, Pi.add_apply, pow_add, Finset.prod_mul_distrib, hprod_degH]
      have hsingle : ∏ k : Fin r, α k ^ Pi.single i (1 : ℕ) k = α i := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsingle]
      ring
    have hprod_monI : ∀ (α : Fin r → ℂ) (p : Fin r × Fin r),
        (∏ k : Fin r, α k ^ (monI p).1 k * star (α k) ^ (monI p).2 k) =
          star (woroXi r α p.1) * woroXi r α p.2 := by
      intro α p
      rw [Finset.prod_mul_distrib, hprod_degH, hprod_degH_star, mul_comm]
    have hlin : ∀ α : Fin r → ℂ,
        ∑ q ∈ S, coeff q * (∏ k : Fin r, α k ^ q.1 k * star (α k) ^ q.2 k) = 0 := by
      intro α
      have hsum0 : ∑ q ∈ S,
          (∑ p : Fin r × Fin r, if mon0 p = q then v (p.1, p.2, z0) else 0) *
            (∏ k : Fin r, α k ^ q.1 k * star (α k) ^ q.2 k) =
          ∑ p : Fin r × Fin r,
            star (woroXi r α p.1) * woroXi r α p.2 * α i * v (p.1, p.2, z0) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single (mon0 p)]
        · simp only [↓reduceIte]; rw [hprod_mon0 α p, mul_comm]
        · intro q _ hq; simp [Ne.symm hq]
        · intro hnot
          exact (hnot (Finset.mem_union_left _ (Finset.mem_image_of_mem mon0
            (Finset.mem_univ p)))).elim
      have hsumI : ∑ q ∈ S,
          (∑ p : Fin r × Fin r, if monI p = q then v (p.1, p.2, i) else 0) *
            (∏ k : Fin r, α k ^ q.1 k * star (α k) ^ q.2 k) =
          ∑ p : Fin r × Fin r,
            star (woroXi r α p.1) * woroXi r α p.2 * v (p.1, p.2, i) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single (monI p)]
        · simp only [↓reduceIte]; rw [hprod_monI α p, mul_comm]
        · intro q _ hq; simp [Ne.symm hq]
        · intro hnot
          exact (hnot (Finset.mem_union_right _ (Finset.mem_image_of_mem monI
            (Finset.mem_univ p)))).elim
      simp_rw [coeff, sub_mul, Finset.sum_sub_distrib]
      rw [hsum0, hsumI, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      simpa [hinner α] using hv α
    have hcoeff0 := complex_monomial_linearIndependent S coeff hlin
    have hdegH_inj : Function.Injective degH := by
      intro a b hab
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (ha.trans hb.symm)
      · have := congr_fun hab b; simp [degH, ha, hb] at this
      · have := congr_fun hab a; simp [degH, ha, hb] at this
      · have := congr_fun hab a
        simp only [degH, ha, hb, ↓reduceIte, Pi.single_apply] at this
        by_contra hne; simp [hne] at this
    have hdegH_sum : ∀ y : Fin r, ∑ k : Fin r, degH y k = if y.1 = 0 then 0 else 1 := by
      intro y; by_cases hy : y.1 = 0 <;> simp [degH, hy]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hc := hcoeff0 (mon0 (x, z0))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem mon0 (Finset.mem_univ (x, z0))))
      have hs0 : (∑ p : Fin r × Fin r,
          if mon0 p = mon0 (x, z0) then v (p.1, p.2, z0) else 0) = v (x, z0, z0) := by
        rw [Finset.sum_eq_single (x, z0)]
        · simp
        · intro p _ hp
          have hne : mon0 p ≠ mon0 (x, z0) := fun heq ↦ hp (Prod.ext
            (hdegH_inj (congr_arg Prod.snd heq))
            (hdegH_inj (add_right_cancel (congr_arg Prod.fst heq))))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hsI : (∑ p : Fin r × Fin r,
          if monI p = mon0 (x, z0) then v (p.1, p.2, i) else 0) = v (x, i, i) := by
        rw [Finset.sum_eq_single (x, i)]
        · have heq : monI (x, i) = mon0 (x, z0) := by simp [monI, mon0, degH, z0, hi]
          simp [heq]
        · intro p _ hp
          have hne : monI p ≠ mon0 (x, z0) := fun heq ↦ by
            have h1 : p.1 = x := hdegH_inj (congr_arg Prod.snd heq)
            have h2 : degH p.2 = degH i := by
              simpa [monI, mon0, degH, z0, hi] using congr_arg Prod.fst heq
            exact hp (Prod.ext h1 (hdegH_inj h2))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [coeff, hs0, hsI, sub_eq_zero] at hc
      exact hc
    · intro x y hy
      have hc := hcoeff0 (mon0 (x, y))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem mon0 (Finset.mem_univ (x, y))))
      have hs0 : (∑ p : Fin r × Fin r,
          if mon0 p = mon0 (x, y) then v (p.1, p.2, z0) else 0) = v (x, y, z0) := by
        rw [Finset.sum_eq_single (x, y)]
        · simp
        · intro p _ hp
          have hne : mon0 p ≠ mon0 (x, y) := fun heq ↦ hp (Prod.ext
            (hdegH_inj (congr_arg Prod.snd heq))
            (hdegH_inj (add_right_cancel (congr_arg Prod.fst heq))))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hsI : (∑ p : Fin r × Fin r,
          if monI p = mon0 (x, y) then v (p.1, p.2, i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : monI p ≠ mon0 (x, y) := fun heq ↦ by
          have hsum := congr_arg (fun f : Fin r → ℕ ↦ ∑ k : Fin r, f k) (congr_arg Prod.fst heq)
          simp only [monI, mon0, Pi.add_apply, Finset.sum_add_distrib, hdegH_sum, hy,
            ↓reduceIte] at hsum
          have hs1 : ∑ k : Fin r, Pi.single i (1 : ℕ) k = 1 := by simp
          rw [hs1] at hsum
          split_ifs at hsum; omega
        simp [hne]
      simp only [coeff, hs0, hsI, sub_zero] at hc
      exact hc
    · intro x y hy
      have hc := hcoeff0 (monI (x, y))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem monI (Finset.mem_univ (x, y))))
      have hsI : (∑ p : Fin r × Fin r,
          if monI p = monI (x, y) then v (p.1, p.2, i) else 0) = v (x, y, i) := by
        rw [Finset.sum_eq_single (x, y)]
        · simp
        · intro p _ hp
          have hne : monI p ≠ monI (x, y) := fun heq ↦ hp (Prod.ext
            (hdegH_inj (congr_arg Prod.snd heq)) (hdegH_inj (congr_arg Prod.fst heq)))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hs0 : (∑ p : Fin r × Fin r,
          if mon0 p = monI (x, y) then v (p.1, p.2, z0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : mon0 p ≠ monI (x, y) := fun heq ↦ by
          have hfst := congr_arg Prod.fst heq
          by_cases hp2 : p.2.1 = 0
          · have hdeg : degH i = degH y := by simpa [mon0, monI, degH, hp2, hi] using hfst
            exact hy (hdegH_inj hdeg).symm
          · have hsum := congr_arg (fun f : Fin r → ℕ ↦ ∑ k : Fin r, f k) hfst
            simp only [mon0, monI, Pi.add_apply, Finset.sum_add_distrib, hdegH_sum, hp2,
              ↓reduceIte] at hsum
            have hs1 : ∑ k : Fin r, Pi.single i (1 : ℕ) k = 1 := by simp
            rw [hs1] at hsum
            split_ifs at hsum; omega
        simp [hne]
      simp only [coeff, hs0, hsI, zero_sub, neg_eq_zero] at hc
      exact hc
  · rintro ⟨heq, h0, hi0⟩ α
    rw [hinner α]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hsum0 : ∑ y : Fin r, star (woroXi r α x) * woroXi r α y * α i * v (x, y, z0) =
        star (woroXi r α x) * α i * v (x, z0, z0) := by
      rw [Finset.sum_eq_single z0]
      · simp [woroXi_apply, z0]
      · intro y _ hy
        have hy0 : y.1 ≠ 0 := fun h ↦ hy (Fin.ext h)
        rw [h0 x y hy0, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hsumI : ∑ y : Fin r, star (woroXi r α x) * woroXi r α y * v (x, y, i) =
        star (woroXi r α x) * α i * v (x, i, i) := by
      rw [Finset.sum_eq_single i]
      · simp [woroXi_apply, hi]
      · intro y _ hy; rw [hi0 x y hy, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Finset.sum_sub_distrib, hsum0, hsumI, heq x, sub_self]

/-- Orthogonal complement `V_iᗮ` spanned by `{|j,0,0⟩ + |j,i,i⟩}` and `{|x,y,z⟩ : z ≠ 0, i}`
(Section 4, eq. `vector`, L658–666). -/
theorem woroVi_orthogonal_eq {r : ℕ} (hr : 2 ≤ r) {i : Fin r} (hi : i.1 ≠ 0) :
    (woroVi i)ᗮ =
      Submodule.span ℂ
        ({v | ∃ j : Fin r,
            v = EuclideanSpace.single (j, ⟨0, by omega⟩, ⟨0, by omega⟩) (1 : ℂ) +
                EuclideanSpace.single (j, i, i) (1 : ℂ)} ∪
         {v | ∃ (x y z : Fin r), z.1 ≠ 0 ∧ z ≠ i ∧
            v = EuclideanSpace.single (x, y, z) (1 : ℂ)}) := by
  let z0 : Fin r := ⟨0, by omega⟩
  have hz0_ne : z0 ≠ i := fun h ↦ hi (congr_arg Fin.val h).symm
  apply le_antisymm
  · intro v hv
    obtain ⟨heq, h0, hi0⟩ := (mem_woroVi_orthogonal_iff hr hi v).mp hv
    have hdecomp : v =
        (∑ j : Fin r, v (j, z0, z0) •
          (EuclideanSpace.single (j, z0, z0) (1 : ℂ) +
           EuclideanSpace.single (j, i, i) (1 : ℂ))) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r × Fin r ↦ p.2.2.1 ≠ 0 ∧ p.2.2 ≠ i),
          v p • EuclideanSpace.single p (1 : ℂ) := by
      ext ⟨x, y, z⟩
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, Prod.mk.injEq]
      by_cases hz : z.1 = 0
      · have hzz0 : z = z0 := Fin.ext hz
        subst z
        have h2 : ∑ p ∈ Finset.univ.filter
            (fun p : Fin r × Fin r × Fin r ↦ p.2.2.1 ≠ 0 ∧ p.2.2 ≠ i),
            v p * (if (x, y, z0) = p then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp0 := (Finset.mem_filter.mp hp).2.1
          have hne : (x, y, z0) ≠ p := fun h ↦ hp0 (by rw [← h])
          simp [hne]
        rw [h2, add_zero]
        by_cases hy : y.1 = 0
        · have hyz0 : y = z0 := Fin.ext hy
          subst y
          rw [Finset.sum_eq_single x]
          · simp [hz0_ne]
          · intro j _ hj; simp [Ne.symm hj]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [h0 x y hy]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hyz : y ≠ z0 := fun h ↦ hy (congr_arg Fin.val h)
          simp [hyz, hz0_ne]
      · by_cases hzi : z = i
        · subst z
          have h2 : ∑ p ∈ Finset.univ.filter
              (fun p : Fin r × Fin r × Fin r ↦ p.2.2.1 ≠ 0 ∧ p.2.2 ≠ i),
              v p * (if (x, y, i) = p then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hpi := (Finset.mem_filter.mp hp).2.2
            have hne : (x, y, i) ≠ p := fun h ↦ hpi (by rw [← h])
            simp [hne]
          rw [h2, add_zero]
          by_cases hyi : y = i
          · subst y
            rw [Finset.sum_eq_single x]
            · simp only [hz0_ne.symm, and_false, ↓reduceIte, zero_add, and_self, mul_one]
              exact (heq x).symm
            · intro j _ hj; simp [Ne.symm hj]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · rw [hi0 x y hyi]
            symm
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [hz0_ne.symm, hyi]
        · have h1 : ∑ j : Fin r, v (j, z0, z0) *
              ((if x = j ∧ y = z0 ∧ z = z0 then (1 : ℂ) else 0) +
               (if x = j ∧ y = i ∧ z = i then (1 : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hzz0 : z ≠ z0 := fun h ↦ hz (congr_arg Fin.val h)
            simp [hzz0, hzi]
          rw [h1, zero_add]
          rw [Finset.sum_eq_single (x, y, z)]
          · simp
          · intro p _ hp; simp [Ne.symm hp]
          · intro hnot
            exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hzi⟩)).elim
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨j, rfl⟩)))
      (Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr ⟨p.1, p.2.1, p.2.2,
          (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, rfl⟩)))
  · rw [Submodule.span_le]
    rintro v (⟨j, rfl⟩ | ⟨x, y, z, hz0, hzi, rfl⟩)
    · change _ ∈ (woroVi i)ᗮ
      rw [mem_woroVi_orthogonal_iff hr hi]
      refine ⟨fun x ↦ ?_, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
      · change ((EuclideanSpace.single (j, z0, z0) (1 : ℂ) +
            EuclideanSpace.single (j, i, i) (1 : ℂ)) (x, z0, z0)) =
          ((EuclideanSpace.single (j, z0, z0) (1 : ℂ) +
            EuclideanSpace.single (j, i, i) (1 : ℂ)) (x, i, i))
        simp [hz0_ne, hz0_ne.symm]
      · change ((EuclideanSpace.single (j, z0, z0) (1 : ℂ) +
            EuclideanSpace.single (j, i, i) (1 : ℂ)) (x, y, z0)) = 0
        have hyz : y ≠ z0 := fun h ↦ hy (congr_arg Fin.val h)
        simp [hyz, hz0_ne]
      · change ((EuclideanSpace.single (j, z0, z0) (1 : ℂ) +
            EuclideanSpace.single (j, i, i) (1 : ℂ)) (x, y, i)) = 0
        simp [hz0_ne.symm, hy]
    · change _ ∈ (woroVi i)ᗮ
      rw [mem_woroVi_orthogonal_iff hr hi]
      have hzz0 : z ≠ z0 := fun h ↦ hz0 (congr_arg Fin.val h)
      refine ⟨fun a ↦ ?_, fun a b _ ↦ ?_, fun a b _ ↦ ?_⟩
      · change EuclideanSpace.single (x, y, z) (1 : ℂ) (a, z0, z0) =
          EuclideanSpace.single (x, y, z) (1 : ℂ) (a, i, i)
        simp [hzz0.symm, Ne.symm hzi]
      · change EuclideanSpace.single (x, y, z) (1 : ℂ) (a, b, z0) = 0
        simp [hzz0.symm]
      · simp [Ne.symm hzi]

/-- Dimension of `V_i`: `dim V_i = r (2r - 1)` for `r ≥ 2` and `i ≠ 0` (Section 4, L654–657). -/
theorem finrank_woroVi_id {r : ℕ} (hr : 2 ≤ r) {i : Fin r} (hi : i.1 ≠ 0) :
    Module.finrank ℂ (woroVi i) = r * (2 * r - 1) := by
  let z0 : Fin r := ⟨0, by omega⟩
  have hz0_ne : z0 ≠ i := fun h ↦ hi (congr_arg Fin.val h).symm
  let Z : Finset (Fin r) := Finset.univ.filter fun z : Fin r ↦ z.1 ≠ 0 ∧ z ≠ i
  have hZ_card : Z.card = r - 2 := by
    have hcomp : Z = Finset.univ \ {z0, i} := by
      ext z
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congr_arg Fin.val h), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Fin.ext h), h2⟩⟩
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hz0_ne, Finset.card_fin]
  let idx := Fin r ⊕ (Fin r × Fin r × Z)
  let fam : idx → EuclideanSpace ℂ (Fin r × Fin r × Fin r) := Sum.elim
    (fun j ↦ EuclideanSpace.single (j, z0, z0) (1 : ℂ) + EuclideanSpace.single (j, i, i) (1 : ℂ))
    (fun p ↦ EuclideanSpace.single (p.1, p.2.1, p.2.2.1) (1 : ℂ))
  have hspan : (woroVi i)ᗮ = Submodule.span ℂ (Set.range fam) := by
    rw [woroVi_orthogonal_eq hr hi]
    congr 1
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨x, y, z, hz0, hzi, rfl⟩)
      · exact ⟨Sum.inl j, rfl⟩
      · exact ⟨Sum.inr (x, y, ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0, hzi⟩⟩), rfl⟩
    · rintro ⟨a, rfl⟩
      cases a with
      | inl j => exact Or.inl ⟨j, rfl⟩
      | inr p =>
        exact Or.inr ⟨p.1, p.2.1, p.2.2.1, (Finset.mem_filter.mp p.2.2.2).2.1,
          (Finset.mem_filter.mp p.2.2.2).2.2, rfl⟩
  have hne : ∀ a : idx, fam a ≠ 0 := by
    rintro (j | ⟨x, y, ⟨z, hz⟩⟩) heq
    · have h := congr_fun (congr_arg WithLp.ofLp heq) (j, z0, z0)
      simp [fam, hz0_ne] at h
    · have h := congr_fun (congr_arg WithLp.ofLp heq) (x, y, z)
      simp [fam] at h
  have horth : ∀ a b : idx, a ≠ b → inner ℂ (fam a) (fam b) = 0 := by
    intro a b hab
    cases a with
    | inl j₁ =>
      cases b with
      | inl j₂ =>
        have hj : j₁ ≠ j₂ := fun h ↦ hab (congr_arg Sum.inl h)
        simp [fam, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left, hj]
      | inr p =>
        rcases p with ⟨x, y, ⟨z, hz⟩⟩
        have h1 : z ≠ z0 := fun h ↦ (Finset.mem_filter.mp hz).2.1 (congr_arg Fin.val h)
        have h2 : z ≠ i := (Finset.mem_filter.mp hz).2.2
        simp [fam, inner_add_left, EuclideanSpace.inner_single_left, h1.symm, h2.symm]
    | inr p =>
      rcases p with ⟨x, y, ⟨z, hz⟩⟩
      cases b with
      | inl j =>
        have h1 : z ≠ z0 := fun h ↦ (Finset.mem_filter.mp hz).2.1 (congr_arg Fin.val h)
        have h2 : z ≠ i := (Finset.mem_filter.mp hz).2.2
        simp [fam, inner_add_right, EuclideanSpace.inner_single_left, h1, h2]
      | inr q =>
        rcases q with ⟨x', y', ⟨z', hz'⟩⟩
        have hpq : (x, y, z) ≠ (x', y', z') := fun h ↦ hab (by cases h; rfl)
        simp [fam, EuclideanSpace.inner_single_left, hpq]
  have hfin_orth : Module.finrank ℂ (woroVi i)ᗮ = r + r * r * (r - 2) := by
    rw [hspan, finrank_span_pairwise_orthogonal fam hne horth]
    simp [idx, Fintype.card_sum, Fintype.card_prod, hZ_card, mul_assoc]
  have htot := Submodule.finrank_add_finrank_orthogonal (woroVi i)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin r)) = r * r * r := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hdim, hfin_orth] at htot
  have hmul : r * (2 * r - 1) + (r + r * r * (r - 2)) = r * r * r := by
    zify [show 1 ≤ 2 * r by omega, show 2 ≤ r by omega]
    ring
  omega

/-- Intersection of orthogonal complements `⋂_{i ≠ 0} V_iᗮ = span {|ζ_1⟩, ..., |ζ_r⟩}`
(Section 4, L678–691). -/
theorem iInf_woroVi_orthogonal_eq {r : ℕ} (hr : 2 ≤ r) :
    (⨅ (i : Fin r) (_ : i.1 ≠ 0), (woroVi i)ᗮ) = Submodule.span ℂ (Set.range (zetaVec r)) := by
  let z0 : Fin r := ⟨0, by omega⟩
  apply le_antisymm
  · intro v hv
    have hmem : ∀ (i : Fin r), i.1 ≠ 0 → v ∈ (woroVi i)ᗮ := fun i hi ↦ by
      rw [Submodule.mem_iInf] at hv
      have hvi := hv i
      rw [Submodule.mem_iInf] at hvi
      exact hvi hi
    have hdecomp : v = ∑ j : Fin r, v (j, z0, z0) • zetaVec r j := by
      ext ⟨x, y, z⟩
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        zetaVec, PiLp.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single z]
        · by_cases hyz : y = z
          · subst y
            by_cases hz0 : z.1 = 0
            · have hz_eq : z = z0 := Fin.ext hz0
              simp [hz_eq]
            · have heq := ((mem_woroVi_orthogonal_iff hr hz0 v).mp (hmem z hz0)).1 x
              simpa [z0] using heq.symm
          · simp only [true_and, hyz, false_and, ↓reduceIte, mul_zero]
            by_cases hz0 : z.1 = 0
            · have hz_eq : z = z0 := Fin.ext hz0
              subst z
              have hy0 : y.1 ≠ 0 := fun h ↦ hyz (Fin.ext h)
              let i1 : Fin r := ⟨1, by omega⟩
              have hi1 : i1.1 ≠ 0 := by simp [i1]
              exact ((mem_woroVi_orthogonal_iff hr hi1 v).mp (hmem i1 hi1)).2.1 x y hy0
            · exact ((mem_woroVi_orthogonal_iff hr hz0 v).mp (hmem z hz0)).2.2 x y hyz
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro j _ hj
        have h0 : ∑ k : Fin r, (if x = j ∧ y = k ∧ z = k then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]
        rw [h0, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro v ⟨j, rfl⟩
    change zetaVec r j ∈ ⨅ (i : Fin r) (_ : i.1 ≠ 0), (woroVi i)ᗮ
    rw [Submodule.mem_iInf]
    intro i
    rw [Submodule.mem_iInf]
    intro hi
    rw [mem_woroVi_orthogonal_iff hr hi]
    have hval : ∀ x y z : Fin r, zetaVec r j (x, y, z) = if x = j ∧ y = z then 1 else 0 := by
      intro x y z
      simp only [zetaVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single z]
      · by_cases h1 : x = j <;> by_cases h2 : y = z <;> simp [h1, h2]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    refine ⟨fun x ↦ by simp [hval], fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
    · change zetaVec r j (x, y, z0) = 0
      have hyz : y ≠ z0 := fun h ↦ hy (congr_arg Fin.val h)
      simp [hval, hyz]
    · simp [hval, hy]

private lemma woronowiczHat_id_eq_inner_zetaVec {r : ℕ}
    (t : Matrix (Fin r) (Fin r) ℂ ⊗[ℂ] (Fin r → ℂ)) (j : Fin r) :
    woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)) t j =
      inner ℂ (zetaVec r j) (tensorCoordEquiv r r t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a η =>
    simp only [woronowiczHat_tmul, ContinuousLinearMap.id_apply, Matrix.mulVec, dotProduct,
      zetaVec, sum_inner, EuclideanSpace.inner_single_left, tensorCoordEquiv_tmul_apply,
      map_one, one_mul]
  | add x y hx hy => simp [hx, hy, inner_add_right]

private lemma map_ker_woronowiczHat_id_eq_orthogonal (r : ℕ) :
    (LinearMap.ker (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))).map
        (tensorCoordEquiv r r).toLinearMap =
      (Submodule.span ℂ (Set.range (zetaVec r)))ᗮ := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
      rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    change inner ℂ (zetaVec r j) (tensorCoordEquiv r r t) = 0
    rw [← woronowiczHat_id_eq_inner_zetaVec]
    exact congr_fun (LinearMap.mem_ker.mp ht) j
  · intro hv
    refine ⟨(tensorCoordEquiv r r).symm v, ?_, (tensorCoordEquiv r r).apply_symm_apply v⟩
    change (tensorCoordEquiv r r).symm v ∈
      LinearMap.ker (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))
    rw [LinearMap.mem_ker]
    ext j
    rw [woronowiczHat_id_eq_inner_zetaVec, (tensorCoordEquiv r r).apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).mp hv (zetaVec r j) (Submodule.subset_span ⟨j, rfl⟩)

private lemma finrank_span_zetaVec (r : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (zetaVec r))) = r := by
  by_cases hr : r = 0
  · subst hr
    have hbot : Submodule.span ℂ (Set.range (zetaVec 0)) = ⊥ :=
      Submodule.eq_bot_of_subsingleton
    rw [hbot, finrank_bot]
  · have hne : ∀ j : Fin r, zetaVec r j ≠ 0 := by
      intro j heq
      let z0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      have h := congr_fun (congr_arg WithLp.ofLp heq) (j, z0, z0)
      simp only [zetaVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Prod.mk.injEq,
        PiLp.zero_apply] at h
      rw [Finset.sum_eq_single z0] at h
      · simp at h
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have horth : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → inner ℂ (zetaVec r j₁) (zetaVec r j₂) = 0 := by
      intro j₁ j₂ hj
      simp only [zetaVec, inner_sum, sum_inner, EuclideanSpace.inner_single_left,
        PiLp.single_apply, Prod.mk.injEq]
      refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hj]
    rw [finrank_span_pairwise_orthogonal (zetaVec r) hne horth, Fintype.card_fin]

/-- Dimension of `ker id̂_r`: `dim (ker id̂_r) = r^3 - r` (Section 4, L692). -/
theorem finrank_ker_woronowiczHat_id (r : ℕ) :
    Module.finrank ℂ
        (LinearMap.ker (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))) =
      r ^ 3 - r := by
  have heq : Module.finrank ℂ
      (LinearMap.ker (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))) =
      Module.finrank ℂ ((LinearMap.ker
        (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))).map
        (tensorCoordEquiv r r).toLinearMap) :=
    (Submodule.equivMapOfInjective _ (tensorCoordEquiv r r).injective _).finrank_eq
  rw [heq, map_ker_woronowiczHat_id_eq_orthogonal]
  have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (Set.range (zetaVec r)))
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin r)) = r ^ 3 := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [finrank_span_zetaVec, hdim] at htot
  omega

/-- Equality `ker id̂_r = N_{id_r}` for all `r : ℕ` (Section 4, L688–692). -/
theorem ker_woronowiczHat_id_eq_subspace (r : ℕ) :
    LinearMap.ker (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))) =
      woronowiczSubspace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)) := by
  symm
  apply le_antisymm (woronowiczSubspace_le_ker_woronowiczHat _)
  by_cases hr : 2 ≤ r
  · have hle_map :
        (LinearMap.ker (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))).map
            (tensorCoordEquiv r r).toLinearMap ≤
          (woronowiczSubspace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))).map
            (tensorCoordEquiv r r).toLinearMap := by
      have horth_le :
          ((woronowiczSubspace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))).map
              (tensorCoordEquiv r r).toLinearMap)ᗮ ≤
            Submodule.span ℂ (Set.range (zetaVec r)) := by
        rw [← iInf_woroVi_orthogonal_eq hr]
        refine le_iInf fun i ↦ le_iInf fun hi ↦ ?_
        exact Submodule.orthogonal_le (woroVi_le_map_woronowiczSubspace_id hi)
      rw [map_ker_woronowiczHat_id_eq_orthogonal]
      calc (Submodule.span ℂ (Set.range (zetaVec r)))ᗮ
          ≤ (((woronowiczSubspace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))).map
              (tensorCoordEquiv r r).toLinearMap)ᗮ)ᗮ := Submodule.orthogonal_le horth_le
        _ = (woronowiczSubspace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))).map
              (tensorCoordEquiv r r).toLinearMap := Submodule.orthogonal_orthogonal _
    intro t ht
    have hmem := hle_map ⟨t, ht, rfl⟩
    rcases hmem with ⟨t', ht', heq⟩
    rwa [← (tensorCoordEquiv r r).injective heq]
  · have hfin0 : Module.finrank ℂ
        (LinearMap.ker (woronowiczHat
          (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))) = 0 := by
      rw [finrank_ker_woronowiczHat_id]
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    have hbot : LinearMap.ker
        (woronowiczHat (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))) = ⊥ :=
      Submodule.finrank_eq_zero.mp hfin0
    rw [hbot]
    exact bot_le

/-- Dimension of `N_{id_r}`: `dim N_{id_r} = r^3 - r` (Section 4, L692). -/
theorem finrank_woronowiczSubspace_id (r : ℕ) :
    Module.finrank ℂ
        (woronowiczSubspace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))) =
      r ^ 3 - r := by
  rw [← ker_woronowiczHat_id_eq_subspace, finrank_ker_woronowiczHat_id]

/-- The identity map `id_r : M_r → M_r` is unital. -/
theorem isUnitalMap_id (r : ℕ) :
    IsUnitalMap (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)) := by
  rw [isUnitalMap_def]
  rfl

/-- The identity map `id_r : M_r → M_r` is irreducible (its range `M_r` has trivial commutant). -/
theorem isIrreducibleMap_id (r : ℕ) :
    IsIrreducibleMap (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)) := by
  rw [isIrreducibleMap_def]
  intro X hX
  by_cases hr : r = 0
  · subst hr
    refine ⟨0, ?_⟩
    ext i
    exact Fin.elim0 i
  · let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    refine ⟨X i0 i0, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hc := congr_fun (congr_fun (hX (Matrix.single i i0 1)) i) i0
      simpa [Matrix.mul_apply, Matrix.single] using hc
    · have hc := congr_fun (congr_fun (hX (Matrix.single j j 1)) i) j
      simpa [Matrix.mul_apply, Matrix.single, hij, Ne.symm hij] using hc

/-- Exposedness of `id_r : M_r → M_r` via Woronowicz's method (Section 4, L693). -/
theorem isExposedPositiveMap_id_via_woronowicz (r : ℕ) :
    IsExposedPositiveMap (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)) :=
  theorem_woronowicz (isPositiveMap_id r) (isUnitalMap_id r) (isIrreducibleMap_id r)
    (ker_woronowiczHat_id_eq_subspace r)

/-- Alternative Section 4 proof of Theorem 3.4: `Ad_s : M_m → M_n` is exposed via Woronowicz's
method. -/
theorem theorem_ad_exposed_via_woronowicz {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) :
    IsExposedPositiveMap (adMap s) :=
  isExposedPositiveMap_adMap_of_id_exposed s (isExposedPositiveMap_id_via_woronowicz s.rank)

/-- Alternative Section 4 proof of Theorem 3.4: `Ad_s ∘ t : M_m → M_n` is exposed via Woronowicz's
method. -/
theorem theorem_ad_comp_transpose_exposed_via_woronowicz {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) :
    IsExposedPositiveMap ((adMap s).comp (transposeMap m)) :=
  isExposedPositiveMap_adMap_comp_transpose_of_id_exposed s
    (isExposedPositiveMap_id_via_woronowicz s.rank)

end

end

end Papers.arxiv_2301_05788
