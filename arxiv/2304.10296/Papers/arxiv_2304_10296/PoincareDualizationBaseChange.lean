module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.BaseChange
public import Papers.arxiv_2304_10296.PoincareDualization

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Canonical Maps, Volume Class, and Base-Change Morphism `i ⊕ Φ` on `P_n^K(A)` (Section 3.3)

This module constructs the canonical functoriality and volume-class infrastructure on the
`n`-th Poincaré dualization `P_n^K(A) = A ⊕ D_n A` (`arXiv:2304.10296`, Section 3.3):

1. **Canonical inclusion and projection (`poincareDualizationInl`, `poincareDualizationFst`)**:
   DG algebra homomorphisms `A → P_n^K(A) → A` splitting the identity on `A`.
2. **Connectedness and volume class (`IsConnectedGradedAlgebra`, `volumeClass`,
   `volumeClass_ne_zero`)**:
   when `A` is a non-trivial connected graded `K`-algebra, `P_n^K(A)` possesses a non-zero
   top-degree volume class `[ω_A] ∈ H^n(P_n^K(A))`.
3. **Base-change morphism `i ⊕ Φ` (`poincareDualizationBaseChangeHom`,
   `poincareDualizationBaseChangeCohomologyMap`,
   `poincareDualizationBaseChangeCohomologyMap_volumeClass`)**:
   for any field extension `K ⊂ F`, the map `i ⊕ Φ : P_n^K(A) → P_n^F(F ⊗_K A)` defined by
   `Φ(φ)(u ⊗ a) = u * algebraMap K F (φ(a))` is a graded `K`-CDGA homomorphism sending `[ω_A]`
   to `[ω_{F ⊗_K A}]`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2304_10296

section CanonicalMaps

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- Canonical inclusion `a ↦ (a, 0)` from `A` into `P_n(A)` (`arXiv:2304.10296`, Section 3.3). -/
noncomputable def poincareDualizationInl {dA : A →ₗ[R] A}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    TauCeti.DGAlgHom hA (isDGAlgebra_poincareDualization hA n) where
  toGradedAlgHom :=
    { toAlgHom :=
        { toFun := fun a ↦ ⟨a, 0⟩
          map_one' := rfl
          map_mul' := fun a b ↦ by
            have hdual : (0 : ShiftedDualComplex 𝒜 n) = dualActLeft a 0 + dualActRight 0 b := by
              rw [dualActLeft_zero_right, dualActRight_zero_left, add_zero]
            exact PoincareDualization.ext rfl hdual
          map_zero' := rfl
          map_add' := fun _ _ ↦
            PoincareDualization.ext rfl (add_zero (0 : ShiftedDualComplex 𝒜 n)).symm
          commutes' := fun _ ↦ rfl }
      map_mem := fun hx ↦ ⟨hx, fun _ _ ↦ rfl⟩ }
  map_d' a := PoincareDualization.ext rfl (map_zero (shiftedDualDiff hA n))

lemma poincareDualizationInl_apply {dA : A →ₗ[R] A}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) (a : A) :
    poincareDualizationInl hA n a = ⟨a, 0⟩ := rfl

/-- Canonical projection `(a, φ) ↦ a` from `P_n(A)` onto `A` (`arXiv:2304.10296`, Section 3.3). -/
noncomputable def poincareDualizationFst {dA : A →ₗ[R] A}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    TauCeti.DGAlgHom (isDGAlgebra_poincareDualization hA n) hA where
  toGradedAlgHom :=
    { toAlgHom :=
        { toFun := fun x ↦ x.alg
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      map_mem := fun hx ↦ hx.1 }
  map_d' _ := rfl

lemma poincareDualizationFst_comp_inl {dA : A →ₗ[R] A}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    (poincareDualizationFst hA n).comp (poincareDualizationInl hA n) = TauCeti.DGAlgHom.id hA := by
  ext a
  rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply]
  rfl

end CanonicalMaps

section ConnectedAndVolume

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜]

/-- A `ℤ`-graded `K`-algebra `A` is *connected* (`arXiv:2304.10296`, Section 3.3) if `𝒜 k = 0`
for all `k < 0` and `𝒜 0 = K · 1`. -/
def IsConnectedGradedAlgebra : Prop :=
  (∀ k < 0, 𝒜 k = ⊥) ∧ (∀ x ∈ 𝒜 0, ∃ c : K, algebraMap K A c = x)

variable {𝒜}

/-- The canonical isomorphism `𝒜 0 ≃ₗ[K] K` for a non-trivial connected graded `K`-algebra. -/
noncomputable def connectedDegreeZeroEquiv [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜) :
    𝒜 0 ≃ₗ[K] K :=
  (LinearEquiv.ofBijective
    { toFun := fun c : K ↦ (⟨algebraMap K A c, SetLike.algebraMap_mem_graded 𝒜 c⟩ : 𝒜 0)
      map_add' := fun c₁ c₂ ↦ by ext; exact map_add (algebraMap K A) c₁ c₂
      map_smul' := fun c₁ c₂ ↦ by ext; simp [Algebra.smul_def] }
    ⟨fun c₁ c₂ h ↦ RingHom.injective (algebraMap K A) (congrArg Subtype.val h),
     fun x ↦ by
       obtain ⟨c, hc⟩ := hconn.2 x.1 x.2
       exact ⟨c, Subtype.ext hc⟩⟩).symm

@[simp]
lemma connectedDegreeZeroEquiv_algebraMap [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    (c : K) :
    connectedDegreeZeroEquiv hconn ⟨algebraMap K A c, SetLike.algebraMap_mem_graded 𝒜 c⟩ = c :=
  LinearEquiv.symm_apply_apply _ c

@[simp]
lemma connectedDegreeZeroEquiv_one [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜) :
    connectedDegreeZeroEquiv hconn ⟨1, SetLike.one_mem_graded 𝒜⟩ = 1 := by
  have h1 : (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) =
      ⟨algebraMap K A 1, SetLike.algebraMap_mem_graded 𝒜 1⟩ := by ext; simp
  rw [h1, connectedDegreeZeroEquiv_algebraMap]

/-- The volume functional in `(D_n A)^n = (𝒜 (n - n))^\vee` induced by `𝒜 0 ≃ₗ[K] K`. -/
noncomputable def volumeFunctional [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜) (n : ℤ) :
    𝒜 (n - n) →ₗ[K] K :=
  (connectedDegreeZeroEquiv hconn).toLinearMap.comp
    (LinearEquiv.ofEq (𝒜 (n - n)) (𝒜 0) (by rw [sub_self])).toLinearMap

lemma volumeFunctional_def [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜) (n : ℤ) :
    volumeFunctional hconn n =
      (connectedDegreeZeroEquiv hconn).toLinearMap.comp
        (LinearEquiv.ofEq (𝒜 (n - n)) (𝒜 0) (by rw [sub_self])).toLinearMap := rfl

private lemma volumeFunctional_algebraMap [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    (n : ℤ) (c : K) :
    volumeFunctional hconn n ⟨algebraMap K A c, by
      have hmem := SetLike.algebraMap_mem_graded 𝒜 c
      rwa [← sub_self n] at hmem⟩ = c := by
  dsimp [volumeFunctional]
  exact connectedDegreeZeroEquiv_algebraMap hconn c

/-- The volume cocycle `ω_A ∈ (D_n A)^n ⊂ P_n^K(A)^n` (`arXiv:2304.10296`, Section 3.3). -/
noncomputable def volumeElement [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜) (n : ℤ) :
    PoincareDualization 𝒜 n :=
  ⟨0, DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) n (volumeFunctional hconn n)⟩

lemma volumeElement_def [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜) (n : ℤ) :
    volumeElement hconn n =
      ⟨0, DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) n (volumeFunctional hconn n)⟩ := rfl

lemma volumeElement_mem_grading [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜) (n : ℤ) :
    volumeElement hconn n ∈ poincareDualizationGrading 𝒜 n n :=
  ⟨zero_mem _, fun _ hm ↦ DirectSum.of_eq_of_ne _ _ _ hm⟩

lemma poincareDualizationDiff_volumeElement [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) (n : ℤ) :
    poincareDualizationDiff hA n (volumeElement hconn n) = 0 := by
  have hdual : shiftedDualDiff hA n
      (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) n (volumeFunctional hconn n)) = 0 := by
    rw [shiftedDualDiff_of, ← map_zero (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (n + 1))]
    congr 1
    ext b
    have hneg : n - (n + 1) = -1 := by omega
    have hb0 : b.1 = 0 := by
      have hbmem : b.1 ∈ 𝒜 (-1) := hneg ▸ b.2
      rw [hconn.1 (-1) (by omega), Submodule.mem_bot] at hbmem
      exact hbmem
    rw [dualDiffHom_apply]
    have hd0 : (⟨dA b.1, by
        have hdeg := hA.map_mem b.2
        have hidx : n - (n + 1) + 1 = n - n := by omega
        rwa [hidx] at hdeg⟩ : 𝒜 (n - n)) = 0 := by
      apply Subtype.ext
      change dA b.1 = 0
      rw [hb0, map_zero]
    rw [hd0, map_zero, mul_zero]
    rfl
  exact PoincareDualization.ext (map_zero dA) hdual

/-- The volume cohomology class `[ω_A] ∈ H^n(P_n^K(A))` (`arXiv:2304.10296`, Section 3.3). -/
noncomputable def volumeClass [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    (isDGAlgebra_poincareDualization hA n).Cohomology :=
  Ideal.Quotient.mk (isDGAlgebra_poincareDualization hA n).boundaries.asIdeal
    ⟨volumeElement hconn n,
      (isDGAlgebra_poincareDualization hA n).mem_cycles.mpr
        (poincareDualizationDiff_volumeElement hconn hA n)⟩

/-- The volume class `[ω_A] ∈ H^n(P_n^K(A))` is non-zero (`arXiv:2304.10296`, Section 3.3). -/
theorem volumeClass_ne_zero [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    volumeClass hconn hA n ≠ 0 := by
  intro hzero
  rw [volumeClass, (isDGAlgebra_poincareDualization hA n).quotientMk_eq_zero_iff,
    (isDGAlgebra_poincareDualization hA n).mem_boundaries] at hzero
  obtain ⟨y, hy⟩ := hzero
  have hdual : shiftedDualDiff hA n y.dual n = volumeFunctional hconn n := by
    have h1 : (poincareDualizationDiff hA n y).dual n =
        (volumeElement hconn n).dual n := congrArg (fun z : PoincareDualization 𝒜 n ↦ z.dual n) hy
    simpa [poincareDualizationDiff_apply, volumeElement] using h1
  classical
  have hy_decomp : y.dual = ∑ k ∈ y.dual.support,
      DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (y.dual k) :=
    (DirectSum.sum_support_of y.dual).symm
  rw [hy_decomp, map_sum, DirectSum.sum_apply] at hdual
  have hsum_eq : ∑ k ∈ y.dual.support,
      shiftedDualDiff hA n (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (y.dual k)) n =
      shiftedDualDiff hA n
        (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (n - 1) (y.dual (n - 1))) n := by
    by_cases hmem : n - 1 ∈ y.dual.support
    · rw [Finset.sum_eq_single (n - 1)]
      · intro k _ hk
        rw [shiftedDualDiff_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · rw [DFinsupp.notMem_support_iff] at hmem
        rw [hmem, map_zero, map_zero, DirectSum.zero_apply]
      · intro k hk
        have hk_ne : k ≠ n - 1 := fun h ↦ hmem (h ▸ hk)
        rw [shiftedDualDiff_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
  rw [hsum_eq, shiftedDualDiff_of] at hdual
  have hidx : n - 1 + 1 = n := by omega
  have heval0 (b : 𝒜 (n - n)) :
      dualDiffHom hA n (n - 1) (y.dual (n - 1)) ⟨b.1, by convert b.2 using 2; omega⟩ =
        volumeFunctional hconn n b := by
    have hof (r₁ r₂ : ℤ) (hr : r₁ = r₂) (ψ : 𝒜 (n - r₁) →ₗ[K] K) (x : 𝒜 (n - r₂)) :
        DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) r₁ ψ r₂ x = ψ ⟨x.1, hr ▸ x.2⟩ := by
      subst hr; simp
    have h1 := congrArg (fun φ : 𝒜 (n - n) →ₗ[K] K ↦ φ b) hdual
    rw [hof (n - 1 + 1) n hidx (dualDiffHom hA n (n - 1) (y.dual (n - 1))) b] at h1
    exact h1
  have hone_mem : (1 : A) ∈ 𝒜 (n - n) := by
    have h1 := SetLike.one_mem_graded 𝒜
    rwa [← sub_self n] at h1
  have heval := heval0 ⟨1, hone_mem⟩
  have hd1 : (⟨dA 1, by
      have hdeg := hA.map_mem hone_mem
      have hidx1 : n - n + 1 = n - (n - 1) := by omega
      rwa [hidx1] at hdeg⟩ : 𝒜 (n - (n - 1))) = 0 := by
    ext
    have hleib := hA.leibniz (SetLike.one_mem_graded 𝒜) (1 : A)
    simp only [mul_one, one_mul, Int.negOnePow_zero, one_smul] at hleib
    have hsub := congrArg (fun x ↦ x - dA 1) hleib.symm
    simpa using hsub
  rw [dualDiffHom_apply] at heval
  rw [hd1, map_zero, mul_zero] at heval
  have hvol1 : volumeFunctional hconn n ⟨1, hone_mem⟩ = 1 := by
    have h1 : (⟨1, hone_mem⟩ : 𝒜 (n - n)) = ⟨algebraMap K A 1, by
        have hmem := SetLike.algebraMap_mem_graded 𝒜 1
        rwa [← sub_self n] at hmem⟩ := by ext; simp
    rw [h1, volumeFunctional_algebraMap]
  rw [hvol1] at heval
  exact zero_ne_one heval

end ConnectedAndVolume

section BaseChangeMorphism

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]

scoped instance instIsGradedCommutativeBaseChange {F : Type*} [Field F] [Algebra K F]
    [TauCeti.IsGradedCommutative 𝒜] :
    TauCeti.IsGradedCommutative (fun p ↦ (𝒜 p).baseChange F) where
  mul_comm_koszul {p q x y} hx hy := by
    obtain ⟨ux, rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 p) hx
    obtain ⟨uy, rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 q) hy
    induction ux with
    | tmul s₁ a₁ =>
      induction uy with
      | tmul s₂ a₂ =>
        rw [Submodule.coe_toBaseChange_tmul, Submodule.coe_toBaseChange_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_comm s₁ s₂, TauCeti.IsGradedCommutative.mul_comm_koszul a₁.2 a₂.2]
        exact TensorProduct.tmul_smul (p * q).negOnePow (s₂ * s₁) (a₂.1 * a₁.1)
      | add y₁ y₂ hy₁ hy₂ =>
        have hadd :
            (⟨↑(Submodule.toBaseChange F (𝒜 q) (y₁ + y₂)), hy⟩ : (𝒜 q).baseChange F) =
              Submodule.toBaseChange F (𝒜 q) y₁ + Submodule.toBaseChange F (𝒜 q) y₂ :=
          Subtype.ext (map_add _ y₁ y₂)
        have hcoe : (↑(Submodule.toBaseChange F (𝒜 q) (y₁ + y₂)) : F ⊗[K] A) =
            (Submodule.toBaseChange F (𝒜 q) y₁ : F ⊗[K] A) +
              (Submodule.toBaseChange F (𝒜 q) y₂ : F ⊗[K] A) :=
          congrArg Subtype.val hadd
        rw [hcoe, mul_add, add_mul, smul_add, hy₁ (Submodule.toBaseChange F (𝒜 q) y₁).2,
          hy₂ (Submodule.toBaseChange F (𝒜 q) y₂).2]
    | add x₁ x₂ hx₁ hx₂ =>
      have hadd :
          (⟨↑(Submodule.toBaseChange F (𝒜 p) (x₁ + x₂)), hx⟩ : (𝒜 p).baseChange F) =
            Submodule.toBaseChange F (𝒜 p) x₁ + Submodule.toBaseChange F (𝒜 p) x₂ :=
        Subtype.ext (map_add _ x₁ x₂)
      have hcoe : (↑(Submodule.toBaseChange F (𝒜 p) (x₁ + x₂)) : F ⊗[K] A) =
          (Submodule.toBaseChange F (𝒜 p) x₁ : F ⊗[K] A) +
            (Submodule.toBaseChange F (𝒜 p) x₂ : F ⊗[K] A) :=
        congrArg Subtype.val hadd
      rw [hcoe, add_mul, mul_add, smul_add, hx₁ (Submodule.toBaseChange F (𝒜 p) x₁).2,
        hx₂ (Submodule.toBaseChange F (𝒜 p) x₂).2]

/-- Extension of a `K`-linear functional `φ : 𝒜 m →ₗ[K] K` to an `F`-linear functional
`Φ(φ) : (𝒜 m).baseChange F →ₗ[F] F` sending `u ⊗ a ↦ u * algebraMap K F (φ a)`
(`arXiv:2304.10296`, Section 3.3). -/
noncomputable def baseChangeFunctional (F : Type*) [Field F] [Algebra K F] {m : ℤ}
    (φ : 𝒜 m →ₗ[K] K) : (𝒜 m).baseChange F →ₗ[F] F :=
  let φ_ext : A →ₗ[K] K := Classical.choose (LinearMap.exists_extend φ)
  let base_map : F ⊗[K] A →ₗ[F] F :=
    (TensorProduct.AlgebraTensorModule.rid K F F).toLinearMap.comp (φ_ext.baseChange F)
  base_map.comp ((𝒜 m).baseChange F).subtype

omit [GradedAlgebra 𝒜] in
lemma baseChangeFunctional_tmul (F : Type*) [Field F] [Algebra K F] {m : ℤ}
    (φ : 𝒜 m →ₗ[K] K) (u : F) (a : 𝒜 m) :
    baseChangeFunctional F φ ⟨u ⊗ₜ[K] a.1, Submodule.tmul_mem_baseChange_of_mem u a.2⟩ =
      u * algebraMap K F (φ a) := by
  dsimp [baseChangeFunctional]
  have hext : Classical.choose (LinearMap.exists_extend φ) ∘ₗ (𝒜 m).subtype = φ :=
    Classical.choose_spec (LinearMap.exists_extend φ)
  have hval : Classical.choose (LinearMap.exists_extend φ) a.1 = φ a :=
    LinearMap.congr_fun hext a
  simp [hval, Algebra.smul_def, mul_comm]

omit [GradedAlgebra 𝒜] in
private lemma baseChangeSubmodule_linearMap_ext (F : Type*) [Field F] [Algebra K F] {m : ℤ}
    {f g : (𝒜 m).baseChange F →ₗ[F] F}
    (h : ∀ (u : F) (a : 𝒜 m),
      f ⟨u ⊗ₜ[K] a.1, Submodule.tmul_mem_baseChange_of_mem u a.2⟩ =
        g ⟨u ⊗ₜ[K] a.1, Submodule.tmul_mem_baseChange_of_mem u a.2⟩) :
    f = g := by
  ext ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 m) hy
  induction z with
  | tmul u a => exact h u a
  | add z₁ z₂ hz₁ hz₂ =>
    have hadd : (⟨↑(Submodule.toBaseChange F (𝒜 m) (z₁ + z₂)), hy⟩ : (𝒜 m).baseChange F) =
        Submodule.toBaseChange F (𝒜 m) z₁ + Submodule.toBaseChange F (𝒜 m) z₂ :=
      Subtype.ext (map_add _ z₁ z₂)
    rw [hadd, map_add, map_add, hz₁ (Submodule.toBaseChange F (𝒜 m) z₁).2,
      hz₂ (Submodule.toBaseChange F (𝒜 m) z₂).2]

omit [GradedAlgebra 𝒜] in
lemma baseChangeFunctional_zero (F : Type*) [Field F] [Algebra K F] {m : ℤ} :
    baseChangeFunctional F (0 : 𝒜 m →ₗ[K] K) = 0 :=
  baseChangeSubmodule_linearMap_ext F fun u a ↦ by
    simpa using baseChangeFunctional_tmul F (0 : 𝒜 m →ₗ[K] K) u a

omit [GradedAlgebra 𝒜] in
lemma baseChangeFunctional_add (F : Type*) [Field F] [Algebra K F] {m : ℤ}
    (φ₁ φ₂ : 𝒜 m →ₗ[K] K) :
    baseChangeFunctional F (φ₁ + φ₂) =
      baseChangeFunctional F φ₁ + baseChangeFunctional F φ₂ :=
  baseChangeSubmodule_linearMap_ext F fun u a ↦ by
    rw [LinearMap.add_apply, baseChangeFunctional_tmul, baseChangeFunctional_tmul,
      baseChangeFunctional_tmul, LinearMap.add_apply, map_add, mul_add]

omit [GradedAlgebra 𝒜] in
lemma baseChangeFunctional_smul (F : Type*) [Field F] [Algebra K F] {m : ℤ}
    (c : K) (φ : 𝒜 m →ₗ[K] K) :
    baseChangeFunctional F (c • φ) =
      algebraMap K F c • baseChangeFunctional F φ :=
  baseChangeSubmodule_linearMap_ext F fun u a ↦ by
    rw [LinearMap.smul_apply, baseChangeFunctional_tmul, baseChangeFunctional_tmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, mul_left_comm]

/-- The `K`-linear map `Φ : D_n^K(A) → D_n^F(F ⊗_K A)` (`arXiv:2304.10296`, Section 3.3). -/
noncomputable def shiftedDualBaseChange (F : Type*) [Field F] [Algebra K F] (n : ℤ) :
    ShiftedDualComplex 𝒜 n →ₗ[K]
      ShiftedDualComplex (fun p ↦ (𝒜 p).baseChange F) n :=
  let β : ℤ → Type _ := fun m ↦ ((𝒜 (n - m)).baseChange F →ₗ[F] F)
  DirectSum.toModule K ℤ (⨁ m : ℤ, β m) fun k ↦
    let f_k : (𝒜 (n - k) →ₗ[K] K) →ₗ[K] ((𝒜 (n - k)).baseChange F →ₗ[F] F) :=
      { toFun := fun φ ↦ baseChangeFunctional F φ
        map_add' := fun φ₁ φ₂ ↦ baseChangeFunctional_add F φ₁ φ₂
        map_smul' := fun c φ ↦ by
          rw [RingHom.id_apply, baseChangeFunctional_smul F c φ, algebraMap_smul] }
    ((DirectSum.lof F ℤ β k).restrictScalars K).comp f_k

omit [GradedAlgebra 𝒜] in
lemma shiftedDualBaseChange_of (F : Type*) [Field F] [Algebra K F] (n k : ℤ)
    (φ : 𝒜 (n - k) →ₗ[K] K) :
    shiftedDualBaseChange F n (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ) =
      DirectSum.of (fun m ↦ ((𝒜 (n - m)).baseChange F →ₗ[F] F)) k
        (baseChangeFunctional F φ) := by
  dsimp [shiftedDualBaseChange]
  rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
  rfl

private lemma shiftedDualBaseChange_dualActLeft_of (F : Type*) [Field F] [Algebra K F]
    (n p k : ℤ) (a : 𝒜 p) (φ : 𝒜 (n - k) →ₗ[K] K) :
    shiftedDualBaseChange F n
        (dualActLeft a.1 (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ)) =
      dualActLeft ((1 : F) ⊗ₜ[K] a.1)
        (shiftedDualBaseChange F n (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ)) := by
  let aF : (𝒜 p).baseChange F :=
    ⟨(1 : F) ⊗ₜ[K] a.1, Submodule.tmul_mem_baseChange_of_mem (1 : F) a.2⟩
  have hL1 := dualActLeft_of_of (𝒜 := 𝒜) a φ
  have hL2 := dualActLeft_of_of (𝒜 := fun r ↦ (𝒜 r).baseChange F) aF (baseChangeFunctional F φ)
  have hS1 := shiftedDualBaseChange_of F n k φ
  have hS2 := shiftedDualBaseChange_of F n (p + k) (dualMulLeft a φ)
  rw [hL1, hS1, hS2, hL2]
  refine DFunLike.congr_arg (DirectSum.of (fun m ↦ ((𝒜 (n - m)).baseChange F →ₗ[F] F)) (p + k)) ?_
  refine baseChangeSubmodule_linearMap_ext F fun u b ↦ ?_
  have hval : aF.1 * (u ⊗ₜ[K] b.1) = u ⊗ₜ[K] (a.1 * b.1) := by
    dsimp [aF]
    rw [one_mul]
  have hmem_rhs : u ⊗ₜ[K] (a.1 * b.1) ∈ (𝒜 (n - k)).baseChange F :=
    Submodule.tmul_mem_baseChange_of_mem u (by
      have hp : p + (n - (p + k)) = n - k := by omega
      rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2)
  have hmem_lhs : aF.1 * (u ⊗ₜ[K] b.1) ∈ (𝒜 (n - k)).baseChange F := hval ▸ hmem_rhs
  let ab : 𝒜 (n - k) := ⟨a.1 * b.1, by
    have hp : p + (n - (p + k)) = n - k := by omega
    rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2⟩
  let lhs : (𝒜 (n - k)).baseChange F := ⟨aF.1 * (u ⊗ₜ[K] b.1), hmem_lhs⟩
  let rhs : (𝒜 (n - k)).baseChange F := ⟨u ⊗ₜ[K] (a.1 * b.1), hmem_rhs⟩
  have h1 : lhs = rhs := Subtype.ext hval
  rw [dualMulLeft_apply]
  rw [baseChangeFunctional_tmul]
  change u * algebraMap K F (↑↑(p * k).negOnePow * φ ab) =
    ↑↑(p * k).negOnePow * baseChangeFunctional F φ lhs
  rw [h1]
  change u * algebraMap K F (↑↑(p * k).negOnePow * φ ab) =
    ↑↑(p * k).negOnePow * baseChangeFunctional F φ ⟨u ⊗ₜ[K] ab.1, hmem_rhs⟩
  rw [baseChangeFunctional_tmul, map_mul, map_intCast, ← mul_assoc, mul_comm u]
  exact mul_assoc _ _ _

private lemma shiftedDualBaseChange_dualActRight_of (F : Type*) [Field F] [Algebra K F]
    (n k p : ℤ) (φ : 𝒜 (n - k) →ₗ[K] K) (a : 𝒜 p) :
    shiftedDualBaseChange F n
        (dualActRight (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ) a.1) =
      dualActRight
        (shiftedDualBaseChange F n (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ))
        ((1 : F) ⊗ₜ[K] a.1) := by
  let aF : (𝒜 p).baseChange F :=
    ⟨(1 : F) ⊗ₜ[K] a.1, Submodule.tmul_mem_baseChange_of_mem (1 : F) a.2⟩
  have hR1 := dualActRight_of_of (𝒜 := 𝒜) φ a
  have hR2 := dualActRight_of_of (𝒜 := fun r ↦ (𝒜 r).baseChange F) (baseChangeFunctional F φ) aF
  have hS1 := shiftedDualBaseChange_of F n k φ
  have hS2 := shiftedDualBaseChange_of F n (k + p) (dualMulRight a φ)
  rw [hR1, hS1, hS2, hR2]
  refine DFunLike.congr_arg (DirectSum.of (fun m ↦ ((𝒜 (n - m)).baseChange F →ₗ[F] F)) (k + p)) ?_
  refine baseChangeSubmodule_linearMap_ext F fun u b ↦ ?_
  have hval : aF.1 * (u ⊗ₜ[K] b.1) = u ⊗ₜ[K] (a.1 * b.1) := by
    dsimp [aF]
    rw [one_mul]
  have hmem_rhs : u ⊗ₜ[K] (a.1 * b.1) ∈ (𝒜 (n - k)).baseChange F :=
    Submodule.tmul_mem_baseChange_of_mem u (by
      have hp : p + (n - (k + p)) = n - k := by omega
      rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2)
  have hmem_lhs : aF.1 * (u ⊗ₜ[K] b.1) ∈ (𝒜 (n - k)).baseChange F := hval ▸ hmem_rhs
  let ab : 𝒜 (n - k) := ⟨a.1 * b.1, by
    have hp : p + (n - (k + p)) = n - k := by omega
    rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2⟩
  let lhs : (𝒜 (n - k)).baseChange F := ⟨aF.1 * (u ⊗ₜ[K] b.1), hmem_lhs⟩
  let rhs : (𝒜 (n - k)).baseChange F := ⟨u ⊗ₜ[K] (a.1 * b.1), hmem_rhs⟩
  have h1 : lhs = rhs := Subtype.ext hval
  rw [dualMulRight_apply]
  rw [baseChangeFunctional_tmul]
  change u * algebraMap K F (φ ab) = baseChangeFunctional F φ lhs
  rw [h1]
  exact (baseChangeFunctional_tmul F φ u ab).symm

/-- The canonical `K`-CDGA morphism `i ⊕ Φ : P_n^K(A) → P_n^F(F ⊗_K A)`
(`arXiv:2304.10296`, Section 3.3). -/
noncomputable def poincareDualizationBaseChangeHom (F : Type*) [Field F] [Algebra K F]
    [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    PoincareDualization 𝒜 n →+*
      PoincareDualization (fun p ↦ (𝒜 p).baseChange F) n where
  toFun x := ⟨(1 : F) ⊗ₜ[K] x.alg, shiftedDualBaseChange F n x.dual⟩
  map_one' := PoincareDualization.ext rfl (map_zero (shiftedDualBaseChange F n))
  map_mul' x y := by
    have halg_mul :
        (1 : F) ⊗ₜ[K] (x.alg * y.alg) = ((1 : F) ⊗ₜ[K] x.alg) * ((1 : F) ⊗ₜ[K] y.alg) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hdual_mul :
        shiftedDualBaseChange F n (dualActLeft x.alg y.dual + dualActRight x.dual y.alg) =
          dualActLeft ((1 : F) ⊗ₜ[K] x.alg) (shiftedDualBaseChange F n y.dual) +
            dualActRight (shiftedDualBaseChange F n x.dual) ((1 : F) ⊗ₜ[K] y.alg) := by
      rw [map_add]
      congr 1
      · classical
        conv_lhs =>
          arg 2; arg 1; rw [← DirectSum.sum_support_decompose 𝒜 x.alg]
        conv_lhs =>
          arg 2; arg 2; rw [← DirectSum.sum_support_of y.dual]
        conv_rhs =>
          arg 1; rw [← DirectSum.sum_support_decompose 𝒜 x.alg]
        conv_rhs =>
          arg 2; arg 2; rw [← DirectSum.sum_support_of y.dual]
        simp only [dualActLeft_sum_left, dualActLeft_sum_right, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        exact shiftedDualBaseChange_dualActLeft_of F n p k
          (DirectSum.decompose 𝒜 x.alg p) (y.dual k)
      · classical
        conv_lhs =>
          arg 2; arg 1; rw [← DirectSum.sum_support_of x.dual]
        conv_lhs =>
          arg 2; arg 2; rw [← DirectSum.sum_support_decompose 𝒜 y.alg]
        conv_rhs =>
          arg 1; arg 2; rw [← DirectSum.sum_support_of x.dual]
        conv_rhs =>
          arg 2; rw [← DirectSum.sum_support_decompose 𝒜 y.alg]
        simp only [dualActRight_sum_left, dualActRight_sum_right, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        exact shiftedDualBaseChange_dualActRight_of F n k p
          (x.dual k) (DirectSum.decompose 𝒜 y.alg p)
    exact PoincareDualization.ext halg_mul hdual_mul
  map_zero' :=
    PoincareDualization.ext (TensorProduct.tmul_zero _ _) (map_zero (shiftedDualBaseChange F n))
  map_add' x y :=
    PoincareDualization.ext (TensorProduct.tmul_add _ _ _)
      (map_add (shiftedDualBaseChange F n) x.dual y.dual)

lemma poincareDualizationBaseChangeHom_mem_grading (F : Type*) [Field F] [Algebra K F]
    [TauCeti.IsGradedCommutative 𝒜] (n k : ℤ) {x : PoincareDualization 𝒜 n}
    (hx : x ∈ poincareDualizationGrading 𝒜 n k) :
    poincareDualizationBaseChangeHom F n x ∈
      poincareDualizationGrading (fun p ↦ (𝒜 p).baseChange F) n k := by
  refine ⟨Submodule.tmul_mem_baseChange_of_mem (1 : F) hx.1, fun m hm ↦ ?_⟩
  have hxdual : x.dual = DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) k (x.dual k) := by
    ext r
    by_cases hrk : r = k
    · subst hrk; simp
    · rw [hx.2 r hrk, DirectSum.of_eq_of_ne _ _ _ hrk]
  change shiftedDualBaseChange F n x.dual m = 0
  rw [hxdual, shiftedDualBaseChange_of, DirectSum.of_eq_of_ne _ _ _ hm]

lemma poincareDualizationBaseChangeHom_map_d (F : Type*) [Field F] [Algebra K F]
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜]
    (n : ℤ) (x : PoincareDualization 𝒜 n) :
    poincareDualizationBaseChangeHom F n (poincareDualizationDiff hA n x) =
      poincareDualizationDiff (hA.baseChange F) n
        (poincareDualizationBaseChangeHom F n x) := by
  have halg_d : (1 : F) ⊗ₜ[K] dA x.alg = (dA.baseChange F) ((1 : F) ⊗ₜ[K] x.alg) := by
    rw [LinearMap.baseChange_tmul]
  have hdual_d : shiftedDualBaseChange F n (shiftedDualDiff hA n x.dual) =
      shiftedDualDiff (hA.baseChange F) n (shiftedDualBaseChange F n x.dual) := by
    classical
    conv_lhs => arg 2; arg 2; rw [← DirectSum.sum_support_of x.dual]
    conv_rhs => arg 2; arg 2; rw [← DirectSum.sum_support_of x.dual]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [shiftedDualDiff_of, shiftedDualBaseChange_of, shiftedDualBaseChange_of,
      shiftedDualDiff_of]
    congr 1
    refine baseChangeSubmodule_linearMap_ext F fun u b ↦ ?_
    rw [baseChangeFunctional_tmul]
    rw [dualDiffHom_apply, dualDiffHom_apply]
    let db : 𝒜 (n - k) := ⟨dA b.1, by
      have hdeg := hA.map_mem b.2
      have hidx : n - (k + 1) + 1 = n - k := by omega
      rwa [hidx] at hdeg⟩
    have hrhs_eq : (⟨(LinearMap.baseChange F dA) (u ⊗ₜ[K] b.1), by
        have hdeg := (hA.baseChange F).map_mem (Submodule.tmul_mem_baseChange_of_mem u b.2)
        have hidx : n - (k + 1) + 1 = n - k := by omega
        rwa [hidx] at hdeg⟩ : (𝒜 (n - k)).baseChange F) =
        ⟨u ⊗ₜ[K] db.1, Submodule.tmul_mem_baseChange_of_mem u db.2⟩ := by
      apply Subtype.ext
      exact LinearMap.baseChange_tmul dA u b.1
    rw [hrhs_eq, baseChangeFunctional_tmul F (x.dual k) u db, map_mul, map_intCast]
    ring
  exact PoincareDualization.ext halg_d hdual_d

/-- Induced `RingHom` on cohomology `H^*(P_n^K(A)) →+* H^*(P_n^F(F ⊗_K A))`
(`arXiv:2304.10296`, Section 3.3). -/
noncomputable def poincareDualizationBaseChangeCohomologyMap (F : Type*) [Field F] [Algebra K F]
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜]
    (n : ℤ) :
    (isDGAlgebra_poincareDualization hA n).Cohomology →+*
      (isDGAlgebra_poincareDualization (hA.baseChange F) n).Cohomology :=
  let PK := isDGAlgebra_poincareDualization hA n
  let PF := isDGAlgebra_poincareDualization (hA.baseChange F) n
  Ideal.Quotient.lift PK.boundaries.asIdeal
    ((Ideal.Quotient.mk PF.boundaries.asIdeal).comp
      { toFun := fun c ↦
          ⟨poincareDualizationBaseChangeHom F n c.1,
            PF.mem_cycles.mpr (by
              rw [← poincareDualizationBaseChangeHom_map_d F hA n, PK.mem_cycles.mp c.2,
                map_zero])⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun c₁ c₂ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun c₁ c₂ ↦ Subtype.ext (map_add _ _ _) })
    (fun c hc ↦ by
      simp only [RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Function.comp_apply, PF.quotientMk_eq_zero_iff, PF.mem_boundaries]
      rw [TwoSidedIdeal.mem_asIdeal, PK.mem_boundaries] at hc
      obtain ⟨y, hy⟩ := hc
      refine ⟨poincareDualizationBaseChangeHom F n y, ?_⟩
      rw [← poincareDualizationBaseChangeHom_map_d F hA n, hy])

lemma poincareDualizationBaseChangeCohomologyMap_mk (F : Type*) [Field F] [Algebra K F]
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜]
    (n : ℤ) (c : (isDGAlgebra_poincareDualization hA n).cycles) :
    poincareDualizationBaseChangeCohomologyMap F hA n
        (Ideal.Quotient.mk (isDGAlgebra_poincareDualization hA n).boundaries.asIdeal c) =
      Ideal.Quotient.mk (isDGAlgebra_poincareDualization (hA.baseChange F) n).boundaries.asIdeal
        ⟨poincareDualizationBaseChangeHom F n c.1,
          (isDGAlgebra_poincareDualization (hA.baseChange F) n).mem_cycles.mpr (by
            rw [← poincareDualizationBaseChangeHom_map_d F hA n,
              (isDGAlgebra_poincareDualization hA n).mem_cycles.mp c.2, map_zero])⟩ := rfl

lemma volumeClass_def [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    volumeClass hconn hA n =
      Ideal.Quotient.mk (isDGAlgebra_poincareDualization hA n).boundaries.asIdeal
        ⟨volumeElement hconn n,
          (isDGAlgebra_poincareDualization hA n).mem_cycles.mpr
            (poincareDualizationDiff_volumeElement hconn hA n)⟩ := rfl

/-- `i ⊕ Φ` maps the volume class `[ω_A]` of `P_n^K(A)` to the volume class `[ω_{F ⊗_K A}]` of
`P_n^F(F ⊗_K A)` (`arXiv:2304.10296`, Section 3.3, Proof of Proposition 3.2). -/
theorem poincareDualizationBaseChangeCohomologyMap_volumeClass (F : Type*) [Field F] [Algebra K F]
    [Nontrivial A] [Nontrivial (F ⊗[K] A)] (hconn : IsConnectedGradedAlgebra 𝒜)
    (hconnF : IsConnectedGradedAlgebra (fun p ↦ (𝒜 p).baseChange F))
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜]
    (n : ℤ) :
    poincareDualizationBaseChangeCohomologyMap F hA n (volumeClass hconn hA n) =
      volumeClass hconnF (hA.baseChange F) n := by
  have hdual_vol : shiftedDualBaseChange F n
      (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) n (volumeFunctional hconn n)) =
    DirectSum.of (fun m ↦ ((𝒜 (n - m)).baseChange F →ₗ[F] F)) n
      (volumeFunctional hconnF n) := by
    rw [shiftedDualBaseChange_of]
    congr 1
    refine baseChangeSubmodule_linearMap_ext F fun u a ↦ ?_
    rw [baseChangeFunctional_tmul]
    have hsub0 : n - n = 0 := sub_self n
    have ha0 : a.1 ∈ 𝒜 0 := hsub0 ▸ a.2
    obtain ⟨c, hc⟩ := hconn.2 a.1 ha0
    have hmemK : algebraMap K A c ∈ 𝒜 (n - n) := by
      have hmem := SetLike.algebraMap_mem_graded 𝒜 c
      rwa [← sub_self n] at hmem
    have hmemF : algebraMap F (F ⊗[K] A) (u * algebraMap K F c) ∈ (𝒜 (n - n)).baseChange F := by
      have hmem := SetLike.algebraMap_mem_graded (fun p ↦ (𝒜 p).baseChange F)
        (u * algebraMap K F c)
      rwa [← sub_self n] at hmem
    have ha_eq : a = ⟨algebraMap K A c, hmemK⟩ := Subtype.ext hc.symm
    rw [ha_eq, volumeFunctional_algebraMap]
    have hLHS : (⟨u ⊗ₜ[K] algebraMap K A c,
        Submodule.tmul_mem_baseChange_of_mem u hmemK⟩ : (𝒜 (n - n)).baseChange F) =
        ⟨algebraMap F (F ⊗[K] A) (u * algebraMap K F c), hmemF⟩ := by
      apply Subtype.ext
      simp only [Algebra.TensorProduct.algebraMap_apply]
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_comm]
      rfl
    rw [hLHS, volumeFunctional_algebraMap]
  dsimp [poincareDualizationBaseChangeCohomologyMap, volumeClass]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  exact PoincareDualization.ext
    (by simp [poincareDualizationBaseChangeHom, volumeElement]) hdual_vol

end BaseChangeMorphism

end Papers.arxiv_2304_10296
