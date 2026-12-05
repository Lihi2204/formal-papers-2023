module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.BlochMolecules
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

/-!
# Genuine Projective Norm and Corollary 2.9 Duality on Canonical `TauCeti` Carriers

Formalizes the true projective-norm formulation of Proposition 2.4 (`\label{teo-L}`,
`main.tex` lines 700–704, 708–712) and Corollary 2.9 (`\label{theo-dual-classic}`,
`main.tex` lines 1040–1055) of `arXiv:2308.03491v2` under standard Lean axioms on canonical
`TauCeti` projective tensor products, without assuming completeness of `X`:

1. **Proposition 2.4 under the genuine projective norm (`projectiveTensorMoleculeEquiv`)**:
   Equipping `blochAtomSubmodule ⊗[ℂ] X` with the genuine projective norm $\pi$ of
   `main.tex` line 702 (`TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X`, where
   `blochAtomSubmodule` carries the ambient $\mathcal{G}(\mathbb{D})$-norm), the canonical map
   sending `⟨⟨blochAtom hz, _⟩ ⊗ₜ x⟩` to `blochAtomTensorMol hz x` is a complex linear
   isometric equivalence onto `VectorBlochMoleculeSpace X` (whereas
   `BlochMolecules.lean` shows equality fails for the restricted single-atom norm
   `atomicProjectiveNorm` of `main.tex` line 716).
2. **Completed projective tensor closure (`completedProjectiveBlochClosureEquiv`)**:
   Identifies `TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X` linearly and isometrically
   with `(VectorBlochMoleculeSpace X).topologicalClosure` inside
   `StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))` (`main.tex` line 1040).
3. **Corollary 2.9 (`normBlochDualProjectiveEquiv`, `normBlochDualMoleculeClosureEquiv`)**:
   Establishes the complex linear isometric equivalences
   $\widehat{\mathcal{B}}(\mathbb{D}, X^*) \simeq_{\mathrm{li}}
   (\mathcal{G}(\mathbb{D}) \widehat{\otimes}_\pi X)^*$ and
   $\widehat{\mathcal{B}}(\mathbb{D}, X^*) \simeq_{\mathrm{li}}
   (\overline{\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X})^*$.

## Main declarations

* `blochAtom_mem_blochAtomSubmodule`.
* `projectiveTensorMoleculeEquiv`, `projectiveTensorMoleculeEquiv_apply_tmul`,
  `projectiveTensorMoleculeEquiv_apply_atom`,
  `projectiveTensorMoleculeEquiv_symm_blochAtomTensorMol`,
  `norm_molecule_eq_projectiveTensor_norm`.
* `completedProjectiveBlochClosureEquiv`, `completedProjectiveBlochClosureEquiv_apply_coe_tmul`,
  `completedProjectiveBlochClosureEquiv_apply_tmul`,
  `completedProjectiveBlochClosureEquiv_symm_atom`.
* `normBlochDualProjectiveEquiv`, `normBlochDualProjectiveEquiv_apply_coe_tmul`,
  `normBlochDualProjectiveEquiv_apply_tmul`, `deriv_normBlochDualProjectiveEquiv_symm_of_mem`,
  `exists_normBlochDualProjectiveEquiv_symm_apply_ne`.
* `normBlochDualMoleculeClosureEquiv`, `normBlochDualMoleculeClosureEquiv_apply`,
  `normBlochDualMoleculeClosureEquiv_apply_coe`, `normBlochDualMoleculeClosureEquiv_apply_atom`,
  `deriv_normBlochDualMoleculeClosureEquiv_symm_of_mem`,
  `exists_normBlochDualMoleculeClosureEquiv_symm_apply_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 2.2
(lines 700–704, 708–712) and Section 2.4 (`\label{theo-dual-classic}`, lines 1040–1055).
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Metric Set
open scoped TensorProduct

/-! ### 1. Bilinear Evaluations and Canonical Projective Maps -/

/-- Every Bloch atom `blochAtom hz` belongs to the atom span `blochAtomSubmodule`. -/
lemma blochAtom_mem_blochAtomSubmodule {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochAtom hz ∈ blochAtomSubmodule :=
  Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩

section ProjectiveHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private noncomputable def freeTensorBilin :
    BlochFreeSpace →L[ℂ] X →L[ℂ] StrongDual ℂ (NormBlochSpace (StrongDual ℂ X)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun u x ↦ LinearMap.mkContinuous
        { toFun := fun f ↦ (normBlochLinearizeEquiv (StrongDual ℂ X) f u) x
          map_add' := fun f g ↦ by simp
          map_smul' := fun c f ↦ by simp }
        (‖u‖ * ‖x‖) fun f ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          calc
            ‖(normBlochLinearizeEquiv (StrongDual ℂ X) f u) x‖
                ≤ ‖normBlochLinearizeEquiv (StrongDual ℂ X) f u‖ * ‖x‖ :=
                  (normBlochLinearizeEquiv (StrongDual ℂ X) f u).le_opNorm x
            _ ≤ (‖normBlochLinearizeEquiv (StrongDual ℂ X) f‖ * ‖u‖) * ‖x‖ :=
                  mul_le_mul_of_nonneg_right
                    ((normBlochLinearizeEquiv (StrongDual ℂ X) f).le_opNorm u) (norm_nonneg x)
            _ = (‖f‖ * ‖u‖) * ‖x‖ := by
                  rw [(normBlochLinearizeEquiv (StrongDual ℂ X)).norm_map]
            _ = (‖u‖ * ‖x‖) * ‖f‖ := by ring)
      (fun u₁ u₂ x ↦ by ext f; simp)
      (fun c u x ↦ by ext f; simp)
      (fun u x₁ x₂ ↦ by ext f; simp)
      (fun c u x ↦ by ext f; simp))
    1 fun u x ↦ by
      dsimp only [LinearMap.mk₂_apply]
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg u) (norm_nonneg x)) _

private lemma freeTensorBilin_apply (u : BlochFreeSpace) (x : X)
    (f : NormBlochSpace (StrongDual ℂ X)) :
    (freeTensorBilin (X := X)) u x f = (normBlochLinearizeEquiv (StrongDual ℂ X) f u) x :=
  rfl

private lemma freeTensorBilin_blochAtom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    (freeTensorBilin (X := X)) (blochAtom hz) x = blochAtomTensor hz x := by
  ext f
  rw [freeTensorBilin_apply, normBlochLinearizeEquiv_apply_blochAtom, blochAtomTensor_apply]

private lemma norm_freeTensorBilin_le :
    ‖freeTensorBilin (X := X)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private noncomputable def atomTensorBilin :
    blochAtomSubmodule →L[ℂ] X →L[ℂ] StrongDual ℂ (NormBlochSpace (StrongDual ℂ X)) :=
  (freeTensorBilin (X := X)).bilinearComp blochAtomSubmodule.subtypeL (ContinuousLinearMap.id ℂ X)

private lemma atomTensorBilin_apply (u : blochAtomSubmodule) (x : X) :
    (atomTensorBilin (X := X)) u x = (freeTensorBilin (X := X)) u.1 x :=
  rfl

private lemma norm_atomTensorBilin_le :
    ‖atomTensorBilin (X := X)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg u)) fun x ↦ ?_
  rw [one_mul, atomTensorBilin_apply]
  have h1 := (freeTensorBilin (X := X)).le_opNorm₂ u.1 x
  have h2 : ‖freeTensorBilin (X := X)‖ * ‖u.1‖ * ‖x‖ ≤ 1 * ‖u‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right norm_freeTensorBilin_le (norm_nonneg u)) (norm_nonneg x)
  exact h1.trans (h2.trans_eq (by rw [one_mul]))

private noncomputable def atomProjToDual :
    TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X →L[ℂ]
      StrongDual ℂ (NormBlochSpace (StrongDual ℂ X)) :=
  TauCeti.ProjectiveTensor.liftIsometry ℂ blochAtomSubmodule X _ (atomTensorBilin (X := X))

private lemma atomProjToDual_apply_tmul (u : blochAtomSubmodule) (x : X) :
    (atomProjToDual (X := X)) ⟨u ⊗ₜ x⟩ = (freeTensorBilin (X := X)) u.1 x := by
  simp [atomProjToDual, atomTensorBilin_apply]

private lemma atomProjToDual_mem (v : TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) :
    atomProjToDual v ∈ VectorBlochMoleculeSpace X := by
  rcases v with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul u x =>
    rcases u with ⟨u, hu⟩
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨z, rfl⟩
      rw [atomProjToDual_apply_tmul, freeTensorBilin_blochAtom z.2 x]
      exact blochAtomTensor_mem_vectorBlochMoleculeSpace z.2 x
    | zero =>
      change atomProjToDual ⟨(0 : blochAtomSubmodule) ⊗ₜ x⟩ ∈ VectorBlochMoleculeSpace X
      have h0 : (⟨(0 : blochAtomSubmodule) ⊗ₜ x⟩ :
          TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) = 0 := by
        ext
        simp [TauCeti.ProjectiveTensor.toTensorProduct_zero]
      rw [h0, map_zero]
      exact Submodule.zero_mem _
    | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      have hadd : (⟨⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂⟩ ⊗ₜ x⟩ :
          TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) =
          ⟨⟨u₁, hu₁⟩ ⊗ₜ x⟩ + ⟨⟨u₂, hu₂⟩ ⊗ₜ x⟩ := by
        ext
        rw [TauCeti.ProjectiveTensor.toTensorProduct_add]
        exact _root_.TensorProduct.add_tmul (⟨u₁, hu₁⟩ : blochAtomSubmodule) ⟨u₂, hu₂⟩ x
      rw [hadd, map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c u₁ hu₁ ih =>
      have hsmul : (⟨⟨c • u₁, Submodule.smul_mem _ c hu₁⟩ ⊗ₜ x⟩ :
          TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) =
          c • ⟨⟨u₁, hu₁⟩ ⊗ₜ x⟩ := by
        ext
        rw [TauCeti.ProjectiveTensor.toTensorProduct_smul]
        exact (_root_.TensorProduct.smul_tmul' c (⟨u₁, hu₁⟩ : blochAtomSubmodule) x).symm
      rw [hsmul, map_smul]
      exact Submodule.smul_mem _ c ih
  | add t₁ t₂ ih₁ ih₂ =>
    rw [TauCeti.ProjectiveTensor.mk_add, map_add]
    exact Submodule.add_mem _ ih₁ ih₂

private lemma norm_atomProjToDual (v : TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) :
    ‖atomProjToDual v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · calc
      ‖atomProjToDual v‖ ≤ ‖atomProjToDual (X := X)‖ * ‖v‖ :=
        (atomProjToDual (X := X)).le_opNorm v
      _ = ‖atomTensorBilin (X := X)‖ * ‖v‖ := by
            rw [atomProjToDual,
              (TauCeti.ProjectiveTensor.liftIsometry ℂ blochAtomSubmodule X _).norm_map]
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right norm_atomTensorBilin_le (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  · obtain ⟨η, hη_norm, hη_val⟩ := exists_dual_vector'' ℂ v
    let B₀ : blochAtomSubmodule →L[ℂ] StrongDual ℂ X :=
      (TauCeti.ProjectiveTensor.liftIsometry ℂ blochAtomSubmodule X ℂ).symm η
    have hB₀_norm : ‖B₀‖ ≤ 1 := by
      simpa [B₀,
        (TauCeti.ProjectiveTensor.liftIsometry ℂ blochAtomSubmodule X ℂ).symm.norm_map]
        using hη_norm
    have hdense : DenseRange blochAtomSubmodule.subtype := by
      simpa [DenseRange] using dense_span_blochAtom
    have hbound : ∀ u : blochAtomSubmodule,
        ‖B₀.toLinearMap u‖ ≤ ‖B₀‖ * ‖blochAtomSubmodule.subtype u‖ :=
      fun u ↦ B₀.le_opNorm u
    let T : BlochFreeSpace →L[ℂ] StrongDual ℂ X :=
      B₀.toLinearMap.extendOfNorm blochAtomSubmodule.subtype
    have hT_norm : ‖T‖ ≤ 1 :=
      (LinearMap.opNorm_extendOfNorm_le hdense (norm_nonneg B₀) hbound).trans hB₀_norm
    have hT_eq (u : blochAtomSubmodule) : T u.1 = B₀ u :=
      LinearMap.extendOfNorm_eq hdense ⟨‖B₀‖, hbound⟩ u
    let f : NormBlochSpace (StrongDual ℂ X) := (normBlochLinearizeEquiv (StrongDual ℂ X)).symm T
    have hf_norm : ‖f‖ ≤ 1 := by
      simpa [f, (normBlochLinearizeEquiv (StrongDual ℂ X)).symm.norm_map] using hT_norm
    have hpair_all : ∀ t : blochAtomSubmodule ⊗[ℂ] X, atomProjToDual ⟨t⟩ f = η ⟨t⟩ := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul u x =>
        rw [atomProjToDual_apply_tmul, freeTensorBilin_apply]
        dsimp only [f]
        rw [LinearIsometryEquiv.apply_symm_apply, hT_eq u]
        dsimp only [B₀]
        rw [TauCeti.ProjectiveTensor.liftIsometry_symm_apply_apply]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [TauCeti.ProjectiveTensor.mk_add, map_add, map_add, add_apply, ih₁, ih₂]
    have hpair : atomProjToDual v f = η v := by
      rcases v with ⟨t₀⟩
      exact hpair_all t₀
    calc
      ‖v‖ = ‖η v‖ := by simp [hη_val]
      _ = ‖atomProjToDual v f‖ := by rw [hpair]
      _ ≤ ‖atomProjToDual v‖ * ‖f‖ := (atomProjToDual v).le_opNorm f
      _ ≤ ‖atomProjToDual v‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = ‖atomProjToDual v‖ := mul_one _

private noncomputable def atomProjToMolecule :
    TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X →ₗᵢ[ℂ] VectorBlochMoleculeSpace X where
  toFun v := ⟨atomProjToDual v, atomProjToDual_mem v⟩
  map_add' v₁ v₂ := Subtype.ext (map_add atomProjToDual v₁ v₂)
  map_smul' c v := Subtype.ext (map_smul atomProjToDual c v)
  norm_map' v := norm_atomProjToDual v

private lemma exists_fin_rep_projectiveTensor
    (v : TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) :
    ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      v = ∑ i : Fin n, lam i •
        (⟨⟨blochAtom (z i).2, blochAtom_mem_blochAtomSubmodule (z i).2⟩ ⊗ₜ x i⟩ :
          TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) := by
  rcases v with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul u x =>
    rcases u with ⟨u, hu⟩
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨z, rfl⟩
      exact ⟨1, fun _ ↦ 1, fun _ ↦ z, fun _ ↦ x, by simp⟩
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      change (⟨(0 : blochAtomSubmodule) ⊗ₜ x⟩ :
        TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) = 0
      ext
      simp [TauCeti.ProjectiveTensor.toTensorProduct_zero]
    | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨n, lam₁, z₁, x₁, h₁⟩
      rcases ih₂ with ⟨m, lam₂, z₂, x₂, h₂⟩
      refine ⟨n + m, Fin.addCases lam₁ lam₂, Fin.addCases z₁ z₂, Fin.addCases x₁ x₂, ?_⟩
      have hadd : (⟨⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂⟩ ⊗ₜ x⟩ :
          TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) =
          ⟨⟨u₁, hu₁⟩ ⊗ₜ x⟩ + ⟨⟨u₂, hu₂⟩ ⊗ₜ x⟩ := by
        ext
        rw [TauCeti.ProjectiveTensor.toTensorProduct_add]
        exact _root_.TensorProduct.add_tmul (⟨u₁, hu₁⟩ : blochAtomSubmodule) ⟨u₂, hu₂⟩ x
      rw [hadd, h₁, h₂, Fin.sum_univ_add]
      simp
    | smul c u₁ hu₁ ih =>
      rcases ih with ⟨n, lam, z, x', h⟩
      refine ⟨n, fun i ↦ c * lam i, z, x', ?_⟩
      have hsmul : (⟨⟨c • u₁, Submodule.smul_mem _ c hu₁⟩ ⊗ₜ x⟩ :
          TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X) =
          c • ⟨⟨u₁, hu₁⟩ ⊗ₜ x⟩ := by
        ext
        rw [TauCeti.ProjectiveTensor.toTensorProduct_smul]
        exact (_root_.TensorProduct.smul_tmul' c (⟨u₁, hu₁⟩ : blochAtomSubmodule) x).symm
      rw [hsmul, h, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨n, lam₁, z₁, x₁, h₁⟩
    rcases ih₂ with ⟨m, lam₂, z₂, x₂, h₂⟩
    refine ⟨n + m, Fin.addCases lam₁ lam₂, Fin.addCases z₁ z₂, Fin.addCases x₁ x₂, ?_⟩
    rw [TauCeti.ProjectiveTensor.mk_add, h₁, h₂, Fin.sum_univ_add]
    simp

private lemma atomProjToMolecule_injective :
    Function.Injective (atomProjToMolecule (X := X)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨n, lam, z, x, rfl⟩ := exists_fin_rep_projectiveTensor v
  have hzero : (∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i)) = 0 := by
    have hcoe := congrArg (fun γ : VectorBlochMoleculeSpace X ↦ γ.1) hv
    change (atomProjToDual (∑ i : Fin n, lam i •
      (⟨⟨blochAtom (z i).2, blochAtom_mem_blochAtomSubmodule (z i).2⟩ ⊗ₜ x i⟩ :
        TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X))) = 0 at hcoe
    simp only [map_sum, map_smul, atomProjToDual_apply_tmul, freeTensorBilin_blochAtom] at hcoe
    exact hcoe
  have hfib := sum_filter_smul_eq_of_isMoleculeRep_eq_zero lam z x hzero
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image z)
    (fun i _ ↦ Finset.mem_image_of_mem z (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hgroup : (∑ i ∈ Finset.univ.filter (fun i ↦ z i = w),
      lam i • (⟨⟨blochAtom (z i).2, blochAtom_mem_blochAtomSubmodule (z i).2⟩ ⊗ₜ x i⟩ :
        TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X)) =
      ⟨⟨blochAtom w.2, blochAtom_mem_blochAtomSubmodule w.2⟩ ⊗ₜ
        (∑ i ∈ Finset.univ.filter (fun i ↦ z i = w), lam i • x i)⟩ := by
    ext
    simp only [_root_.TensorProduct.tmul_sum]
    have hsum_coe : (∑ i ∈ Finset.univ.filter (fun i ↦ z i = w),
        lam i • (⟨⟨blochAtom (z i).2, blochAtom_mem_blochAtomSubmodule (z i).2⟩ ⊗ₜ x i⟩ :
          TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X)).toTensorProduct =
        ∑ i ∈ Finset.univ.filter (fun i ↦ z i = w),
          lam i • (⟨blochAtom (z i).2, blochAtom_mem_blochAtomSubmodule (z i).2⟩ ⊗ₜ[ℂ] x i) := by
      rw [← TauCeti.ProjectiveTensor.linearEquiv_apply]
      rw [map_sum (TauCeti.ProjectiveTensor.linearEquiv ℂ blochAtomSubmodule X)]
      simp only [TauCeti.ProjectiveTensor.linearEquiv_apply,
        TauCeti.ProjectiveTensor.toTensorProduct_smul]
    rw [hsum_coe]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hzi : z i = w := (Finset.mem_filter.mp hi).2
    subst hzi
    exact (_root_.TensorProduct.tmul_smul (lam i)
      (⟨blochAtom (z i).2, blochAtom_mem_blochAtomSubmodule (z i).2⟩ : blochAtomSubmodule)
      (x i)).symm
  rw [hgroup, hfib w, _root_.TensorProduct.tmul_zero, TauCeti.ProjectiveTensor.mk_zero]

private lemma atomProjToMolecule_surjective :
    Function.Surjective (atomProjToMolecule (X := X)) := by
  intro γ
  obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ
  refine ⟨∑ i : Fin n, lam i •
    (⟨⟨blochAtom (z i).2, blochAtom_mem_blochAtomSubmodule (z i).2⟩ ⊗ₜ x i⟩ :
      TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X), Subtype.ext ?_⟩
  change atomProjToDual _ = γ.1
  rw [(isMoleculeRep_iff γ lam z x).mp hrep]
  simp only [map_sum, map_smul, atomProjToDual_apply_tmul, freeTensorBilin_blochAtom]

end ProjectiveHelpers

/-! ### 2. Proposition 2.4 under the Genuine Projective Norm -/

/-- **Proposition 2.4 (`\label{teo-L}`, genuine projective norm, `main.tex` lines 700–704,
708–712)**: Under `main.tex` line 702's genuine projective norm $\pi$ on
`blochAtomSubmodule ⊗[ℂ] X` (`TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X`), the canonical
map sending `⟨⟨blochAtom hz, _⟩ ⊗ₜ x⟩` to `blochAtomTensorMol hz x` is a complex linear
isometric equivalence onto `VectorBlochMoleculeSpace X`, so $\|\gamma\| = \pi(\gamma)$ for
every $X$-valued Bloch molecule $\gamma$. -/
noncomputable def projectiveTensorMoleculeEquiv (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X ≃ₗᵢ[ℂ] VectorBlochMoleculeSpace X :=
  { LinearEquiv.ofBijective (atomProjToMolecule (X := X)).toLinearMap
      ⟨atomProjToMolecule_injective, atomProjToMolecule_surjective⟩ with
    norm_map' := (atomProjToMolecule (X := X)).norm_map }

section ProjectiveTensorMoleculeAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Evaluation of `projectiveTensorMoleculeEquiv X` on a pure tensor `⟨u ⊗ₜ x⟩` against
`f : NormBlochSpace (StrongDual ℂ X)`. -/
@[simp] theorem projectiveTensorMoleculeEquiv_apply_tmul (u : blochAtomSubmodule) (x : X)
    (f : NormBlochSpace (StrongDual ℂ X)) :
    (projectiveTensorMoleculeEquiv X ⟨u ⊗ₜ x⟩ :
      StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))) f =
      normBlochLinearizeEquiv (StrongDual ℂ X) f u.1 x := by
  change atomProjToDual ⟨u ⊗ₜ x⟩ f = _
  rw [atomProjToDual_apply_tmul, freeTensorBilin_apply]

/-- `projectiveTensorMoleculeEquiv X` maps `⟨⟨blochAtom hz, hu⟩ ⊗ₜ x⟩` to
`blochAtomTensorMol hz x`. -/
@[simp] theorem projectiveTensorMoleculeEquiv_apply_atom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hu : blochAtom hz ∈ blochAtomSubmodule) (x : X) :
    projectiveTensorMoleculeEquiv X ⟨⟨blochAtom hz, hu⟩ ⊗ₜ x⟩ = blochAtomTensorMol hz x := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f ↦ ?_)
  change (projectiveTensorMoleculeEquiv X ⟨⟨blochAtom hz, hu⟩ ⊗ₜ x⟩ :
    StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))) f =
    (blochAtomTensorMol hz x : StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))) f
  rw [projectiveTensorMoleculeEquiv_apply_tmul, normBlochLinearizeEquiv_apply_blochAtom,
    coe_blochAtomTensorMol, blochAtomTensor_apply]

/-- Inverse action of `projectiveTensorMoleculeEquiv X` on `blochAtomTensorMol hz x`. -/
@[simp] theorem projectiveTensorMoleculeEquiv_symm_blochAtomTensorMol {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    (projectiveTensorMoleculeEquiv X).symm (blochAtomTensorMol hz x) =
      ⟨⟨blochAtom hz, blochAtom_mem_blochAtomSubmodule hz⟩ ⊗ₜ x⟩ := by
  rw [LinearIsometryEquiv.symm_apply_eq, projectiveTensorMoleculeEquiv_apply_atom]

/-- Explicit norm equality (`Proposition 2.4`, `main.tex` line 710) under the genuine projective
norm on `TauCeti.ProjectiveTensor ℂ blochAtomSubmodule X`. -/
theorem norm_molecule_eq_projectiveTensor_norm (γ : VectorBlochMoleculeSpace X) :
    ‖γ.1‖ = ‖(projectiveTensorMoleculeEquiv X).symm γ‖ := by
  change ‖γ‖ = _
  exact ((projectiveTensorMoleculeEquiv X).symm.norm_map γ).symm

end ProjectiveTensorMoleculeAPI

/-! ### 3. Completed Projective Tensor Closure (`main.tex` line 1040) -/

section CompletedClosureHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private noncomputable def freeProjToDual :
    TauCeti.ProjectiveTensor ℂ BlochFreeSpace X →L[ℂ]
      StrongDual ℂ (NormBlochSpace (StrongDual ℂ X)) :=
  TauCeti.ProjectiveTensor.liftIsometry ℂ BlochFreeSpace X _ (freeTensorBilin (X := X))

private lemma freeProjToDual_apply_tmul (u : BlochFreeSpace) (x : X) :
    (freeProjToDual (X := X)) ⟨u ⊗ₜ x⟩ = (freeTensorBilin (X := X)) u x := by
  simp [freeProjToDual]

private lemma norm_freeProjToDual (v : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
    ‖freeProjToDual v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · calc
      ‖freeProjToDual v‖ ≤ ‖freeProjToDual (X := X)‖ * ‖v‖ :=
        (freeProjToDual (X := X)).le_opNorm v
      _ = ‖freeTensorBilin (X := X)‖ * ‖v‖ := by
            rw [freeProjToDual,
              (TauCeti.ProjectiveTensor.liftIsometry ℂ BlochFreeSpace X _).norm_map]
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right norm_freeTensorBilin_le (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  · obtain ⟨η, hη_norm, hη_val⟩ := exists_dual_vector'' ℂ v
    let T : BlochFreeSpace →L[ℂ] StrongDual ℂ X :=
      (TauCeti.ProjectiveTensor.liftIsometry ℂ BlochFreeSpace X ℂ).symm η
    have hT_norm : ‖T‖ ≤ 1 := by
      simpa [T, (TauCeti.ProjectiveTensor.liftIsometry ℂ BlochFreeSpace X ℂ).symm.norm_map]
        using hη_norm
    let f : NormBlochSpace (StrongDual ℂ X) := (normBlochLinearizeEquiv (StrongDual ℂ X)).symm T
    have hf_norm : ‖f‖ ≤ 1 := by
      simpa [f, (normBlochLinearizeEquiv (StrongDual ℂ X)).symm.norm_map] using hT_norm
    have hpair_all : ∀ t : BlochFreeSpace ⊗[ℂ] X, freeProjToDual ⟨t⟩ f = η ⟨t⟩ := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul u x =>
        rw [freeProjToDual_apply_tmul, freeTensorBilin_apply]
        dsimp only [f]
        rw [LinearIsometryEquiv.apply_symm_apply]
        dsimp only [T]
        rw [TauCeti.ProjectiveTensor.liftIsometry_symm_apply_apply]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [TauCeti.ProjectiveTensor.mk_add, map_add, map_add, add_apply, ih₁, ih₂]
    have hpair : freeProjToDual v f = η v := by
      rcases v with ⟨t₀⟩
      exact hpair_all t₀
    calc
      ‖v‖ = ‖η v‖ := by simp [hη_val]
      _ = ‖freeProjToDual v f‖ := by rw [hpair]
      _ ≤ ‖freeProjToDual v‖ * ‖f‖ := (freeProjToDual v).le_opNorm f
      _ ≤ ‖freeProjToDual v‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = ‖freeProjToDual v‖ := mul_one _

private noncomputable def completedFreeProjToDual :
    TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X →L[ℂ]
      StrongDual ℂ (NormBlochSpace (StrongDual ℂ X)) :=
  TauCeti.CompletedProjectiveTensor.liftIsometry ℂ BlochFreeSpace X _ (freeTensorBilin (X := X))

private lemma completedFreeProjToDual_coe (v : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
    completedFreeProjToDual v = freeProjToDual v :=
  TauCeti.CompletedProjectiveTensor.liftIsometry_coe (freeTensorBilin (X := X)) v

private lemma norm_completedFreeProjToDual
    (w : TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) :
    ‖completedFreeProjToDual w‖ = ‖w‖ := by
  refine UniformSpace.Completion.induction_on w
    (isClosed_eq (continuous_norm.comp (completedFreeProjToDual (X := X)).continuous)
      continuous_norm)
    fun v ↦ ?_
  rw [completedFreeProjToDual_coe, UniformSpace.Completion.norm_coe, norm_freeProjToDual]

private lemma freeProjToDual_mem_closure (v : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
    freeProjToDual v ∈ (VectorBlochMoleculeSpace X).topologicalClosure := by
  rcases v with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul u x =>
    change freeProjToDual ⟨u ⊗ₜ x⟩ ∈ closure (VectorBlochMoleculeSpace X : Set _)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha_mem, ha_dist⟩ :=
      Metric.mem_closure_iff.mp (dense_span_blochAtom u) (ε / (‖x‖ + 1)) (by positivity)
    let a₀ : blochAtomSubmodule := ⟨a, ha_mem⟩
    refine ⟨freeProjToDual ⟨a₀.1 ⊗ₜ x⟩, ?_, ?_⟩
    · have hmem := (atomProjToMolecule ⟨a₀ ⊗ₜ x⟩).2
      rwa [show (atomProjToMolecule ⟨a₀ ⊗ₜ x⟩).1 = freeProjToDual ⟨a₀.1 ⊗ₜ x⟩ from by
        change atomProjToDual ⟨a₀ ⊗ₜ x⟩ = freeProjToDual ⟨a₀.1 ⊗ₜ x⟩
        rw [atomProjToDual_apply_tmul, freeProjToDual_apply_tmul]] at hmem
    · rw [dist_eq_norm, freeProjToDual_apply_tmul, freeProjToDual_apply_tmul,
        ← sub_apply, ← map_sub (freeTensorBilin (X := X)) u a₀.1,
        ← freeProjToDual_apply_tmul, norm_freeProjToDual,
        TauCeti.ProjectiveTensor.norm_mk_tmul]
      rw [dist_eq_norm] at ha_dist
      have h1 : ‖u - a₀.1‖ * ‖x‖ ≤ (ε / (‖x‖ + 1)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ha_dist.le (norm_nonneg x)
      have h2 : (ε / (‖x‖ + 1)) * ‖x‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg x]
      exact h1.trans_lt h2
  | add t₁ t₂ ih₁ ih₂ =>
    rw [TauCeti.ProjectiveTensor.mk_add, map_add]
    exact Submodule.add_mem _ ih₁ ih₂

private lemma completedFreeProjToDual_mem_closure
    (w : TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) :
    completedFreeProjToDual w ∈ (VectorBlochMoleculeSpace X).topologicalClosure := by
  refine UniformSpace.Completion.induction_on w
    ((Submodule.isClosed_topologicalClosure _).preimage
      (completedFreeProjToDual (X := X)).continuous)
    fun v ↦ ?_
  rw [completedFreeProjToDual_coe]
  exact freeProjToDual_mem_closure v

private noncomputable def completedProjToClosure :
    TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X →ₗᵢ[ℂ]
      (VectorBlochMoleculeSpace X).topologicalClosure where
  toFun w := ⟨completedFreeProjToDual w, completedFreeProjToDual_mem_closure w⟩
  map_add' w₁ w₂ := Subtype.ext (map_add completedFreeProjToDual w₁ w₂)
  map_smul' c w := Subtype.ext (map_smul completedFreeProjToDual c w)
  norm_map' w := norm_completedFreeProjToDual w

private lemma completedProjToClosure_surjective :
    Function.Surjective (completedProjToClosure (X := X)) := by
  have hclosed : IsClosed (Set.range (completedProjToClosure (X := X))) :=
    (completedProjToClosure (X := X)).isometry.antilipschitzWith.isClosed_range
      (completedProjToClosure (X := X)).isometry.uniformContinuous
  intro y
  suffices y ∈ Set.range (completedProjToClosure (X := X)) from this
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hy_mem : y.1 ∈ closure (VectorBlochMoleculeSpace X : Set _) := by
    rw [← Submodule.topologicalClosure_coe]
    exact y.2
  obtain ⟨γ₀, hγ₀_mem, hγ₀_dist⟩ := Metric.mem_closure_iff.mp hy_mem ε hε
  obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace ⟨γ₀, hγ₀_mem⟩
  let w : TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X :=
    ∑ i : Fin n, lam i • ((⟨blochAtom (z i).2 ⊗ₜ x i⟩ :
      TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
      TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X)
  refine ⟨completedProjToClosure w, ⟨w, rfl⟩, ?_⟩
  have hcoe : (completedProjToClosure w).1 = γ₀ := by
    change completedFreeProjToDual w = γ₀
    dsimp only [w]
    simp only [map_sum, map_smul, completedFreeProjToDual_coe, freeProjToDual_apply_tmul,
      freeTensorBilin_blochAtom]
    exact ((isMoleculeRep_iff ⟨γ₀, hγ₀_mem⟩ lam z x).mp hrep).symm
  change dist y.1 (completedProjToClosure w).1 < ε
  rwa [hcoe]

end CompletedClosureHelpers

/-- **Completion identification (`main.tex` line 1040)**:
The completed projective tensor product $\mathcal{G}(\mathbb{D}) \widehat{\otimes}_\pi X$
is linearly and isometrically equivalent to the closure
$\overline{\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X} \subseteq \widehat{\mathcal{B}}(\mathbb{D},
X^*)^*$, sending `⟨blochAtom hz ⊗ₜ x⟩` to `⟨blochAtomTensor hz x, ...⟩`. -/
noncomputable def completedProjectiveBlochClosureEquiv (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X ≃ₗᵢ[ℂ]
      (VectorBlochMoleculeSpace X).topologicalClosure :=
  LinearIsometryEquiv.ofSurjective (completedProjToClosure (X := X))
    completedProjToClosure_surjective

section CompletedClosureAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Evaluation of `completedProjectiveBlochClosureEquiv X` on a pure completed projective tensor
`⟨u ⊗ₜ x⟩` against `f : NormBlochSpace (StrongDual ℂ X)`. -/
theorem completedProjectiveBlochClosureEquiv_apply_coe_tmul (u : BlochFreeSpace) (x : X)
    (f : NormBlochSpace (StrongDual ℂ X)) :
    (completedProjectiveBlochClosureEquiv X
      ((⟨u ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
        TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X)).1 f =
      normBlochLinearizeEquiv (StrongDual ℂ X) f u x := by
  change completedFreeProjToDual (⟨u ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) f = _
  rw [completedFreeProjToDual_coe, freeProjToDual_apply_tmul, freeTensorBilin_apply]

/-- `completedProjectiveBlochClosureEquiv X` sends the completed pure atom tensor
`⟨blochAtom hz ⊗ₜ x⟩` to `⟨blochAtomTensor hz x, ...⟩`. -/
@[simp] theorem completedProjectiveBlochClosureEquiv_apply_tmul {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    completedProjectiveBlochClosureEquiv X
      ((⟨blochAtom hz ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
        TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) =
      ⟨blochAtomTensor hz x,
        Submodule.le_topologicalClosure _ (blochAtomTensor_mem_vectorBlochMoleculeSpace hz x)⟩ := by
  refine Subtype.ext ?_
  change completedFreeProjToDual (⟨blochAtom hz ⊗ₜ x⟩ :
    TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) = blochAtomTensor hz x
  rw [completedFreeProjToDual_coe, freeProjToDual_apply_tmul, freeTensorBilin_blochAtom hz x]

/-- Inverse action of `completedProjectiveBlochClosureEquiv X` on an elementary Bloch tensor atom
in the closure. -/
@[simp] theorem completedProjectiveBlochClosureEquiv_symm_atom {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    (completedProjectiveBlochClosureEquiv X).symm
      ⟨blochAtomTensor hz x,
        Submodule.le_topologicalClosure _ (blochAtomTensor_mem_vectorBlochMoleculeSpace hz x)⟩ =
      ((⟨blochAtom hz ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
        TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) := by
  rw [LinearIsometryEquiv.symm_apply_eq, completedProjectiveBlochClosureEquiv_apply_tmul]

end CompletedClosureAPI

/-! ### 4. Corollary 2.9 (`\label{theo-dual-classic}`, `main.tex` lines 1040–1055) -/

/-- **Corollary 2.9 (`\label{theo-dual-classic}`, `main.tex` lines 1042–1055)**:
For every complex normed space $X$ (with no completeness assumption on $X$),
$\widehat{\mathcal{B}}(\mathbb{D}, X^*)$ is linearly and isometrically equivalent to
$(\mathcal{G}(\mathbb{D}) \widehat{\otimes}_\pi X)^*$ via
`(normBlochLinearizeEquiv (StrongDual ℂ X)).trans
(TauCeti.CompletedProjectiveTensor.liftIsometry ℂ BlochFreeSpace X ℂ)`. -/
noncomputable def normBlochDualProjectiveEquiv (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    NormBlochSpace (StrongDual ℂ X) ≃ₗᵢ[ℂ]
      StrongDual ℂ (TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) :=
  (normBlochLinearizeEquiv (StrongDual ℂ X)).trans
    (TauCeti.CompletedProjectiveTensor.liftIsometry ℂ BlochFreeSpace X ℂ)

section DualProjectiveAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Evaluation of `normBlochDualProjectiveEquiv X f` on a completed pure tensor `⟨u ⊗ₜ x⟩`. -/
theorem normBlochDualProjectiveEquiv_apply_coe_tmul
    (f : NormBlochSpace (StrongDual ℂ X)) (u : BlochFreeSpace) (x : X) :
    normBlochDualProjectiveEquiv X f
      ((⟨u ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
        TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) =
      normBlochLinearizeEquiv (StrongDual ℂ X) f u x := by
  dsimp [normBlochDualProjectiveEquiv]
  rw [TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
    TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]

/-- Evaluation of `normBlochDualProjectiveEquiv X f` on a completed elementary atom tensor
`⟨blochAtom hz ⊗ₜ x⟩` equals `deriv f z x`. -/
@[simp] theorem normBlochDualProjectiveEquiv_apply_tmul
    (f : NormBlochSpace (StrongDual ℂ X)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    normBlochDualProjectiveEquiv X f
      ((⟨blochAtom hz ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
        TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) =
      deriv f z x := by
  rw [normBlochDualProjectiveEquiv_apply_coe_tmul, normBlochLinearizeEquiv_apply_blochAtom]

/-- Inverse formula for `Corollary 2.9` (`main.tex` line 1052):
$\langle \Lambda^{-1}(\varphi)'(z), x \rangle = \varphi(\gamma_z \otimes x)$. -/
@[simp] theorem deriv_normBlochDualProjectiveEquiv_symm_of_mem
    (φ : StrongDual ℂ (TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    deriv ((normBlochDualProjectiveEquiv X).symm φ) z x =
      φ ((⟨blochAtom hz ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
        TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X) := by
  rw [← normBlochDualProjectiveEquiv_apply_tmul ((normBlochDualProjectiveEquiv X).symm φ) hz x,
    LinearIsometryEquiv.apply_symm_apply]

end DualProjectiveAPI

section DualCongr

private noncomputable def dualCongr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    StrongDual ℂ E ≃ₗᵢ[ℂ] StrongDual ℂ F where
  toFun φ := φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun ψ := ψ.comp e.toLinearIsometry.toContinuousLinearMap
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv φ := by ext y; simp
  right_inv ψ := by ext y; simp
  norm_map' φ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ ?_
      change ‖φ (e.symm y)‖ ≤ ‖φ‖ * ‖y‖
      exact (φ.le_opNorm (e.symm y)).trans_eq (by rw [e.symm.norm_map])
    · change ‖φ‖ ≤ ‖φ.comp e.symm.toLinearIsometry.toContinuousLinearMap‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h : φ x = (φ.comp e.symm.toLinearIsometry.toContinuousLinearMap) (e x) := by simp
      rw [h]
      exact ((φ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e x)).trans_eq
        (by rw [e.norm_map])

private lemma dualCongr_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (φ : StrongDual ℂ E) (y : F) :
    dualCongr e φ y = φ (e.symm y) := rfl

end DualCongr

/-- **Corollary 2.9 (`\label{theo-dual-classic}`, closure dual form, `main.tex` lines
1040–1055)**: $\widehat{\mathcal{B}}(\mathbb{D}, X^*)$ is linearly and isometrically equivalent
to the dual of `(VectorBlochMoleculeSpace X).topologicalClosure` inside
$\widehat{\mathcal{B}}(\mathbb{D}, X^*)^*$. -/
noncomputable def normBlochDualMoleculeClosureEquiv (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    NormBlochSpace (StrongDual ℂ X) ≃ₗᵢ[ℂ]
      StrongDual ℂ (VectorBlochMoleculeSpace X).topologicalClosure :=
  (normBlochDualProjectiveEquiv X).trans (dualCongr (completedProjectiveBlochClosureEquiv X))

section DualMoleculeClosureAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Evaluation of `normBlochDualMoleculeClosureEquiv X f` on any functional
`u : (VectorBlochMoleculeSpace X).topologicalClosure` is `u.1 f`. -/
theorem normBlochDualMoleculeClosureEquiv_apply
    (f : NormBlochSpace (StrongDual ℂ X))
    (u : (VectorBlochMoleculeSpace X).topologicalClosure) :
    normBlochDualMoleculeClosureEquiv X f u = u.1 f := by
  let L₁ : TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X →L[ℂ] ℂ :=
    (normBlochDualMoleculeClosureEquiv X f).comp
      (completedProjectiveBlochClosureEquiv X).toLinearIsometry.toContinuousLinearMap
  let L₂ : TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (completedProjectiveBlochClosureEquiv X w).1 f
        map_add' := fun w₁ w₂ ↦ by simp
        map_smul' := fun c w ↦ by simp }
      ‖f‖ fun w ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h := (completedProjectiveBlochClosureEquiv X w).1.le_opNorm f
        have hnorm : ‖(completedProjectiveBlochClosureEquiv X w).1‖ = ‖w‖ :=
          (completedProjectiveBlochClosureEquiv X).norm_map w
        rw [hnorm] at h
        exact h.trans_eq (mul_comm _ _)
  have hL : L₁ = L₂ := TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun v x ↦ by
    change normBlochDualMoleculeClosureEquiv X f (completedProjectiveBlochClosureEquiv X
      ((⟨v ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
        TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X)) =
      (completedProjectiveBlochClosureEquiv X
        ((⟨v ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace X) :
          TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace X)).1 f
    rw [completedProjectiveBlochClosureEquiv_apply_coe_tmul]
    dsimp only [normBlochDualMoleculeClosureEquiv]
    rw [LinearIsometryEquiv.trans_apply, dualCongr_apply, LinearIsometryEquiv.symm_apply_apply,
      normBlochDualProjectiveEquiv_apply_coe_tmul]
  obtain ⟨w, rfl⟩ := (completedProjectiveBlochClosureEquiv X).surjective u
  exact DFunLike.congr_fun hL w

/-- Evaluation of `normBlochDualMoleculeClosureEquiv X f` on an embedded molecule
`γ : VectorBlochMoleculeSpace X` equals `γ.1 f`. -/
@[simp] theorem normBlochDualMoleculeClosureEquiv_apply_coe
    (f : NormBlochSpace (StrongDual ℂ X)) (γ : VectorBlochMoleculeSpace X) :
    normBlochDualMoleculeClosureEquiv X f ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ =
      γ.1 f :=
  normBlochDualMoleculeClosureEquiv_apply f ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩

/-- Evaluation of `normBlochDualMoleculeClosureEquiv X f` on an elementary Bloch tensor atom in
the closure equals `deriv f z x`. -/
@[simp] theorem normBlochDualMoleculeClosureEquiv_apply_atom
    (f : NormBlochSpace (StrongDual ℂ X)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    normBlochDualMoleculeClosureEquiv X f
      ⟨blochAtomTensor hz x,
        Submodule.le_topologicalClosure _ (blochAtomTensor_mem_vectorBlochMoleculeSpace hz x)⟩ =
      deriv f z x := by
  rw [normBlochDualMoleculeClosureEquiv_apply, blochAtomTensor_apply]

/-- Inverse formula for `normBlochDualMoleculeClosureEquiv` (`Corollary 2.9`,
`main.tex` line 1052): $\langle \Lambda^{-1}(\varphi)'(z), x \rangle =
  \varphi(\gamma_z \otimes x)$. -/
@[simp] theorem deriv_normBlochDualMoleculeClosureEquiv_symm_of_mem
    (φ : StrongDual ℂ (VectorBlochMoleculeSpace X).topologicalClosure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    deriv ((normBlochDualMoleculeClosureEquiv X).symm φ) z x =
      φ ⟨blochAtomTensor hz x,
        Submodule.le_topologicalClosure _ (blochAtomTensor_mem_vectorBlochMoleculeSpace hz x)⟩ := by
  rw [← normBlochDualMoleculeClosureEquiv_apply_atom
      ((normBlochDualMoleculeClosureEquiv X).symm φ) hz x,
    LinearIsometryEquiv.apply_symm_apply]

/-- Counterexample refuting the literal unprimed inverse identity
$\langle \Lambda^{-1}(\varphi)(z), x \rangle = \langle \varphi, \gamma_z \otimes x \rangle$ at
`main.tex` line 1052 (`Corollary 2.9`): at $X = \mathbb{C}$, $z = 0$, $x = 1$, taking
$\varphi = \Lambda(f_0)$ with $f_0(w) = w \cdot \mathrm{id}_{\mathbb{C}}$ gives
$\Lambda^{-1}(\varphi)(0)(1) = 0 \ne 1 = \varphi(\gamma_0 \otimes 1)$. -/
theorem exists_normBlochDualProjectiveEquiv_symm_apply_ne :
    ∃ (φ : StrongDual ℂ (TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace ℂ))
      (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (x : ℂ),
      ((normBlochDualProjectiveEquiv ℂ).symm φ) z x ≠
        φ ((⟨blochAtom hz ⊗ₜ x⟩ : TauCeti.ProjectiveTensor ℂ BlochFreeSpace ℂ) :
          TauCeti.CompletedProjectiveTensor ℂ BlochFreeSpace ℂ) := by
  have hz₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let f₀ : NormBlochSpace (StrongDual ℂ ℂ) :=
    NormBlochSpace.smulVec (blochTestFun hz₀) (ContinuousLinearMap.id ℂ ℂ)
  refine ⟨normBlochDualProjectiveEquiv ℂ f₀, 0, hz₀, 1, ?_⟩
  rw [LinearIsometryEquiv.symm_apply_apply, normBlochDualProjectiveEquiv_apply_tmul,
    NormBlochSpace.apply_zero, zero_apply,
    NormBlochSpace.deriv_smulVec_of_mem _ _ hz₀, deriv_blochTestFun_self hz₀]
  simp

/-- Closure-dual counterexample refuting the literal unprimed inverse identity
$\langle \Lambda^{-1}(\varphi)(z), x \rangle = \langle \varphi, \gamma_z \otimes x \rangle$ at
`main.tex` line 1052 (`Corollary 2.9`). -/
theorem exists_normBlochDualMoleculeClosureEquiv_symm_apply_ne :
    ∃ (φ : StrongDual ℂ (VectorBlochMoleculeSpace ℂ).topologicalClosure)
      (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (x : ℂ),
      ((normBlochDualMoleculeClosureEquiv ℂ).symm φ) z x ≠
        φ ⟨blochAtomTensor hz x,
          Submodule.le_topologicalClosure _ (blochAtomTensor_mem_vectorBlochMoleculeSpace hz x)⟩
            := by
  have hz₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let f₀ : NormBlochSpace (StrongDual ℂ ℂ) :=
    NormBlochSpace.smulVec (blochTestFun hz₀) (ContinuousLinearMap.id ℂ ℂ)
  refine ⟨normBlochDualMoleculeClosureEquiv ℂ f₀, 0, hz₀, 1, ?_⟩
  rw [LinearIsometryEquiv.symm_apply_apply, normBlochDualMoleculeClosureEquiv_apply_atom,
    NormBlochSpace.apply_zero, zero_apply,
    NormBlochSpace.deriv_smulVec_of_mem _ _ hz₀, deriv_blochTestFun_self hz₀]
  simp

end DualMoleculeClosureAPI

end Papers.arxiv_2308_03491
