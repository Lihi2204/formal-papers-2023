module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid Mannan, "Homotopy types of truncated
   projective resolutions", arXiv:2308.11871, https://arxiv.org/abs/2308.11871, DOI:
   https://doi.org/10.4310/HHA.2007.v9.n2.a16. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Papers.arxiv_2308_11871.Dual

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Injective Stabilization for Truncated Resolutions

This file formalizes Section 3 of W. H. Mannan, *"Homotopy types of truncated projective
resolutions"* (`arXiv:2308.11871`, *Homology, Homotopy and Applications* 9(2), 445–449, 2007) over
an arbitrary unital ring `R` using right `R`-modules (`ModuleCat.{v} Rᵐᵒᵖ`).

## Main declarations

- `Papers.arxiv_2308_11871.mannanAlternatingInjective`: `Module.Injective Rᵐᵒᵖ` for alternating
  stabilizing modules `T'ᵢ` and `S'ᵢ` (`i ≤ n`).
- `Papers.arxiv_2308_11871.mannanInjectiveHomotopyEquiv` and its degree-`0` coaugmentation
  compatibility theorems (`_hom_f_zero_comp_of_pos`, `_inv_f_zero_comp_of_pos`,
  `_hom_f_zero_comp_zero`, `_inv_f_zero_comp_zero`).
- `Papers.arxiv_2308_11871.mannanInjectiveStabilization`: dual theorem for length-`n` truncated
  injective resolutions `(I, η)` and `(J, η')` of a right `R`-module `M`, covering all truncation
  lengths `n : ℕ`.
- `Papers.arxiv_2308_11871.mannanInjectiveStabilizationOfLinearEquiv`: specialization for `0 < n`
  with explicit kernel identifications `M ≃ₗ[Rᵐᵒᵖ] ker ∂⁰` and `M ≃ₗ[Rᵐᵒᵖ] ker (∂')⁰`.
- `Papers.arxiv_2308_11871.mannanOfInjectiveResolution`: categorical corollary for Mathlib's
  `CategoryTheory.InjectiveResolution`.

## Source correspondence

- `main.tex`:
  - Section 3 Theorem (`thm`, lines 408–419): `mannanAlternatingInjective`,
    `mannanInjectiveHomotopyEquiv`, `mannanInjectiveStabilization`,
    `mannanInjectiveStabilizationOfLinearEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits Opposite

section InjectiveMain

universe u v

variable {R : Type u} [Ring R]

private lemma category_injective_of_module_injective
    {I : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ} {n : ℕ}
    (hI : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i)) :
    ∀ i ≤ n, Injective (I.X i) := fun i hi ↦
  let _ : Module.Injective Rᵐᵒᵖ (I.X i) := hI i hi
  Module.injective_object_of_injective_module Rᵐᵒᵖ (I.X i)

private lemma module_injective_of_stabilizeAltObj
    (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ}
    (hI : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJ : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (J.X i)) :
    ∀ i ≤ n, Module.Injective Rᵐᵒᵖ ↥(stabilizeAltObj I.X J.X i) := fun i hi ↦ by
  have hcI : ∀ k ≤ n, Injective (I.X k) := category_injective_of_module_injective hI
  have hcJ : ∀ k ≤ n, Injective (J.X k) := category_injective_of_module_injective hJ
  have hc : Injective (stabilizeAltObj I.X J.X i) :=
    injective_stabilizeAltObj i (fun k hk ↦ hcI k (hk.trans hi))
      (fun k hk ↦ hcJ k (hk.trans hi))
  exact @Module.injective_module_of_injective_object Rᵐᵒᵖ
    ↥(stabilizeAltObj I.X J.X i) _ _ _ hc

private lemma comp_eq_zero_of_range_eq_ker {B C : ModuleCat.{v} Rᵐᵒᵖ}
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : M →ₗ[Rᵐᵒᵖ] B) (g : B ⟶ C) (h : LinearMap.range f = LinearMap.ker g.hom) :
    ModuleCat.ofHom f ≫ g = 0 := by
  apply ModuleCat.hom_ext
  ext x
  have hx : f x ∈ LinearMap.ker g.hom := h ▸ ⟨x, rfl⟩
  exact LinearMap.mem_ker.mp hx

private lemma exact_coaug_of_range_eq_ker (I : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] (η : M →ₗ[Rᵐᵒᵖ] I.X 0)
    (h : LinearMap.range η = LinearMap.ker (I.d 0 1).hom) :
    (ShortComplex.mk (ModuleCat.ofHom η) (I.d 0 1)
      (by exact comp_eq_zero_of_range_eq_ker η (I.d 0 1) h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact h

private lemma exactAt_cochain_of_range_eq_ker (I : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (k : ℕ)
    (hk : 1 ≤ k)
    (h : LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom) :
    I.ExactAt k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at h
  rw [I.exactAt_iff' m (m + 1) (m + 2) (by simp) (by simp)]
  exact ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ h

/-- Alternating stabilizing right `R`-modules `T'ᵢ` and `S'ᵢ` are injective for all `0 ≤ i ≤ n`
whenever all `Iⁱ` and `Jⁱ` (`0 ≤ i ≤ n`) are injective right `R`-modules. -/
theorem mannanAlternatingInjective (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ}
    (hIinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (J.X i)) :
    ∀ i ≤ n,
      Module.Injective Rᵐᵒᵖ ↥(stabilizeAltObj I.X J.X i) ∧
        Module.Injective Rᵐᵒᵖ ↥(stabilizeAltObj J.X I.X i) :=
  fun i hi ↦
    ⟨module_injective_of_stabilizeAltObj I J hIinj hJinj i hi,
      module_injective_of_stabilizeAltObj J I hJinj hIinj i hi⟩

/-- Constructive cochain homotopy equivalence between the top-stabilized truncated cochain
complexes `stabilizeTopCochain I n (S'ₙ)` and `stabilizeTopCochain J n (T'ₙ)` of two length-`n`
truncated injective resolutions `(I, η)` and `(J, η')` of a right `R`-module `M`. -/
def mannanInjectiveHomotopyEquiv (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (η : M →ₗ[Rᵐᵒᵖ] I.X 0) (η' : M →ₗ[Rᵐᵒᵖ] J.X 0)
    (hη : Function.Injective η) (hη' : Function.Injective η')
    (hI₀ : 0 < n → LinearMap.range η = LinearMap.ker (I.d 0 1).hom)
    (hJ₀ : 0 < n → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom)
    (hI : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom)
    (hJ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom)
    (hIinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (J.X i)) :
    HomotopyEquiv (stabilizeTopCochain I n (stabilizeAltObj J.X I.X n))
      (stabilizeTopCochain J n (stabilizeAltObj I.X J.X n)) :=
  stabilizeTopHomotopyEquivOfInjective I J n (ModuleCat.ofHom η) (ModuleCat.ofHom η')
    ((ModuleCat.mono_iff_injective _).mpr hη) ((ModuleCat.mono_iff_injective _).mpr hη')
    (fun hn ↦ comp_eq_zero_of_range_eq_ker η (I.d 0 1) (hI₀ hn))
    (fun hn ↦ comp_eq_zero_of_range_eq_ker η' (J.d 0 1) (hJ₀ hn))
    (fun hn ↦ exact_coaug_of_range_eq_ker I η (hI₀ hn))
    (fun hn ↦ exact_coaug_of_range_eq_ker J η' (hJ₀ hn))
    (fun k hk1 hkn ↦ exactAt_cochain_of_range_eq_ker I k hk1 (hI k hk1 hkn))
    (fun k hk1 hkn ↦ exactAt_cochain_of_range_eq_ker J k hk1 (hJ k hk1 hkn))
    (category_injective_of_module_injective hIinj)
    (category_injective_of_module_injective hJinj)

/-- Forward degree-`0` coaugmentation compatibility for `mannanInjectiveHomotopyEquiv` when
`0 < n`. -/
@[reassoc]
theorem mannanInjectiveHomotopyEquiv_hom_f_zero_comp_of_pos
    (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ} (hn : 0 < n)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (η : M →ₗ[Rᵐᵒᵖ] I.X 0) (η' : M →ₗ[Rᵐᵒᵖ] J.X 0)
    (hη : Function.Injective η) (hη' : Function.Injective η')
    (hI₀ : 0 < n → LinearMap.range η = LinearMap.ker (I.d 0 1).hom)
    (hJ₀ : 0 < n → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom)
    (hI : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom)
    (hJ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom)
    (hIinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (J.X i)) :
    ModuleCat.ofHom η ≫
        (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv ≫
        (mannanInjectiveHomotopyEquiv I J n η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj).hom.f 0 =
      ModuleCat.ofHom η' ≫
        (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv := by
  rw [mannanInjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfInjective_hom_f_zero_comp_of_pos I J hn (ModuleCat.ofHom η)
    (ModuleCat.ofHom η') _ _ _ _ _ _ _ _ _ _

/-- Backward degree-`0` coaugmentation compatibility for `mannanInjectiveHomotopyEquiv` when
`0 < n`. -/
@[reassoc]
theorem mannanInjectiveHomotopyEquiv_inv_f_zero_comp_of_pos
    (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ} (hn : 0 < n)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (η : M →ₗ[Rᵐᵒᵖ] I.X 0) (η' : M →ₗ[Rᵐᵒᵖ] J.X 0)
    (hη : Function.Injective η) (hη' : Function.Injective η')
    (hI₀ : 0 < n → LinearMap.range η = LinearMap.ker (I.d 0 1).hom)
    (hJ₀ : 0 < n → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom)
    (hI : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom)
    (hJ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom)
    (hIinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (J.X i)) :
    ModuleCat.ofHom η' ≫
        (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv ≫
        (mannanInjectiveHomotopyEquiv I J n η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj).inv.f 0 =
      ModuleCat.ofHom η ≫
        (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv := by
  rw [mannanInjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfInjective_inv_f_zero_comp_of_pos I J hn (ModuleCat.ofHom η)
    (ModuleCat.ofHom η') _ _ _ _ _ _ _ _ _ _

/-- Forward degree-`0` coaugmentation compatibility for `mannanInjectiveHomotopyEquiv` at
truncation length `n = 0`. -/
@[reassoc]
theorem mannanInjectiveHomotopyEquiv_hom_f_zero_comp_zero
    (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (η : M →ₗ[Rᵐᵒᵖ] I.X 0) (η' : M →ₗ[Rᵐᵒᵖ] J.X 0)
    (hη : Function.Injective η) (hη' : Function.Injective η')
    (hI₀ : 0 < 0 → LinearMap.range η = LinearMap.ker (I.d 0 1).hom)
    (hJ₀ : 0 < 0 → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom)
    (hI : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom)
    (hJ : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom)
    (hIinj : ∀ i ≤ 0, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ 0, Module.Injective Rᵐᵒᵖ (J.X i)) :
    ModuleCat.ofHom η ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq I 0 (stabilizeAltObj J.X I.X 0)).inv ≫
        (mannanInjectiveHomotopyEquiv I J 0 η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj).hom.f 0 =
      ModuleCat.ofHom η' ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq J 0 (stabilizeAltObj I.X J.X 0)).inv := by
  rw [mannanInjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfInjective_hom_f_zero_comp_zero I J (ModuleCat.ofHom η)
    (ModuleCat.ofHom η') _ _ _ _ _ _ _ _ _ _

/-- Backward degree-`0` coaugmentation compatibility for `mannanInjectiveHomotopyEquiv` at
truncation length `n = 0`. -/
@[reassoc]
theorem mannanInjectiveHomotopyEquiv_inv_f_zero_comp_zero
    (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (η : M →ₗ[Rᵐᵒᵖ] I.X 0) (η' : M →ₗ[Rᵐᵒᵖ] J.X 0)
    (hη : Function.Injective η) (hη' : Function.Injective η')
    (hI₀ : 0 < 0 → LinearMap.range η = LinearMap.ker (I.d 0 1).hom)
    (hJ₀ : 0 < 0 → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom)
    (hI : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom)
    (hJ : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom)
    (hIinj : ∀ i ≤ 0, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ 0, Module.Injective Rᵐᵒᵖ (J.X i)) :
    ModuleCat.ofHom η' ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq J 0 (stabilizeAltObj I.X J.X 0)).inv ≫
        (mannanInjectiveHomotopyEquiv I J 0 η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj).inv.f 0 =
      ModuleCat.ofHom η ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq I 0 (stabilizeAltObj J.X I.X 0)).inv := by
  rw [mannanInjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfInjective_inv_f_zero_comp_zero I J (ModuleCat.ofHom η)
    (ModuleCat.ofHom η') _ _ _ _ _ _ _ _ _ _

/-- Let `R` be a ring and let `(I, η)` and `(J, η')` be length-`n` truncated injective resolutions
of the same right `R`-module `M`. Then the alternating stabilizing modules `T'ᵢ, S'ᵢ` (`0 ≤ i ≤ n`)
are injective, and the top-stabilized truncated cochain complexes
`I⁰ → … → Iⁿ⁻¹ → Iⁿ ⊕ S'ₙ` and `J⁰ → … → Jⁿ⁻¹ → Jⁿ ⊕ T'ₙ` are cochain homotopy equivalent
compatibly with the coaugmentations from `M`. -/
theorem mannanInjectiveStabilization (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (η : M →ₗ[Rᵐᵒᵖ] I.X 0) (η' : M →ₗ[Rᵐᵒᵖ] J.X 0)
    (hη : Function.Injective η) (hη' : Function.Injective η')
    (hI₀ : 0 < n → LinearMap.range η = LinearMap.ker (I.d 0 1).hom)
    (hJ₀ : 0 < n → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom)
    (hI : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom)
    (hJ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom)
    (hIinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (J.X i)) :
    (∀ i ≤ n,
      Module.Injective Rᵐᵒᵖ ↥(stabilizeAltObj I.X J.X i) ∧
        Module.Injective Rᵐᵒᵖ ↥(stabilizeAltObj J.X I.X i)) ∧
      ∃ e : HomotopyEquiv (stabilizeTopCochain I n (stabilizeAltObj J.X I.X n))
          (stabilizeTopCochain J n (stabilizeAltObj I.X J.X n)),
        (∀ hn : 0 < n,
          ModuleCat.ofHom η ≫
              (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv ≫
              e.hom.f 0 =
            ModuleCat.ofHom η' ≫
              (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv ∧
          ModuleCat.ofHom η' ≫
              (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv ≫
              e.inv.f 0 =
            ModuleCat.ofHom η ≫
              (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv) ∧
        (∀ hn : n = 0,
          ModuleCat.ofHom η ≫ (I.XIsoOfEq hn.symm).hom ≫ biprod.inl ≫
              (stabilizeTopCochainXIsoEq I n (stabilizeAltObj J.X I.X n)).inv ≫
              ((stabilizeTopCochain I n (stabilizeAltObj J.X I.X n)).XIsoOfEq hn).hom ≫
              e.hom.f 0 =
            ModuleCat.ofHom η' ≫ (J.XIsoOfEq hn.symm).hom ≫ biprod.inl ≫
              (stabilizeTopCochainXIsoEq J n (stabilizeAltObj I.X J.X n)).inv ≫
              ((stabilizeTopCochain J n (stabilizeAltObj I.X J.X n)).XIsoOfEq hn).hom ∧
          ModuleCat.ofHom η' ≫ (J.XIsoOfEq hn.symm).hom ≫ biprod.inl ≫
              (stabilizeTopCochainXIsoEq J n (stabilizeAltObj I.X J.X n)).inv ≫
              ((stabilizeTopCochain J n (stabilizeAltObj I.X J.X n)).XIsoOfEq hn).hom ≫
              e.inv.f 0 =
            ModuleCat.ofHom η ≫ (I.XIsoOfEq hn.symm).hom ≫ biprod.inl ≫
              (stabilizeTopCochainXIsoEq I n (stabilizeAltObj J.X I.X n)).inv ≫
              ((stabilizeTopCochain I n (stabilizeAltObj J.X I.X n)).XIsoOfEq hn).hom) := by
  refine ⟨mannanAlternatingInjective I J hIinj hJinj,
    mannanInjectiveHomotopyEquiv I J n η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj,
    fun hn ↦ ⟨mannanInjectiveHomotopyEquiv_hom_f_zero_comp_of_pos
        I J hn η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj,
      mannanInjectiveHomotopyEquiv_inv_f_zero_comp_of_pos
        I J hn η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj⟩, ?_⟩
  intro hn
  subst hn
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id]
  exact ⟨mannanInjectiveHomotopyEquiv_hom_f_zero_comp_zero
      I J η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj,
    mannanInjectiveHomotopyEquiv_inv_f_zero_comp_zero
      I J η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj⟩

/-- Given two injective resolutions `(I, ∂)` and `(J, ∂')` of a right `R`-module `M` truncated
after degree `n > 0` (witnessed by linear isomorphisms `M ≃ₗ[Rᵐᵒᵖ] ker ∂⁰` and
`M ≃ₗ[Rᵐᵒᵖ] ker (∂')⁰`), the alternating stabilizing modules `T'ᵢ, S'ᵢ` (`0 ≤ i ≤ n`) are
injective, and the top-stabilized truncated cochain complexes `I⁰ → … → Iⁿ⁻¹ → Iⁿ ⊕ S'ₙ` and
`J⁰ → … → Jⁿ⁻¹ → Jⁿ ⊕ T'ₙ` are cochain homotopy equivalent compatibly with the coaugmentations
into `I⁰` and `J⁰`. -/
theorem mannanInjectiveStabilizationOfLinearEquiv
    (I J : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ} (hn : 0 < n)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (eI : M ≃ₗ[Rᵐᵒᵖ] LinearMap.ker (I.d 0 1).hom)
    (eJ : M ≃ₗ[Rᵐᵒᵖ] LinearMap.ker (J.d 0 1).hom)
    (hI : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom)
    (hJ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom)
    (hIinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (I.X i))
    (hJinj : ∀ i ≤ n, Module.Injective Rᵐᵒᵖ (J.X i)) :
    (∀ i ≤ n,
      Module.Injective Rᵐᵒᵖ ↥(stabilizeAltObj I.X J.X i) ∧
        Module.Injective Rᵐᵒᵖ ↥(stabilizeAltObj J.X I.X i)) ∧
      ∃ e : HomotopyEquiv (stabilizeTopCochain I n (stabilizeAltObj J.X I.X n))
          (stabilizeTopCochain J n (stabilizeAltObj I.X J.X n)),
        ModuleCat.ofHom ((LinearMap.ker (I.d 0 1).hom).subtype ∘ₗ eI.toLinearMap) ≫
            (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv ≫
            e.hom.f 0 =
          ModuleCat.ofHom ((LinearMap.ker (J.d 0 1).hom).subtype ∘ₗ eJ.toLinearMap) ≫
            (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv ∧
        ModuleCat.ofHom ((LinearMap.ker (J.d 0 1).hom).subtype ∘ₗ eJ.toLinearMap) ≫
            (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv ≫
            e.inv.f 0 =
          ModuleCat.ofHom ((LinearMap.ker (I.d 0 1).hom).subtype ∘ₗ eI.toLinearMap) ≫
            (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv := by
  let η : M →ₗ[Rᵐᵒᵖ] I.X 0 := (LinearMap.ker (I.d 0 1).hom).subtype ∘ₗ eI.toLinearMap
  let η' : M →ₗ[Rᵐᵒᵖ] J.X 0 := (LinearMap.ker (J.d 0 1).hom).subtype ∘ₗ eJ.toLinearMap
  have hη : Function.Injective η := (Submodule.subtype_injective _).comp eI.injective
  have hη' : Function.Injective η' := (Submodule.subtype_injective _).comp eJ.injective
  have hI₀ : 0 < n → LinearMap.range η = LinearMap.ker (I.d 0 1).hom := fun _ ↦ by
    rw [LinearMap.range_comp, eI.range, Submodule.map_top, Submodule.range_subtype]
  have hJ₀ : 0 < n → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom := fun _ ↦ by
    rw [LinearMap.range_comp, eJ.range, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨hAlt, e, hPos, _⟩ :=
    mannanInjectiveStabilization I J n η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj
  exact ⟨hAlt, e, hPos hn⟩

end InjectiveMain

section InjectiveResolutionBridge

private lemma exact_of_kernelFork {C : Type*} [Category* C] [Preadditive C]
    [CategoryWithHomology C] {M X₀ X₁ : C}
    {η : M ⟶ X₀} {d : X₀ ⟶ X₁} {w : η ≫ d = 0}
    (hc : IsLimit (KernelFork.ofι η w)) :
    (ShortComplex.mk η d w).Exact :=
  ShortComplex.exact_of_f_is_kernel _ hc

/-- Categorical corollary for Mathlib's `CategoryTheory.InjectiveResolution`: stabilizing any two
`n`-step truncations of injective resolutions of the same object `M` yields cochain homotopy
equivalent complexes. -/
def mannanOfInjectiveResolution {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] [CategoryWithHomology C]
    {M : C} (I J : InjectiveResolution M) (n : ℕ) :
    HomotopyEquiv
      (stabilizeTopCochain I.cocomplex n (stabilizeAltObj J.cocomplex.X I.cocomplex.X n))
      (stabilizeTopCochain J.cocomplex n (stabilizeAltObj I.cocomplex.X J.cocomplex.X n)) :=
  stabilizeTopHomotopyEquivOfInjective I.cocomplex J.cocomplex n (I.ι.f 0) (J.ι.f 0)
    inferInstance inferInstance
    (fun _ ↦ I.ι_f_zero_comp_complex_d) (fun _ ↦ J.ι_f_zero_comp_complex_d)
    (fun _ ↦ exact_of_kernelFork I.isLimitKernelFork)
    (fun _ ↦ exact_of_kernelFork J.isLimitKernelFork)
    (fun k hk _ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact I.cocomplex_exactAt_succ m)
    (fun k hk _ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact J.cocomplex_exactAt_succ m)
    (fun i _ ↦ I.injective i) (fun i _ ↦ J.injective i)

end InjectiveResolutionBridge

end Papers.arxiv_2308_11871
