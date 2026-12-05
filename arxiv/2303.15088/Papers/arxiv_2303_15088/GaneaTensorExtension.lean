module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.FreePresentation
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import PaperLib.Algebra.LieSuperalgebra.SchurMultiplier
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ganea Map, Jacobi Relator Submodule, and Ganea Tensor Extension

Definitions of the Ganea homomorphism `ganeaMap` (`\label{eq1.3}`) and Jacobi relator submodule
`ganeaJacobiSubmodule` (`\label{theo28}`), together with the canonical class-two Ganea central
extension on `(L ⧸ [L, L]) × ([L, L] × ((L ⧸ [L, L]) ⊗ [L, L] ⧸ ganeaJacobiSubmodule ℒ))`
used to prove `ker β ≤ ganeaJacobiSubmodule ℒ` in `GaneaSequence.lean`.

## Main declarations

- `Papers.«arxiv-2303.15088».derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo`
- `Papers.«arxiv-2303.15088».ganeaMap`
- `Papers.«arxiv-2303.15088».ganeaMap_tmul`
- `Papers.«arxiv-2303.15088».ganeaJacobiSubmodule`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv
open scoped TensorProduct

universe u

private lemma zmod2_sum {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    (∑ i : ZMod 2, g i) = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_smul {M : Type*} [AddCommGroup M] (u v : ℤˣ) (x : M) :
    u • (v • x) = (u * v) • x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp

private lemma bracket_eq_zero_of_mem_center_left {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x : L} (hx : x ∈ centerSubmodule ℒ) (y : L) : bracket ℒ x y = 0 :=
  (mem_centerSubmodule_iff ℒ).mp hx y

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

/-- In a class-two nilpotent Lie superalgebra `(L, ℒ)`, `derivedSubmodule ℒ ≤ centerSubmodule ℒ`. -/
theorem derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo
    {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (hcl2 : IsNilpotentOfClassTwo ℒ) :
    derivedSubmodule ℒ ≤ centerSubmodule ℒ :=
  ((isNilpotentOfClassTwo_iff ℒ).mp hcl2).2

/-- The Ganea homomorphism `β : (L ⧸ [L, L]) ⊗[F] [L, L] →ₗ[F] M(L)` for a class-two nilpotent
Lie superalgebra `(L, ℒ)` (Equation `\label{eq1.3}`). -/
noncomputable def ganeaMap {F L F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    (L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ) →ₗ[F] schurMultiplier P :=
  centralExtensionMap P (isGradedIdeal_derivedSubmodule ℒ)
    (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2)

/-- Equality of `ganeaMap` with `centralExtensionMap` for `H = [L, L]`. -/
theorem ganeaMap_eq_centralExtensionMap {F L F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    ganeaMap P hcl2 = centralExtensionMap P (isGradedIdeal_derivedSubmodule ℒ)
      (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2) := by
  rfl

/-- Evaluation of `ganeaMap P hcl2` on a pure tensor `(π(x) + [L, L]) ⊗ π(s)`. -/
@[simp] theorem ganeaMap_tmul {F L F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ)
    (x : F') {s : F'} (hs : P.π s ∈ derivedSubmodule ℒ) :
    ganeaMap P hcl2
      ((Submodule.Quotient.mk (P.π x) : L ⧸ derivedSubmodule ℒ) ⊗ₜ[F] ⟨P.π s, hs⟩) =
      schurMultiplier.mk P ⟨bracket ℱ x s,
        Submodule.mem_inf.mpr ⟨bracket_mem_derivedSubmodule ℱ x s,
          P.π.mem_kerSubmodule_iff.mpr (by
            rw [P.π.map_bracket]
            exact bracket_eq_zero_of_mem_center_right ℒ (P.π x)
              (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2 hs))⟩⟩ :=
  centralExtensionMap_tmul P (isGradedIdeal_derivedSubmodule ℒ)
    (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2) x hs

/-- The graded Jacobi relator submodule inside `(L ⧸ [L, L]) ⊗[F] [L, L]` spanned by
`(-1)^{|z||y|}(z+L²)⊗[x,y] + (-1)^{|x||z|}(x+L²)⊗[y,z] + (-1)^{|y||x|}(y+L²)⊗[z,x]`
for homogeneous `x ∈ ℒ i`, `y ∈ ℒ j`, `z ∈ ℒ k` (Theorem `\label{theo28}`). -/
def ganeaJacobiSubmodule {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] :
    Submodule F ((L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)) :=
  Submodule.span F
    { g | ∃ (i j k : ZMod 2) (x y z : L), x ∈ ℒ i ∧ y ∈ ℒ j ∧ z ∈ ℒ k ∧
      g = Superalgebra.koszulSign k j •
          ((derivedSubmodule ℒ).mkQ z ⊗ₜ[F]
            ⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩) +
        Superalgebra.koszulSign i k •
          ((derivedSubmodule ℒ).mkQ x ⊗ₜ[F]
            ⟨bracket ℒ y z, bracket_mem_derivedSubmodule ℒ y z⟩) +
        Superalgebra.koszulSign j i •
          ((derivedSubmodule ℒ).mkQ y ⊗ₜ[F]
            ⟨bracket ℒ z x, bracket_mem_derivedSubmodule ℒ z x⟩) }

/-- Defining span formula for `ganeaJacobiSubmodule ℒ`. -/
theorem ganeaJacobiSubmodule_def {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] :
    ganeaJacobiSubmodule ℒ = Submodule.span F
      { g | ∃ (i j k : ZMod 2) (x y z : L), x ∈ ℒ i ∧ y ∈ ℒ j ∧ z ∈ ℒ k ∧
        g = Superalgebra.koszulSign k j •
            ((derivedSubmodule ℒ).mkQ z ⊗ₜ[F]
              ⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩) +
          Superalgebra.koszulSign i k •
            ((derivedSubmodule ℒ).mkQ x ⊗ₜ[F]
              ⟨bracket ℒ y z, bracket_mem_derivedSubmodule ℒ y z⟩) +
          Superalgebra.koszulSign j i •
            ((derivedSubmodule ℒ).mkQ y ⊗ₜ[F]
              ⟨bracket ℒ z x, bracket_mem_derivedSubmodule ℒ z x⟩) } := by
  rfl

/-- Quotient of `(L ⧸ [L, L]) ⊗ [L, L]` by `ganeaJacobiSubmodule ℒ` used in the Ganea
central extension. -/
abbrev GaneaQuot {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] :=
  ((L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)) ⧸ ganeaJacobiSubmodule ℒ

/-- Carrier space `(L ⧸ [L, L]) × ([L, L] × GaneaQuot ℒ)` of the canonical Ganea central
extension. -/
abbrev GaneaExtCarrier {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] :=
  (L ⧸ derivedSubmodule ℒ) × (↥(derivedSubmodule ℒ) × GaneaQuot ℒ)

/-! ### Canonical Ganea Central Extension `(L ⧸ [L, L]) × ([L, L] × Q)` -/

section GaneaExtension

variable {F : Type*} {L : Type u} [Field F] [AddCommGroup L] [Module F L]
  (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]

private noncomputable def ganeaTensorProj₀ :
    ((L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)) →ₗ[F]
      ((L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)) :=
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  TensorProduct.map (proj ℒ_Q 0) (proj 𝒟 0) + TensorProduct.map (proj ℒ_Q 1) (proj 𝒟 1)

private noncomputable def ganeaTensorProj₁ :
    ((L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)) →ₗ[F]
      ((L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)) :=
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  TensorProduct.map (proj ℒ_Q 0) (proj 𝒟 1) + TensorProduct.map (proj ℒ_Q 1) (proj 𝒟 0)

private lemma ganeaTensorProj₀_tmul (a : L ⧸ derivedSubmodule ℒ) (b : ↥(derivedSubmodule ℒ)) :
    let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
    let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
    let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    ganeaTensorProj₀ ℒ (a ⊗ₜ[F] b) =
      proj ℒ_Q 0 a ⊗ₜ[F] proj 𝒟 0 b + proj ℒ_Q 1 a ⊗ₜ[F] proj 𝒟 1 b := by
  dsimp only [ganeaTensorProj₀]
  rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]

private lemma ganeaTensorProj₁_tmul (a : L ⧸ derivedSubmodule ℒ) (b : ↥(derivedSubmodule ℒ)) :
    let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
    let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
    let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    ganeaTensorProj₁ ℒ (a ⊗ₜ[F] b) =
      proj ℒ_Q 0 a ⊗ₜ[F] proj 𝒟 1 b + proj ℒ_Q 1 a ⊗ₜ[F] proj 𝒟 0 b := by
  dsimp only [ganeaTensorProj₁]
  rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]

private lemma ganeaTensorProj_isCompl :
    IsCompl (LinearMap.range (ganeaTensorProj₀ ℒ)) (LinearMap.range (ganeaTensorProj₁ ℒ)) := by
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hT_sum : ganeaTensorProj₀ ℒ + ganeaTensorProj₁ ℒ = LinearMap.id :=
    TensorProduct.ext' fun q d ↦ by
      rw [LinearMap.add_apply, LinearMap.id_apply,
        ganeaTensorProj₀_tmul ℒ q d, ganeaTensorProj₁_tmul ℒ q d]
      calc (proj ℒ_Q 0 q ⊗ₜ[F] proj 𝒟 0 d + proj ℒ_Q 1 q ⊗ₜ[F] proj 𝒟 1 d) +
            (proj ℒ_Q 0 q ⊗ₜ[F] proj 𝒟 1 d + proj ℒ_Q 1 q ⊗ₜ[F] proj 𝒟 0 d)
          = (proj ℒ_Q 0 q ⊗ₜ[F] proj 𝒟 0 d + proj ℒ_Q 0 q ⊗ₜ[F] proj 𝒟 1 d) +
            (proj ℒ_Q 1 q ⊗ₜ[F] proj 𝒟 0 d + proj ℒ_Q 1 q ⊗ₜ[F] proj 𝒟 1 d) := by abel
        _ = (proj ℒ_Q 0 q + proj ℒ_Q 1 q) ⊗ₜ[F] (proj 𝒟 0 d + proj 𝒟 1 d) := by
            rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← TensorProduct.add_tmul]
        _ = q ⊗ₜ[F] d := by rw [proj_zero_add_proj_one, proj_zero_add_proj_one]
  have hT_00 : (ganeaTensorProj₀ ℒ).comp (ganeaTensorProj₀ ℒ) = ganeaTensorProj₀ ℒ :=
    TensorProduct.ext' fun q d ↦ by
      rw [LinearMap.comp_apply, ganeaTensorProj₀_tmul ℒ, map_add,
        ganeaTensorProj₀_tmul ℒ, ganeaTensorProj₀_tmul ℒ,
        proj_proj_self, proj_proj_self, proj_proj_self, proj_proj_self,
        proj_proj_of_ne ℒ_Q h01, proj_proj_of_ne 𝒟 h01,
        proj_proj_of_ne ℒ_Q h10, proj_proj_of_ne 𝒟 h10]
      simp only [TensorProduct.tmul_zero, add_zero, zero_add]
  have hT_01 : (ganeaTensorProj₀ ℒ).comp (ganeaTensorProj₁ ℒ) = 0 :=
    TensorProduct.ext' fun q d ↦ by
      rw [LinearMap.comp_apply, ganeaTensorProj₁_tmul ℒ, map_add,
        ganeaTensorProj₀_tmul ℒ, ganeaTensorProj₀_tmul ℒ, LinearMap.zero_apply,
        proj_proj_self, proj_proj_self, proj_proj_self, proj_proj_self,
        proj_proj_of_ne ℒ_Q h01, proj_proj_of_ne 𝒟 h01,
        proj_proj_of_ne ℒ_Q h10, proj_proj_of_ne 𝒟 h10]
      simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun t ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun t _ ↦ ?_)⟩
  · rw [Submodule.mem_bot, ← ha]
    have h0 := congrArg (ganeaTensorProj₀ ℒ) (ha.trans hb.symm)
    change ((ganeaTensorProj₀ ℒ).comp (ganeaTensorProj₀ ℒ)) a =
      ((ganeaTensorProj₀ ℒ).comp (ganeaTensorProj₁ ℒ)) b at h0
    rw [hT_00, hT_01, LinearMap.zero_apply] at h0
    exact h0
  · rw [← LinearMap.id_apply (R := F) t, ← hT_sum, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨t, rfl⟩ ⟨t, rfl⟩

private noncomputable def ganeaTensorGrading :
    ZMod 2 → Submodule F ((L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)) :=
  complGrading (LinearMap.range (ganeaTensorProj₀ ℒ)) (LinearMap.range (ganeaTensorProj₁ ℒ))

@[instance_reducible] private noncomputable def decompGaneaTensorGrading :
    DirectSum.Decomposition (ganeaTensorGrading ℒ) :=
  decompositionComplGrading (ganeaTensorProj_isCompl ℒ)

private lemma tmul_mem_ganeaTensorGrading {i j : ZMod 2}
    {q : L ⧸ derivedSubmodule ℒ} {d : ↥(derivedSubmodule ℒ)}
    (hq : q ∈ quotientGrading ℒ (derivedSubmodule ℒ) i)
    (hd : d ∈ subGrading ℒ (derivedSubmodule ℒ) j) :
    q ⊗ₜ[F] d ∈ ganeaTensorGrading ℒ (i + j) := by
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [zero_add, ganeaTensorGrading, complGrading_zero]
    refine ⟨q ⊗ₜ[F] d, ?_⟩
    rw [ganeaTensorProj₀_tmul ℒ, proj_of_mem_same ℒ_Q hq, proj_of_mem_same 𝒟 hd,
      proj_of_mem_ne ℒ_Q hq h01, proj_of_mem_ne 𝒟 hd h01, TensorProduct.zero_tmul, add_zero]
  · rw [zero_add, ganeaTensorGrading, complGrading_one]
    refine ⟨q ⊗ₜ[F] d, ?_⟩
    rw [ganeaTensorProj₁_tmul ℒ, proj_of_mem_same ℒ_Q hq, proj_of_mem_same 𝒟 hd,
      proj_of_mem_ne ℒ_Q hq h01, proj_of_mem_ne 𝒟 hd h10, TensorProduct.zero_tmul, add_zero]
  · rw [add_zero, ganeaTensorGrading, complGrading_one]
    refine ⟨q ⊗ₜ[F] d, ?_⟩
    rw [ganeaTensorProj₁_tmul ℒ, proj_of_mem_same ℒ_Q hq, proj_of_mem_same 𝒟 hd,
      proj_of_mem_ne ℒ_Q hq h10, proj_of_mem_ne 𝒟 hd h01, TensorProduct.zero_tmul, zero_add]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, ganeaTensorGrading, complGrading_zero]
    refine ⟨q ⊗ₜ[F] d, ?_⟩
    rw [ganeaTensorProj₀_tmul ℒ, proj_of_mem_same ℒ_Q hq, proj_of_mem_same 𝒟 hd,
      proj_of_mem_ne ℒ_Q hq h10, proj_of_mem_ne 𝒟 hd h10, TensorProduct.zero_tmul, zero_add]

private lemma isGradedSubmodule_ganeaJacobiSubmodule :
    let _ := decompGaneaTensorGrading ℒ
    IsGradedSubmodule (ganeaTensorGrading ℒ) (ganeaJacobiSubmodule ℒ) := by
  intro _
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  have hT_units : ∀ (m : ZMod 2) (u : ℤˣ)
      {t : (L ⧸ derivedSubmodule ℒ) ⊗[F] ↥(derivedSubmodule ℒ)},
      t ∈ ganeaTensorGrading ℒ m → u • t ∈ ganeaTensorGrading ℒ m := fun m u t ht ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using ht
    · simpa using (ganeaTensorGrading ℒ m).neg_mem ht
  intro m t ht
  rw [ganeaJacobiSubmodule_def] at ht ⊢
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) ht
  rintro g ⟨i, j, k, x, y, z, hx, hy, hz, rfl⟩
  have hqx : (derivedSubmodule ℒ).mkQ x ∈ ℒ_Q i := mem_quotientGrading_iff.mpr ⟨x, hx, rfl⟩
  have hqy : (derivedSubmodule ℒ).mkQ y ∈ ℒ_Q j := mem_quotientGrading_iff.mpr ⟨y, hy, rfl⟩
  have hqz : (derivedSubmodule ℒ).mkQ z ∈ ℒ_Q k := mem_quotientGrading_iff.mpr ⟨z, hz, rfl⟩
  have hxy : (⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩ :
      ↥(derivedSubmodule ℒ)) ∈ 𝒟 (i + j) := bracket_mem_grading hx hy
  have hyz : (⟨bracket ℒ y z, bracket_mem_derivedSubmodule ℒ y z⟩ :
      ↥(derivedSubmodule ℒ)) ∈ 𝒟 (j + k) := bracket_mem_grading hy hz
  have hzx : (⟨bracket ℒ z x, bracket_mem_derivedSubmodule ℒ z x⟩ :
      ↥(derivedSubmodule ℒ)) ∈ 𝒟 (k + i) := bracket_mem_grading hz hx
  have hg_mem :
      (koszulSign k j • ((derivedSubmodule ℒ).mkQ z ⊗ₜ[F]
          ⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩) +
       koszulSign i k • ((derivedSubmodule ℒ).mkQ x ⊗ₜ[F]
          ⟨bracket ℒ y z, bracket_mem_derivedSubmodule ℒ y z⟩) +
       koszulSign j i • ((derivedSubmodule ℒ).mkQ y ⊗ₜ[F]
          ⟨bracket ℒ z x, bracket_mem_derivedSubmodule ℒ z x⟩)) ∈
        ganeaTensorGrading ℒ (i + j + k) := by
    refine add_mem (add_mem ?_ ?_) ?_
    · exact hT_units _ _ (by
        rw [show i + j + k = k + (i + j) by ring]
        exact tmul_mem_ganeaTensorGrading ℒ hqz hxy)
    · exact hT_units _ _ (by
        rw [show i + j + k = i + (j + k) by ring]
        exact tmul_mem_ganeaTensorGrading ℒ hqx hyz)
    · exact hT_units _ _ (by
        rw [show i + j + k = j + (k + i) by ring]
        exact tmul_mem_ganeaTensorGrading ℒ hqy hzx)
  by_cases hm : m = i + j + k
  · subst hm; rw [proj_of_mem_same (ganeaTensorGrading ℒ) hg_mem]
    exact Submodule.subset_span ⟨i, j, k, x, y, z, hx, hy, hz, rfl⟩
  · rw [proj_of_mem_ne (ganeaTensorGrading ℒ) hg_mem (Ne.symm hm)]; exact zero_mem _


/-- `ZMod 2`-grading on `GaneaExtCarrier ℒ`. -/
noncomputable def ganeaExtGrading : ZMod 2 → Submodule F (GaneaExtCarrier ℒ) :=
  directProdGrading (quotientGrading ℒ (derivedSubmodule ℒ))
    (directProdGrading (subGrading ℒ (derivedSubmodule ℒ))
      (quotientGrading (ganeaTensorGrading ℒ) (ganeaJacobiSubmodule ℒ)))

/-- Internal direct-sum decomposition for `ganeaExtGrading ℒ`. -/
@[instance_reducible] noncomputable def ganeaExtDecomp :
    DirectSum.Decomposition (ganeaExtGrading ℒ) :=
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompGaneaTensorGrading ℒ
  let _ := decompositionQuotientGrading (ganeaTensorGrading ℒ)
    (isGradedSubmodule_ganeaJacobiSubmodule ℒ)
  let _ := decompositionDirectProdGrading (subGrading ℒ (derivedSubmodule ℒ))
    (quotientGrading (ganeaTensorGrading ℒ) (ganeaJacobiSubmodule ℒ))
  decompositionDirectProdGrading (quotientGrading ℒ (derivedSubmodule ℒ))
    (directProdGrading (subGrading ℒ (derivedSubmodule ℒ))
      (quotientGrading (ganeaTensorGrading ℒ) (ganeaJacobiSubmodule ℒ)))

private lemma mem_ganeaExtGrading_iff {i : ZMod 2} {u : GaneaExtCarrier ℒ} :
    u ∈ ganeaExtGrading ℒ i ↔
      u.1 ∈ quotientGrading ℒ (derivedSubmodule ℒ) i ∧
      u.2.1 ∈ subGrading ℒ (derivedSubmodule ℒ) i ∧
      u.2.2 ∈ quotientGrading (ganeaTensorGrading ℒ) (ganeaJacobiSubmodule ℒ) i := by
  simp only [ganeaExtGrading, mem_directProdGrading_iff]

/-- Elements of the form `(D.mkQ x, 0, 0)` with `x ∈ ℒ i` are homogeneous of degree `i` in
`ganeaExtGrading ℒ`. -/
theorem mkQ_fst_mem_ganeaExtGrading {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    ((derivedSubmodule ℒ).mkQ x, (0 : ↥(derivedSubmodule ℒ)), (0 : GaneaQuot ℒ)) ∈
      ganeaExtGrading ℒ i :=
  (mem_ganeaExtGrading_iff ℒ).mpr
    ⟨mem_quotientGrading_iff.mpr ⟨x, hx, rfl⟩, zero_mem _, zero_mem _⟩

private noncomputable def ganeaBracketD (hcl2 : IsNilpotentOfClassTwo ℒ) :
    (L ⧸ derivedSubmodule ℒ) →ₗ[F] (L ⧸ derivedSubmodule ℒ) →ₗ[F] ↥(derivedSubmodule ℒ) :=
  let D := derivedSubmodule ℒ
  let hDZ := derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2
  let brD_raw (x : L) : L →ₗ[F] ↥D :=
    { toFun := fun y ↦ ⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let br1_fun (x : L) : (L ⧸ D) →ₗ[F] ↥D :=
    D.liftQ (brD_raw x) fun _ hy ↦ LinearMap.mem_ker.mpr (Subtype.ext
      (bracket_eq_zero_of_mem_center_right ℒ x (hDZ hy)))
  let br1 : L →ₗ[F] (L ⧸ D) →ₗ[F] ↥D :=
    { toFun := br1_fun
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on D q fun y ↦ Subtype.ext (by
          change bracket ℒ (x₁ + x₂) y = bracket ℒ x₁ y + bracket ℒ x₂ y
          rw [map_add, LinearMap.add_apply])
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on D q fun y ↦ Subtype.ext (by
          change bracket ℒ (r • x) y = r • bracket ℒ x y
          rw [map_smul, LinearMap.smul_apply]) }
  D.liftQ br1 fun x hx ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on D q fun y ↦ Subtype.ext (by
      change bracket ℒ x y = 0
      exact bracket_eq_zero_of_mem_center_left ℒ (hDZ hx) y))

private lemma ganeaBracketD_mkQ (hcl2 : IsNilpotentOfClassTwo ℒ) (x y : L) :
    ganeaBracketD ℒ hcl2 ((derivedSubmodule ℒ).mkQ x) ((derivedSubmodule ℒ).mkQ y) =
      ⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩ :=
  rfl

private noncomputable def ganeaBracketQ :
    ((L ⧸ derivedSubmodule ℒ) × ↥(derivedSubmodule ℒ)) →ₗ[F]
      ((L ⧸ derivedSubmodule ℒ) × ↥(derivedSubmodule ℒ)) →ₗ[F] GaneaQuot ℒ :=
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let qmk := (ganeaJacobiSubmodule ℒ).mkQ
  LinearMap.mk₂ F
    (fun a b ↦ ∑ i : ZMod 2, ∑ j : ZMod 2,
      (qmk ((proj ℒ_Q i a.1) ⊗ₜ[F] (proj 𝒟 j b.2)) -
        koszulSign i j • qmk ((proj ℒ_Q j b.1) ⊗ₜ[F] (proj 𝒟 i a.2))))
    (fun a₁ a₂ b ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, TensorProduct.add_tmul,
        TensorProduct.tmul_add, smul_add, add_sub_add_comm, Finset.sum_add_distrib])
    (fun r a b ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, smul_sub, smul_comm r, Finset.smul_sum])
    (fun a b₁ b₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, TensorProduct.add_tmul,
        TensorProduct.tmul_add, smul_add, add_sub_add_comm, Finset.sum_add_distrib])
    (fun r a b ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, smul_sub, smul_comm r, Finset.smul_sum])

private lemma ganeaBracketQ_mem {i j : ZMod 2}
    {q₁ q₂ : L ⧸ derivedSubmodule ℒ} {d₁ d₂ : ↥(derivedSubmodule ℒ)}
    (hq₁ : q₁ ∈ quotientGrading ℒ (derivedSubmodule ℒ) i)
    (hq₂ : q₂ ∈ quotientGrading ℒ (derivedSubmodule ℒ) j)
    (hd₁ : d₁ ∈ subGrading ℒ (derivedSubmodule ℒ) i)
    (hd₂ : d₂ ∈ subGrading ℒ (derivedSubmodule ℒ) j) :
    ganeaBracketQ ℒ (q₁, d₁) (q₂, d₂) =
      (ganeaJacobiSubmodule ℒ).mkQ (q₁ ⊗ₜ[F] d₂) -
        koszulSign i j • (ganeaJacobiSubmodule ℒ).mkQ (q₂ ⊗ₜ[F] d₁) := by
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let qmk := (ganeaJacobiSubmodule ℒ).mkQ
  have hterm : ∀ i' j' : ZMod 2,
      qmk ((proj ℒ_Q i' q₁) ⊗ₜ[F] (proj 𝒟 j' d₂)) -
        koszulSign i' j' • qmk ((proj ℒ_Q j' q₂) ⊗ₜ[F] (proj 𝒟 i' d₁)) =
      if i' = i ∧ j' = j then
        qmk (q₁ ⊗ₜ[F] d₂) - koszulSign i j • qmk (q₂ ⊗ₜ[F] d₁)
      else 0 := fun i' j' ↦ by
    by_cases hi : i' = i <;> by_cases hj : j' = j
    · subst hi; subst hj
      simp [proj_of_mem_same ℒ_Q hq₁, proj_of_mem_same 𝒟 hd₂,
        proj_of_mem_same ℒ_Q hq₂, proj_of_mem_same 𝒟 hd₁]
    · simp [hj, proj_of_mem_ne 𝒟 hd₂ (Ne.symm hj), proj_of_mem_ne ℒ_Q hq₂ (Ne.symm hj)]
    · simp [hi, proj_of_mem_ne ℒ_Q hq₁ (Ne.symm hi), proj_of_mem_ne 𝒟 hd₁ (Ne.symm hi)]
    · simp [hi, proj_of_mem_ne ℒ_Q hq₁ (Ne.symm hi), proj_of_mem_ne 𝒟 hd₁ (Ne.symm hi)]
  change ∑ i' : ZMod 2, ∑ j' : ZMod 2,
      (qmk ((proj ℒ_Q i' q₁) ⊗ₜ[F] (proj 𝒟 j' d₂)) -
        koszulSign i' j' • qmk ((proj ℒ_Q j' q₂) ⊗ₜ[F] (proj 𝒟 i' d₁))) = _
  simp_rw [hterm, zmod2_sum]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp [qmk]

private lemma ganeaBracketQ_right_fst_zero (a : L ⧸ derivedSubmodule ℒ)
    (d₁ d₂ : ↥(derivedSubmodule ℒ)) :
    ganeaBracketQ ℒ (a, d₁) (0, d₂) = (ganeaJacobiSubmodule ℒ).mkQ (a ⊗ₜ[F] d₂) := by
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  let qmk := (ganeaJacobiSubmodule ℒ).mkQ
  change ∑ i' : ZMod 2, ∑ j' : ZMod 2,
      (qmk ((proj ℒ_Q i' a) ⊗ₜ[F] (proj 𝒟 j' d₂)) -
        koszulSign i' j' • qmk ((proj ℒ_Q j' (0 : L ⧸ derivedSubmodule ℒ)) ⊗ₜ[F]
          (proj 𝒟 i' d₁))) = qmk (a ⊗ₜ[F] d₂)
  simp only [map_zero, TensorProduct.zero_tmul, smul_zero, sub_zero]
  rw [zmod2_sum, zmod2_sum, zmod2_sum]
  calc qmk (proj ℒ_Q 0 a ⊗ₜ[F] proj 𝒟 0 d₂) + qmk (proj ℒ_Q 0 a ⊗ₜ[F] proj 𝒟 1 d₂) +
        (qmk (proj ℒ_Q 1 a ⊗ₜ[F] proj 𝒟 0 d₂) + qmk (proj ℒ_Q 1 a ⊗ₜ[F] proj 𝒟 1 d₂))
      = qmk ((proj ℒ_Q 0 a + proj ℒ_Q 1 a) ⊗ₜ[F] (proj 𝒟 0 d₂ + proj 𝒟 1 d₂)) := by
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]; abel
    _ = qmk (a ⊗ₜ[F] d₂) := by rw [proj_zero_add_proj_one, proj_zero_add_proj_one]

private noncomputable def ganeaExtBracket (hcl2 : IsNilpotentOfClassTwo ℒ) :
    GaneaExtCarrier ℒ →ₗ[F] GaneaExtCarrier ℒ →ₗ[F] GaneaExtCarrier ℒ :=
  LinearMap.mk₂ F
    (fun u v ↦ (0, ganeaBracketD ℒ hcl2 u.1 v.1, ganeaBracketQ ℒ (u.1, u.2.1) (v.1, v.2.1)))
    (fun u₁ u₂ v ↦ Prod.ext (add_zero 0).symm (Prod.ext
      (by change ganeaBracketD ℒ hcl2 (u₁.1 + u₂.1) v.1 =
            ganeaBracketD ℒ hcl2 u₁.1 v.1 + ganeaBracketD ℒ hcl2 u₂.1 v.1
          rw [map_add, LinearMap.add_apply])
      (by change ganeaBracketQ ℒ (u₁.1 + u₂.1, u₁.2.1 + u₂.2.1) (v.1, v.2.1) =
            ganeaBracketQ ℒ (u₁.1, u₁.2.1) (v.1, v.2.1) +
            ganeaBracketQ ℒ (u₂.1, u₂.2.1) (v.1, v.2.1)
          rw [← Prod.mk_add_mk, map_add, LinearMap.add_apply])))
    (fun r u v ↦ Prod.ext (smul_zero r).symm (Prod.ext
      (by change ganeaBracketD ℒ hcl2 (r • u.1) v.1 = r • ganeaBracketD ℒ hcl2 u.1 v.1
          rw [map_smul, LinearMap.smul_apply])
      (by change ganeaBracketQ ℒ (r • u.1, r • u.2.1) (v.1, v.2.1) =
            r • ganeaBracketQ ℒ (u.1, u.2.1) (v.1, v.2.1)
          rw [← Prod.smul_mk, map_smul, LinearMap.smul_apply])))
    (fun u v₁ v₂ ↦ Prod.ext (add_zero 0).symm (Prod.ext
      (by change ganeaBracketD ℒ hcl2 u.1 (v₁.1 + v₂.1) =
            ganeaBracketD ℒ hcl2 u.1 v₁.1 + ganeaBracketD ℒ hcl2 u.1 v₂.1
          rw [map_add])
      (by change ganeaBracketQ ℒ (u.1, u.2.1) (v₁.1 + v₂.1, v₁.2.1 + v₂.2.1) =
            ganeaBracketQ ℒ (u.1, u.2.1) (v₁.1, v₁.2.1) +
            ganeaBracketQ ℒ (u.1, u.2.1) (v₂.1, v₂.2.1)
          rw [← Prod.mk_add_mk, map_add])))
    (fun r u v ↦ Prod.ext (smul_zero r).symm (Prod.ext
      (by change ganeaBracketD ℒ hcl2 u.1 (r • v.1) = r • ganeaBracketD ℒ hcl2 u.1 v.1
          rw [map_smul])
      (by change ganeaBracketQ ℒ (u.1, u.2.1) (r • v.1, r • v.2.1) =
            r • ganeaBracketQ ℒ (u.1, u.2.1) (v.1, v.2.1)
          rw [← Prod.smul_mk, map_smul])))

/-- Lie superalgebra structure on `GaneaExtCarrier ℒ` along `ganeaExtGrading ℒ`. -/
@[instance_reducible] noncomputable def ganeaExtLieSuper (hcl2 : IsNilpotentOfClassTwo ℒ) :
    let _ := ganeaExtDecomp ℒ
    LieSuperalgebra F (ganeaExtGrading ℒ) :=
  let _ := ganeaExtDecomp ℒ
  let ℒ_Q := quotientGrading ℒ (derivedSubmodule ℒ)
  let 𝒟 := subGrading ℒ (derivedSubmodule ℒ)
  let 𝒬 := quotientGrading (ganeaTensorGrading ℒ) (ganeaJacobiSubmodule ℒ)
  let brE := ganeaExtBracket ℒ hcl2
  let brD := ganeaBracketD ℒ hcl2
  let brQ := ganeaBracketQ ℒ
  { bracket := brE
    bracket_mem_grading := fun {i j u v} hu hv ↦ by
      rcases (mem_ganeaExtGrading_iff ℒ).mp hu with ⟨hu1, hu21, _⟩
      rcases (mem_ganeaExtGrading_iff ℒ).mp hv with ⟨hv1, hv21, _⟩
      rcases mem_quotientGrading_iff.mp hu1 with ⟨x, hx, hxq⟩
      rcases mem_quotientGrading_iff.mp hv1 with ⟨y, hy, hyq⟩
      simp only [← Submodule.mkQ_apply] at hxq hyq
      refine (mem_ganeaExtGrading_iff ℒ).mpr ⟨zero_mem _, ?_, ?_⟩
      · change brD u.1 v.1 ∈ 𝒟 (i + j)
        rw [← hxq, ← hyq, ganeaBracketD_mkQ ℒ hcl2]
        exact bracket_mem_grading hx hy
      · change brQ (u.1, u.2.1) (v.1, v.2.1) ∈ 𝒬 (i + j)
        rw [ganeaBracketQ_mem ℒ hu1 hv1 hu21 hv21]
        refine sub_mem (mem_quotientGrading_iff.mpr
          ⟨_, tmul_mem_ganeaTensorGrading ℒ hu1 hv21, rfl⟩) ?_
        rcases Int.units_eq_one_or (koszulSign i j) with hks | hks
        · rw [hks, one_smul]
          exact mem_quotientGrading_iff.mpr
            ⟨_, by rw [add_comm i j]; exact tmul_mem_ganeaTensorGrading ℒ hv1 hu21, rfl⟩
        · rw [hks, Units.neg_smul, one_smul]
          exact neg_mem (mem_quotientGrading_iff.mpr
            ⟨_, by rw [add_comm i j]; exact tmul_mem_ganeaTensorGrading ℒ hv1 hu21, rfl⟩)
    bracket_skew := fun {i j u v} hu hv ↦ by
      rcases (mem_ganeaExtGrading_iff ℒ).mp hu with ⟨hu1, hu21, _⟩
      rcases (mem_ganeaExtGrading_iff ℒ).mp hv with ⟨hv1, hv21, _⟩
      rcases mem_quotientGrading_iff.mp hu1 with ⟨x, hx, hxq⟩
      rcases mem_quotientGrading_iff.mp hv1 with ⟨y, hy, hyq⟩
      simp only [← Submodule.mkQ_apply] at hxq hyq
      refine Prod.ext (by
        change (0 : L ⧸ derivedSubmodule ℒ) = -(koszulSign i j • (0 : L ⧸ derivedSubmodule ℒ))
        rw [smul_zero, neg_zero]) (Prod.ext ?_ ?_)
      · change brD u.1 v.1 = -(koszulSign i j • brD v.1 u.1)
        rw [← hxq, ← hyq, ganeaBracketD_mkQ ℒ hcl2, ganeaBracketD_mkQ ℒ hcl2]
        exact Subtype.ext (bracket_skew hx hy)
      · change brQ (u.1, u.2.1) (v.1, v.2.1) =
          -(koszulSign i j • brQ (v.1, v.2.1) (u.1, u.2.1))
        rw [ganeaBracketQ_mem ℒ hu1 hv1 hu21 hv21, ganeaBracketQ_mem ℒ hv1 hu1 hv21 hu21,
          smul_sub, units_smul_smul, koszulSign_comm j i, koszulSign_mul_self, one_smul,
          neg_sub]
    bracket_jacobi := fun {i j u v} w hu hv ↦ by
      conv_lhs => rw [← proj_zero_add_proj_one (ganeaExtGrading ℒ) w]
      conv_rhs => rw [← proj_zero_add_proj_one (ganeaExtGrading ℒ) w]
      simp_rw [map_add]
      rw [smul_add, add_add_add_comm]
      have hhom : ∀ {k : ZMod 2} {w₀ : GaneaExtCarrier ℒ}, w₀ ∈ ganeaExtGrading ℒ k →
          brE u (brE v w₀) = brE (brE u v) w₀ + koszulSign i j • brE v (brE u w₀) := by
        intro k w₀ hw₀
        rcases (mem_ganeaExtGrading_iff ℒ).mp hu with ⟨hu1, hu21, _⟩
        rcases (mem_ganeaExtGrading_iff ℒ).mp hv with ⟨hv1, hv21, _⟩
        rcases (mem_ganeaExtGrading_iff ℒ).mp hw₀ with ⟨hw1, hw21, _⟩
        rcases mem_quotientGrading_iff.mp hu1 with ⟨x, hx, hxq⟩
        rcases mem_quotientGrading_iff.mp hv1 with ⟨y, hy, hyq⟩
        rcases mem_quotientGrading_iff.mp hw1 with ⟨z, hz, hzq⟩
        simp only [← Submodule.mkQ_apply] at hxq hyq hzq
        have hbr_uv_mem : brD u.1 v.1 ∈ 𝒟 (i + j) := by
          rw [← hxq, ← hyq, ganeaBracketD_mkQ ℒ hcl2]; exact bracket_mem_grading hx hy
        have hbr_vw_mem : brD v.1 w₀.1 ∈ 𝒟 (j + k) := by
          rw [← hyq, ← hzq, ganeaBracketD_mkQ ℒ hcl2]; exact bracket_mem_grading hy hz
        have hbr_uw_mem : brD u.1 w₀.1 ∈ 𝒟 (i + k) := by
          rw [← hxq, ← hzq, ganeaBracketD_mkQ ℒ hcl2]; exact bracket_mem_grading hx hz
        let qmk := (ganeaJacobiSubmodule ℒ).mkQ
        have h1 : brE u (brE v w₀) = (0, 0, qmk (u.1 ⊗ₜ[F] brD v.1 w₀.1)) := by
          refine Prod.ext rfl (Prod.ext (by simp [brE, ganeaExtBracket]) ?_)
          change brQ (u.1, u.2.1) (0, brD v.1 w₀.1) = _
          rw [ganeaBracketQ_mem ℒ hu1 (zero_mem _) hu21 hbr_vw_mem,
            TensorProduct.zero_tmul, map_zero, smul_zero, sub_zero]
        have h2 : brE (brE u v) w₀ =
            (0, 0, -(koszulSign (i + j) k • qmk (w₀.1 ⊗ₜ[F] brD u.1 v.1))) := by
          refine Prod.ext rfl (Prod.ext (by simp [brE, ganeaExtBracket]) ?_)
          change brQ (0, brD u.1 v.1) (w₀.1, w₀.2.1) = _
          rw [ganeaBracketQ_mem ℒ (zero_mem _) hw1 hbr_uv_mem hw21,
            TensorProduct.zero_tmul, map_zero, zero_sub]
        have h3 : brE v (brE u w₀) = (0, 0, qmk (v.1 ⊗ₜ[F] brD u.1 w₀.1)) := by
          refine Prod.ext rfl (Prod.ext (by simp [brE, ganeaExtBracket]) ?_)
          change brQ (v.1, v.2.1) (0, brD u.1 w₀.1) = _
          rw [ganeaBracketQ_mem ℒ hv1 (zero_mem _) hv21 hbr_uw_mem,
            TensorProduct.zero_tmul, map_zero, smul_zero, sub_zero]
        rw [h1, h2, h3]
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        change qmk (u.1 ⊗ₜ[F] brD v.1 w₀.1) =
          -(koszulSign (i + j) k • qmk (w₀.1 ⊗ₜ[F] brD u.1 v.1)) +
          koszulSign i j • qmk (v.1 ⊗ₜ[F] brD u.1 w₀.1)
        have huw_wu : brD u.1 w₀.1 = -(koszulSign i k • brD w₀.1 u.1) := by
          rw [← hxq, ← hzq, ganeaBracketD_mkQ ℒ hcl2, ganeaBracketD_mkQ ℒ hcl2]
          exact Subtype.ext (bracket_skew hx hz)
        have hcyc : koszulSign k j • qmk (w₀.1 ⊗ₜ[F] brD u.1 v.1) +
            koszulSign i k • qmk (u.1 ⊗ₜ[F] brD v.1 w₀.1) +
            koszulSign j i • qmk (v.1 ⊗ₜ[F] brD w₀.1 u.1) = 0 := by
          rw [← hxq, ← hyq, ← hzq, ganeaBracketD_mkQ ℒ hcl2, ganeaBracketD_mkQ ℒ hcl2,
            ganeaBracketD_mkQ ℒ hcl2]
          have hcyc0 :
              qmk (koszulSign k j • ((derivedSubmodule ℒ).mkQ z ⊗ₜ[F]
                  ⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩) +
                koszulSign i k • ((derivedSubmodule ℒ).mkQ x ⊗ₜ[F]
                  ⟨bracket ℒ y z, bracket_mem_derivedSubmodule ℒ y z⟩) +
                koszulSign j i • ((derivedSubmodule ℒ).mkQ y ⊗ₜ[F]
                  ⟨bracket ℒ z x, bracket_mem_derivedSubmodule ℒ z x⟩)) = 0 :=
            (Submodule.mkQ_apply (ganeaJacobiSubmodule ℒ) _).trans
              ((Submodule.Quotient.mk_eq_zero (ganeaJacobiSubmodule ℒ)).mpr
                (by rw [ganeaJacobiSubmodule_def]
                    exact Submodule.subset_span ⟨i, j, k, x, y, z, hx, hy, hz, rfl⟩))
          simpa only [map_add, map_units_smul] using hcyc0
        have hcyc' := congrArg (fun q : GaneaQuot ℒ ↦ koszulSign i k • q) hcyc
        simp only [smul_add, smul_zero, units_smul_smul, koszulSign_mul_self, one_smul] at hcyc'
        rw [show koszulSign i k * koszulSign k j = koszulSign (i + j) k by
            rw [koszulSign_add_left, koszulSign_comm k j],
          show koszulSign i k * koszulSign j i = koszulSign i j * koszulSign i k by
            rw [koszulSign_comm j i, mul_comm]] at hcyc'
        have htmul_units : ∀ (u : ℤˣ) (a : L ⧸ derivedSubmodule ℒ) (b : ↥(derivedSubmodule ℒ)),
            a ⊗ₜ[F] (u • b) = u • (a ⊗ₜ[F] b) := fun u a b ↦ by
          rcases Int.units_eq_one_or u with rfl | rfl
          · simp
          · simp [TensorProduct.tmul_neg]
        rw [huw_wu, TensorProduct.tmul_neg, htmul_units, map_neg, map_units_smul, smul_neg,
          units_smul_smul, ← neg_add]
        exact eq_neg_of_add_eq_zero_left (by rw [← hcyc']; abel)
      rw [hhom (proj_mem (ganeaExtGrading ℒ) 0 w),
        hhom (proj_mem (ganeaExtGrading ℒ) 1 w)] }

/-- Canonical Lie superalgebra projection `GaneaExtCarrier ℒ →ₗ[F] L` induced by a graded
linear splitting `liftV : (L ⧸ [L, L]) →ₗ[F] L` of `(derivedSubmodule ℒ).mkQ`. -/
noncomputable def ganeaProjHom (hcl2 : IsNilpotentOfClassTwo ℒ)
    (liftV : (L ⧸ derivedSubmodule ℒ) →ₗ[F] L)
    (hliftV_mem : ∀ {i : ZMod 2} {q : L ⧸ derivedSubmodule ℒ},
      q ∈ quotientGrading ℒ (derivedSubmodule ℒ) i → liftV q ∈ ℒ i)
    (hmkQ_liftV : ∀ q : L ⧸ derivedSubmodule ℒ, (derivedSubmodule ℒ).mkQ (liftV q) = q) :
    let _ := ganeaExtDecomp ℒ
    let _ := ganeaExtLieSuper ℒ hcl2
    Hom _ (ganeaExtGrading ℒ) ℒ :=
  let _ := ganeaExtDecomp ℒ
  let _ := ganeaExtLieSuper ℒ hcl2
  let hDZ := derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2
  { toLinearMap :=
      { toFun := fun u ↦ liftV u.1 + (u.2.1 : L)
        map_add' := fun x y ↦ by
          change liftV (x.1 + y.1) + ((x.2.1 + y.2.1 : ↥(derivedSubmodule ℒ)) : L) =
            (liftV x.1 + (x.2.1 : L)) + (liftV y.1 + (y.2.1 : L))
          rw [map_add, Submodule.coe_add]; abel
        map_smul' := fun r x ↦ by
          change liftV (r • x.1) + ((r • x.2.1 : ↥(derivedSubmodule ℒ)) : L) =
            r • (liftV x.1 + (x.2.1 : L))
          rw [map_smul, Submodule.coe_smul_of_tower, smul_add] }
    map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ u hu ↦ by
      rw [add_zero]
      rcases (mem_ganeaExtGrading_iff ℒ).mp hu with ⟨hu1, hu21, _⟩
      exact add_mem (hliftV_mem hu1) hu21
    map_bracket' := fun u v ↦ by
      change liftV 0 + ((ganeaBracketD ℒ hcl2 u.1 v.1 : ↥(derivedSubmodule ℒ)) : L) =
        bracket ℒ (liftV u.1 + (u.2.1 : L)) (liftV v.1 + (v.2.1 : L))
      rw [map_zero, zero_add]
      have heq : ganeaBracketD ℒ hcl2 u.1 v.1 =
          ⟨bracket ℒ (liftV u.1) (liftV v.1), bracket_mem_derivedSubmodule ℒ _ _⟩ := by
        conv_lhs => rw [← hmkQ_liftV u.1, ← hmkQ_liftV v.1, ganeaBracketD_mkQ ℒ hcl2]
      have huZ : (u.2.1 : L) ∈ centerSubmodule ℒ := hDZ u.2.1.2
      have hvZ : (v.2.1 : L) ∈ centerSubmodule ℒ := hDZ v.2.1.2
      rw [heq]
      simp only [map_add, LinearMap.add_apply,
        bracket_eq_zero_of_mem_center_left ℒ huZ,
        bracket_eq_zero_of_mem_center_right ℒ _ hvZ, add_zero] }

/-- Evaluation of `ganeaProjHom`. -/
@[simp] theorem ganeaProjHom_apply (hcl2 : IsNilpotentOfClassTwo ℒ)
    (liftV : (L ⧸ derivedSubmodule ℒ) →ₗ[F] L)
    (hliftV_mem : ∀ {i : ZMod 2} {q : L ⧸ derivedSubmodule ℒ},
      q ∈ quotientGrading ℒ (derivedSubmodule ℒ) i → liftV q ∈ ℒ i)
    (hmkQ_liftV : ∀ q : L ⧸ derivedSubmodule ℒ, (derivedSubmodule ℒ).mkQ (liftV q) = q)
    (u : GaneaExtCarrier ℒ) :
    ganeaProjHom ℒ hcl2 liftV hliftV_mem hmkQ_liftV u = liftV u.1 + (u.2.1 : L) := by rfl

/-- Kernel inclusion `ker (ganeaMap P₀ hcl2) ≤ ganeaJacobiSubmodule ℒ` derived from any lifting
`ψ : Hom ℱ₀ (ganeaExtGrading ℒ)` of `P₀.π` across `ganeaProjHom`. -/
theorem ker_ganeaMap_le_of_lift {F' : Type*} [AddCommGroup F'] [Module F F']
    {ℱ₀ : ZMod 2 → Submodule F F'} [DirectSum.Decomposition ℱ₀] [LieSuperalgebra F ℱ₀]
    (hcl2 : IsNilpotentOfClassTwo ℒ) (P₀ : FreePresentation ℒ ℱ₀)
    (liftV : (L ⧸ derivedSubmodule ℒ) →ₗ[F] L)
    (hliftV_mem : ∀ {i : ZMod 2} {q : L ⧸ derivedSubmodule ℒ},
      q ∈ quotientGrading ℒ (derivedSubmodule ℒ) i → liftV q ∈ ℒ i)
    (hmkQ_liftV : ∀ q : L ⧸ derivedSubmodule ℒ, (derivedSubmodule ℒ).mkQ (liftV q) = q)
    (ψ :
      let _ := ganeaExtDecomp ℒ
      let _ := ganeaExtLieSuper ℒ hcl2
      Hom _ ℱ₀ (ganeaExtGrading ℒ))
    (hgψ :
      let _ := ganeaExtDecomp ℒ
      let _ := ganeaExtLieSuper ℒ hcl2
      (ganeaProjHom ℒ hcl2 liftV hliftV_mem hmkQ_liftV).comp ψ = P₀.π) :
    LinearMap.ker (ganeaMap P₀ hcl2) ≤ ganeaJacobiSubmodule ℒ := by
  let _ := ganeaExtDecomp ℒ
  let _ := ganeaExtLieSuper ℒ hcl2
  let D := derivedSubmodule ℒ
  have hψ_fst : ∀ x : F', (ψ x).1 = D.mkQ (P₀.π x) := fun x ↦ by
    have hx : liftV (ψ x).1 + ((ψ x).2.1 : L) = P₀.π x := by
      rw [← ganeaProjHom_apply ℒ hcl2 liftV hliftV_mem hmkQ_liftV (ψ x),
        ← Hom.comp_apply _ ψ x, hgψ]
    have hq := congrArg D.mkQ hx
    rw [map_add, hmkQ_liftV, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero D).mpr (ψ x).2.1.2, add_zero] at hq
    exact hq
  have hψ_ker : ∀ r ∈ P₀.π.kerSubmodule, (ψ r).1 = 0 ∧ (ψ r).2.1 = 0 := fun r hr ↦ by
    have hgx : liftV (ψ r).1 + ((ψ r).2.1 : L) = 0 := by
      rw [← ganeaProjHom_apply ℒ hcl2 liftV hliftV_mem hmkQ_liftV (ψ r),
        ← Hom.comp_apply _ ψ r, hgψ, P₀.π.mem_kerSubmodule_iff.mp hr]
    have h1 : (ψ r).1 = 0 := by
      have := hψ_fst r
      rwa [P₀.π.mem_kerSubmodule_iff.mp hr, map_zero] at this
    rw [h1, map_zero, zero_add] at hgx
    exact ⟨h1, Subtype.ext hgx⟩
  have hψ_der : ∀ s ∈ derivedSubmodule ℱ₀, (ψ s).1 = 0 ∧ ((ψ s).2.1 : L) = P₀.π s := by
    intro s hs; rw [derivedSubmodule_def] at hs
    have h1 : (ψ s).1 = 0 := by
      refine Submodule.span_induction ?_ (by rw [map_zero]; rfl)
        (fun a b _ _ ha hb ↦ by rw [map_add, Prod.fst_add, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [map_smul, Prod.smul_fst, ha, smul_zero]) hs
      rintro _ ⟨a, b, rfl⟩
      rw [ψ.map_bracket]; rfl
    have hgx : liftV (ψ s).1 + ((ψ s).2.1 : L) = P₀.π s := by
      rw [← ganeaProjHom_apply ℒ hcl2 liftV hliftV_mem hmkQ_liftV (ψ s),
        ← Hom.comp_apply _ ψ s, hgψ]
    rw [h1, map_zero, zero_add] at hgx
    exact ⟨h1, hgx⟩
  have hψ_ker_br :
      (bracketIdeal ℱ₀ P₀.π.kerSubmodule).comap
        (derivedSubmodule ℱ₀ ⊓ P₀.π.kerSubmodule).subtype ≤
        LinearMap.ker
          ({ toFun := fun t : ↥(derivedSubmodule ℱ₀ ⊓ P₀.π.kerSubmodule) ↦ (ψ t.1).2.2
             map_add' := fun _ _ ↦ by
               change (ψ (_ + _)).2.2 = (ψ _).2.2 + (ψ _).2.2
               rw [map_add, Prod.snd_add, Prod.snd_add]
             map_smul' := fun _ _ ↦ by
               change (ψ (_ • _)).2.2 = _ • (ψ _).2.2
               rw [map_smul, Prod.smul_snd, Prod.smul_snd, RingHom.id_apply] } :
            ↥(derivedSubmodule ℱ₀ ⊓ P₀.π.kerSubmodule) →ₗ[F] GaneaQuot ℒ) := by
    rintro ⟨x, _, _⟩ hxbr
    rw [Submodule.mem_comap, Submodule.coe_subtype, bracketIdeal_def] at hxbr
    rw [LinearMap.mem_ker]
    refine Submodule.span_induction (p := fun y _ ↦ (ψ y).2.2 = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, Prod.snd_add, Prod.snd_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, Prod.smul_snd, Prod.smul_snd, ha, smul_zero]) hxbr
    rintro _ ⟨a, r, hr, rfl⟩
    obtain ⟨hr1, hr2⟩ := hψ_ker r hr
    rw [ψ.map_bracket]
    change ganeaBracketQ ℒ ((ψ a).1, (ψ a).2.1) ((ψ r).1, (ψ r).2.1) = 0
    simp [hr1, hr2, ganeaBracketQ]
  let Φ : schurMultiplier P₀ →ₗ[F] GaneaQuot ℒ :=
    ((bracketIdeal ℱ₀ P₀.π.kerSubmodule).comap
      (derivedSubmodule ℱ₀ ⊓ P₀.π.kerSubmodule).subtype).liftQ _ hψ_ker_br
  have hΦ_mk : ∀ t : ↥(derivedSubmodule ℱ₀ ⊓ P₀.π.kerSubmodule),
      Φ (schurMultiplier.mk P₀ t) = (ψ t.1).2.2 := fun t ↦ by
    rw [schurMultiplier.mk_def]; rfl
  intro t ht
  rw [LinearMap.mem_ker] at ht
  suffices hsec : Φ.comp (ganeaMap P₀ hcl2) = (ganeaJacobiSubmodule ℒ).mkQ by
    exact (Submodule.Quotient.mk_eq_zero (ganeaJacobiSubmodule ℒ)).mp
      (by rw [← Submodule.mkQ_apply (ganeaJacobiSubmodule ℒ), ← hsec,
        LinearMap.comp_apply, ht, map_zero])
  apply TensorProduct.ext'
  intro q z
  rcases Submodule.Quotient.mk_surjective D q with ⟨l, rfl⟩
  rcases P₀.surjective l with ⟨x, rfl⟩
  have hz_map : z.1 ∈ (derivedSubmodule ℱ₀).map P₀.π.toLinearMap := by
    rw [P₀.π.map_derivedSubmodule_eq_of_surjective P₀.surjective]; exact z.2
  rcases hz_map with ⟨s, hsD, hs_eq⟩
  obtain ⟨hs1, hs2⟩ := hψ_der s hsD
  rw [show z = ⟨P₀.π s, hs_eq ▸ z.2⟩ from Subtype.ext hs_eq.symm,
    LinearMap.comp_apply, ganeaMap_tmul, hΦ_mk, ψ.map_bracket]
  change ganeaBracketQ ℒ ((ψ x).1, (ψ x).2.1) ((ψ s).1, (ψ s).2.1) =
    (ganeaJacobiSubmodule ℒ).mkQ (D.mkQ (P₀.π x) ⊗ₜ[F] ⟨P₀.π s, hs_eq ▸ z.2⟩)
  rw [hs1, ganeaBracketQ_right_fst_zero ℒ, hψ_fst x,
    show (ψ s).2.1 = ⟨P₀.π s, hs_eq ▸ z.2⟩ from Subtype.ext hs2]

end GaneaExtension

end Papers.arxiv_2303_15088
