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
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2303_15088.GaneaSequence

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Epicenter Characterization for Class-Two Nilpotent Lie Superalgebras

Formalization of the finite-dimensional abelian capability criterion (sufficient direction for
Theorem `\label{th4.22}`), the epicenter inclusion `Z^*(L) ≤ [L, L]`, Lemma `\label{lemm2.9}`
(lines 323–325), and Corollary `\label{cor2.10}` (lines 347–351) in Section 1 of Ibrahem Yakzan
Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two and
skew-supersymmetric bilinear maps" (`arXiv:2303.15088`):

- `IsAbelian.isCapable_of_finiteDimensional`: capability of abelian Lie superalgebras `A(m | n)`
  when `(m = 0 ∧ n = 1) ∨ 2 ≤ m + n`.
- `epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo`: `epicenter.{u} ℒ ≤ derivedSubmodule ℒ`
  for finite-dimensional class-two nilpotent `(L, ℒ)` over a field of characteristic `≠ 2`.
- `le_epicenter_iff_le_center_inf_derived_and_ker_ganea` (`\label{lemm2.9}`) and
  `le_epicenter_imp_bracket_ker_ganea`: ideal epicenter criterion via `ganeaMap`.
- `epicenterKerSubmodule`, `epicenter_eq_ker_ganea`, and `mem_epicenter_iff_ker_ganea`
  (`\label{cor2.10}`): elementwise description of `Z^*(L)` via `ker (ganeaMap P hcl2)`.

## Main declarations

- `Papers.«arxiv-2303.15088».IsAbelian.isCapable_of_finiteDimensional`
- `Papers.«arxiv-2303.15088».epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo`
- `Papers.«arxiv-2303.15088».le_epicenter_iff_le_center_inf_derived_and_ker_ganea`
- `Papers.«arxiv-2303.15088».epicenterKerSubmodule`
- `Papers.«arxiv-2303.15088».epicenter_eq_ker_ganea`
- `Papers.«arxiv-2303.15088».mem_epicenter_iff_ker_ganea`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv
open scoped TensorProduct

universe u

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


/-! ### Section 3: Epicenter Characterization for Class-Two Nilpotent Lie Superalgebras -/

section EpicenterCharacterization

/-- **Theorem 1.3 (`\label{th4.22}`, sufficient direction)**: A finite-dimensional abelian Lie
superalgebra `A(m | n)` over a field `F` is capable whenever `(m = 0 ∧ n = 1) ∨ 2 ≤ m + n`. -/
theorem IsAbelian.isCapable_of_finiteDimensional
    {F : Type*} {A : Type u} [Field F] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    {𝒜 : ZMod 2 → Submodule F A} [DirectSum.Decomposition 𝒜] [LieSuperalgebra F 𝒜]
    (hab : IsAbelian 𝒜)
    (hdim : (Module.finrank F ↥(𝒜 0) = 0 ∧ Module.finrank F ↥(𝒜 1) = 1) ∨
      2 ≤ Module.finrank F ↥(𝒜 0) + Module.finrank F ↥(𝒜 1)) :
    IsCapable.{u} 𝒜 := by
  let m := Module.finrank F ↥(𝒜 0)
  let n := Module.finrank F ↥(𝒜 1)
  let b₀ : Module.Basis (Fin m) F ↥(𝒜 0) := Module.finBasis F ↥(𝒜 0)
  let b₁ : Module.Basis (Fin n) F ↥(𝒜 1) := Module.finBasis F ↥(𝒜 1)
  let c₀ (x : A) (i : Fin m) : F := b₀.repr ⟨proj 𝒜 0 x, proj_mem 𝒜 0 x⟩ i
  let c₁ (x : A) (j : Fin n) : F := b₁.repr ⟨proj 𝒜 1 x, proj_mem 𝒜 1 x⟩ j
  let σ (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩
  let B₀ (x y : A) : A :=
    ∑ i : Fin m, (c₀ x i * c₀ y (σ i) - c₀ y i * c₀ x (σ i)) • ((b₀ i : ↥(𝒜 0)) : A)
  let B₁ (x y : A) : A := ∑ j : Fin n, (c₁ x j * c₁ y j) • ((b₁ j : ↥(𝒜 1)) : A)
  let P₀₁ (x y : A) : A := if h : 0 < m then c₀ x ⟨0, h⟩ • proj 𝒜 1 y else 0
  let P₁₀ (x y : A) : A := -(if h : 0 < m then c₀ y ⟨0, h⟩ • proj 𝒜 1 x else 0)
  have hB₀_mem : ∀ x y, B₀ x y ∈ 𝒜 0 := fun _ _ ↦ sum_mem fun i _ ↦ (𝒜 0).smul_mem _ (b₀ i).2
  have hB₁_mem : ∀ x y, B₁ x y ∈ 𝒜 1 := fun _ _ ↦ sum_mem fun j _ ↦ (𝒜 1).smul_mem _ (b₁ j).2
  have hP₀₁_mem : ∀ x y, P₀₁ x y ∈ 𝒜 1 := fun x y ↦ by
    dsimp only [P₀₁]; split_ifs
    · exact (𝒜 1).smul_mem _ (proj_mem 𝒜 1 y)
    · exact zero_mem _
  have hP₁₀_mem : ∀ x y, P₁₀ x y ∈ 𝒜 1 := fun x y ↦ neg_mem (hP₀₁_mem y x)
  have hB₀_1 : ∀ {x : A}, x ∈ 𝒜 1 → ∀ y : A, B₀ x y = 0 ∧ B₀ y x = 0 := by
    intro x hx y
    have hc : ∀ i, c₀ x i = 0 := fun i ↦ by
      have hz : (⟨proj 𝒜 0 x, proj_mem 𝒜 0 x⟩ : ↥(𝒜 0)) = 0 :=
        Subtype.ext (proj_of_mem_ne 𝒜 hx (by decide))
      simp only [c₀, hz, map_zero, Finsupp.zero_apply]
    simp [B₀, hc]
  have hB₁_0 : ∀ {x : A}, x ∈ 𝒜 0 → ∀ y : A, B₁ x y = 0 ∧ B₁ y x = 0 := by
    intro x hx y
    have hc : ∀ j, c₁ x j = 0 := fun j ↦ by
      have hz : (⟨proj 𝒜 1 x, proj_mem 𝒜 1 x⟩ : ↥(𝒜 1)) = 0 :=
        Subtype.ext (proj_of_mem_ne 𝒜 hx (by decide))
      simp only [c₁, hz, map_zero, Finsupp.zero_apply]
    simp [B₁, hc]
  have hP_00 : ∀ {x y : A}, x ∈ 𝒜 0 → y ∈ 𝒜 0 → P₀₁ x y = 0 ∧ P₁₀ x y = 0 :=
    fun {x y} hx hy ↦ by
    simp [P₀₁, P₁₀, proj_of_mem_ne 𝒜 hy (by decide : (0 : ZMod 2) ≠ 1),
      proj_of_mem_ne 𝒜 hx (by decide : (0 : ZMod 2) ≠ 1)]
  have hP_11 : ∀ {x y : A}, x ∈ 𝒜 1 → y ∈ 𝒜 1 → P₀₁ x y = 0 ∧ P₁₀ x y = 0 := by
    intro x y hx hy
    have hc : ∀ {u : A}, u ∈ 𝒜 1 → ∀ i, c₀ u i = 0 := fun {u} hu i ↦ by
      have hz : (⟨proj 𝒜 0 u, proj_mem 𝒜 0 u⟩ : ↥(𝒜 0)) = 0 :=
        Subtype.ext (proj_of_mem_ne 𝒜 hu (by decide : (1 : ZMod 2) ≠ 0))
      simp only [c₀, hz, map_zero, Finsupp.zero_apply]
    simp [P₀₁, P₁₀, hc hx, hc hy]
  let 𝒜op : ZMod 2 → Submodule F A := fun i ↦ 𝒜 (i + 1)
  let _ : DirectSum.Decomposition 𝒜op :=
    let pOpp (i : ZMod 2) : A →ₗ[F] ↥(𝒜op i) :=
      { toFun := fun x ↦ ⟨proj 𝒜 (i + 1) x, proj_mem 𝒜 (i + 1) x⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    DirectSum.Decomposition.ofLinearMap 𝒜op
      ((DirectSum.lof F (ZMod 2) (fun i ↦ ↥(𝒜op i)) 0).comp (pOpp 0) +
        (DirectSum.lof F (ZMod 2) (fun i ↦ ↥(𝒜op i)) 1).comp (pOpp 1))
      (LinearMap.ext fun x ↦ by
        simp only [pOpp, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        rw [add_comm]; exact proj_zero_add_proj_one 𝒜 x)
      (DirectSum.linearMap_ext F fun i ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
          LinearMap.id_apply]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · have h0 : pOpp 0 y.1 = y := Subtype.ext (proj_of_mem_same 𝒜 y.2)
          have h1 : pOpp 1 y.1 = 0 := Subtype.ext (proj_of_mem_ne 𝒜 y.2 (by decide))
          rw [h0, h1, map_zero, add_zero]
        · have h0 : pOpp 0 y.1 = 0 := Subtype.ext (proj_of_mem_ne 𝒜 y.2 (by decide))
          have h1 : pOpp 1 y.1 = y := Subtype.ext (proj_of_mem_same 𝒜 y.2)
          rw [h0, h1, map_zero, zero_add])
  let _ : DirectSum.Decomposition (directProdGrading 𝒜 𝒜op) := decompositionDirectProdGrading 𝒜 𝒜op
  let ℰ := directProdGrading 𝒜 (directProdGrading 𝒜 𝒜op)
  let _ : DirectSum.Decomposition ℰ := decompositionDirectProdGrading 𝒜 (directProdGrading 𝒜 𝒜op)
  let brFn (x y : A × A × A) : A × A × A :=
    (0, B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1, B₁ x.1 y.1)
  have hc₀_add : ∀ x y i, c₀ (x + y) i = c₀ x i + c₀ y i := fun x y i ↦ by
    have hsub : (⟨proj 𝒜 0 (x + y), proj_mem 𝒜 0 (x + y)⟩ : ↥(𝒜 0)) =
        ⟨proj 𝒜 0 x, proj_mem 𝒜 0 x⟩ + ⟨proj 𝒜 0 y, proj_mem 𝒜 0 y⟩ := Subtype.ext (map_add _ _ _)
    dsimp only [c₀]; rw [hsub, map_add, Finsupp.add_apply]
  have hc₀_smul : ∀ r x i, c₀ (r • x) i = r * c₀ x i := fun r x i ↦ by
    have hsub : (⟨proj 𝒜 0 (r • x), proj_mem 𝒜 0 (r • x)⟩ : ↥(𝒜 0)) =
        r • ⟨proj 𝒜 0 x, proj_mem 𝒜 0 x⟩ := Subtype.ext (map_smul _ _ _)
    dsimp only [c₀]; rw [hsub, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hc₁_add : ∀ x y j, c₁ (x + y) j = c₁ x j + c₁ y j := fun x y j ↦ by
    have hsub : (⟨proj 𝒜 1 (x + y), proj_mem 𝒜 1 (x + y)⟩ : ↥(𝒜 1)) =
        ⟨proj 𝒜 1 x, proj_mem 𝒜 1 x⟩ + ⟨proj 𝒜 1 y, proj_mem 𝒜 1 y⟩ := Subtype.ext (map_add _ _ _)
    dsimp only [c₁]; rw [hsub, map_add, Finsupp.add_apply]
  have hc₁_smul : ∀ r x j, c₁ (r • x) j = r * c₁ x j := fun r x j ↦ by
    have hsub : (⟨proj 𝒜 1 (r • x), proj_mem 𝒜 1 (r • x)⟩ : ↥(𝒜 1)) =
        r • ⟨proj 𝒜 1 x, proj_mem 𝒜 1 x⟩ := Subtype.ext (map_smul _ _ _)
    dsimp only [c₁]; rw [hsub, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hB₀_add_l : ∀ x₁ x₂ y, B₀ (x₁ + x₂) y = B₀ x₁ y + B₀ x₂ y := fun x₁ x₂ y ↦ by
    dsimp only [B₀]; simp_rw [hc₀_add]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← add_smul]; congr 1; ring
  have hB₀_add_r : ∀ x y₁ y₂, B₀ x (y₁ + y₂) = B₀ x y₁ + B₀ x y₂ := fun x y₁ y₂ ↦ by
    dsimp only [B₀]; simp_rw [hc₀_add]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← add_smul]; congr 1; ring
  have hB₀_smul_l : ∀ (r : F) (x y : A), B₀ (r • x) y = r • B₀ x y := fun r x y ↦ by
    dsimp only [B₀]; simp_rw [hc₀_smul]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]; congr 1; ring
  have hB₀_smul_r : ∀ (r : F) (x y : A), B₀ x (r • y) = r • B₀ x y := fun r x y ↦ by
    dsimp only [B₀]; simp_rw [hc₀_smul]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]; congr 1; ring
  have hB₁_add_l : ∀ x₁ x₂ y, B₁ (x₁ + x₂) y = B₁ x₁ y + B₁ x₂ y := fun x₁ x₂ y ↦ by
    dsimp only [B₁]; simp_rw [hc₁_add]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← add_smul]; congr 1; ring
  have hB₁_add_r : ∀ x y₁ y₂, B₁ x (y₁ + y₂) = B₁ x y₁ + B₁ x y₂ := fun x y₁ y₂ ↦ by
    dsimp only [B₁]; simp_rw [hc₁_add]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← add_smul]; congr 1; ring
  have hB₁_smul_l : ∀ (r : F) (x y : A), B₁ (r • x) y = r • B₁ x y := fun r x y ↦ by
    dsimp only [B₁]; simp_rw [hc₁_smul]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; congr 1; ring
  have hB₁_smul_r : ∀ (r : F) (x y : A), B₁ x (r • y) = r • B₁ x y := fun r x y ↦ by
    dsimp only [B₁]; simp_rw [hc₁_smul]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; congr 1; ring
  have hP₀₁_add_l : ∀ x₁ x₂ y, P₀₁ (x₁ + x₂) y = P₀₁ x₁ y + P₀₁ x₂ y := fun x₁ x₂ y ↦ by
    dsimp only [P₀₁]; split_ifs
    · rw [hc₀_add, add_smul]
    · rw [add_zero]
  have hP₀₁_add_r : ∀ x y₁ y₂, P₀₁ x (y₁ + y₂) = P₀₁ x y₁ + P₀₁ x y₂ := fun x y₁ y₂ ↦ by
    dsimp only [P₀₁]; split_ifs
    · rw [map_add, smul_add]
    · rw [add_zero]
  have hP₀₁_smul_l : ∀ (r : F) (x y : A), P₀₁ (r • x) y = r • P₀₁ x y := fun r x y ↦ by
    dsimp only [P₀₁]; split_ifs
    · rw [hc₀_smul, mul_smul]
    · rw [smul_zero]
  have hP₀₁_smul_r : ∀ (r : F) (x y : A), P₀₁ x (r • y) = r • P₀₁ x y := fun r x y ↦ by
    dsimp only [P₀₁]; split_ifs
    · rw [map_smul, smul_comm]
    · rw [smul_zero]
  have hP₁₀_def : ∀ x y, P₁₀ x y = -P₀₁ y x := fun _ _ ↦ rfl
  have hP₁₀_add_l : ∀ x₁ x₂ y, P₁₀ (x₁ + x₂) y = P₁₀ x₁ y + P₁₀ x₂ y := fun x₁ x₂ y ↦ by
    rw [hP₁₀_def, hP₀₁_add_r, neg_add, ← hP₁₀_def, ← hP₁₀_def]
  have hP₁₀_add_r : ∀ x y₁ y₂, P₁₀ x (y₁ + y₂) = P₁₀ x y₁ + P₁₀ x y₂ := fun x y₁ y₂ ↦ by
    rw [hP₁₀_def, hP₀₁_add_l, neg_add, ← hP₁₀_def, ← hP₁₀_def]
  have hP₁₀_smul_l : ∀ (r : F) (x y : A), P₁₀ (r • x) y = r • P₁₀ x y := fun r x y ↦ by
    dsimp only [P₁₀]; split_ifs
    · rw [map_smul, smul_comm, smul_neg]
    · rw [neg_zero, smul_zero]
  have hP₁₀_smul_r : ∀ (r : F) (x y : A), P₁₀ x (r • y) = r • P₁₀ x y := fun r x y ↦ by
    dsimp only [P₁₀]; split_ifs
    · rw [hc₀_smul, mul_smul, smul_neg]
    · rw [neg_zero, smul_zero]
  have hB₀_zero_l : ∀ y, B₀ 0 y = 0 := fun y ↦ by
    simpa using hB₀_smul_l 0 0 y
  have hB₁_zero_l : ∀ y, B₁ 0 y = 0 := fun y ↦ by
    simpa using hB₁_smul_l 0 0 y
  have hP₀₁_zero_l : ∀ y, P₀₁ 0 y = 0 := fun y ↦ by
    simpa using hP₀₁_smul_l 0 0 y
  have hP₁₀_zero_l : ∀ y, P₁₀ 0 y = 0 := fun y ↦ by
    simpa using hP₁₀_smul_l 0 0 y
  have hbr_zero_l : ∀ y, brFn (0, 0, 0) y = 0 := fun y ↦ by
    dsimp only [brFn]
    rw [hB₀_zero_l, hP₀₁_zero_l, hP₁₀_zero_l, hB₁_zero_l, add_zero, add_zero]; rfl
  let _ : LieSuperalgebra F ℰ :=
    { bracket := LinearMap.mk₂ F brFn
        (fun x₁ x₂ y ↦ Prod.ext (add_zero 0).symm (Prod.ext
          (by
            change B₀ (x₁.1 + x₂.1) y.1 + P₀₁ (x₁.1 + x₂.1) y.1 + P₁₀ (x₁.1 + x₂.1) y.1 =
              (B₀ x₁.1 y.1 + P₀₁ x₁.1 y.1 + P₁₀ x₁.1 y.1) +
                (B₀ x₂.1 y.1 + P₀₁ x₂.1 y.1 + P₁₀ x₂.1 y.1)
            rw [hB₀_add_l, hP₀₁_add_l, hP₁₀_add_l]; abel)
          (by
            change B₁ (x₁.1 + x₂.1) y.1 = _
            rw [hB₁_add_l]; rfl)))
        (fun r x y ↦ Prod.ext (smul_zero r).symm (Prod.ext
          (by
            change B₀ (r • x.1) y.1 + P₀₁ (r • x.1) y.1 + P₁₀ (r • x.1) y.1 = _
            rw [hB₀_smul_l, hP₀₁_smul_l, hP₁₀_smul_l, ← smul_add, ← smul_add]; rfl)
          (by
            change B₁ (r • x.1) y.1 = _
            rw [hB₁_smul_l]; rfl)))
        (fun x y₁ y₂ ↦ Prod.ext (add_zero 0).symm (Prod.ext
          (by
            change B₀ x.1 (y₁.1 + y₂.1) + P₀₁ x.1 (y₁.1 + y₂.1) + P₁₀ x.1 (y₁.1 + y₂.1) =
              (B₀ x.1 y₁.1 + P₀₁ x.1 y₁.1 + P₁₀ x.1 y₁.1) +
                (B₀ x.1 y₂.1 + P₀₁ x.1 y₂.1 + P₁₀ x.1 y₂.1)
            rw [hB₀_add_r, hP₀₁_add_r, hP₁₀_add_r]; abel)
          (by
            change B₁ x.1 (y₁.1 + y₂.1) = _
            rw [hB₁_add_r]; rfl)))
        (fun r x y ↦ Prod.ext (smul_zero r).symm (Prod.ext
          (by
            change B₀ x.1 (r • y.1) + P₀₁ x.1 (r • y.1) + P₁₀ x.1 (r • y.1) = _
            rw [hB₀_smul_r, hP₀₁_smul_r, hP₁₀_smul_r, ← smul_add, ← smul_add]; rfl)
          (by
            change B₁ x.1 (r • y.1) = _
            rw [hB₁_smul_r]; rfl)))
      bracket_mem_grading := fun {i j x y} hx hy ↦ by
        have hx' := mem_directProdGrading_iff.mp hx
        have hy' := mem_directProdGrading_iff.mp hy
        have hx1 : x.1 ∈ 𝒜 i := hx'.1
        have hy1 : y.1 ∈ 𝒜 j := hy'.1
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        refine mem_directProdGrading_iff.mpr ⟨zero_mem _, mem_directProdGrading_iff.mpr ⟨?_, ?_⟩⟩
        · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 ∈ 𝒜 (0 + 0)
            rw [zero_add, (hP_00 hx1 hy1).1, (hP_00 hx1 hy1).2, add_zero, add_zero]
            exact hB₀_mem x.1 y.1
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 ∈ 𝒜 (0 + 1)
            have hP10_zero : P₁₀ x.1 y.1 = 0 := by
              have hc : ∀ k, c₀ y.1 k = 0 := fun k ↦ by
                have hz : (⟨proj 𝒜 0 y.1, proj_mem 𝒜 0 y.1⟩ : ↥(𝒜 0)) = 0 :=
                  Subtype.ext (proj_of_mem_ne 𝒜 hy1 (by decide : (1 : ZMod 2) ≠ 0))
                simp only [c₀, hz, map_zero, Finsupp.zero_apply]
              rw [hP₁₀_def]
              dsimp only [P₀₁]; split_ifs <;> simp [hc]
            rw [zero_add, (hB₀_1 hy1 x.1).2, hP10_zero, zero_add, add_zero]
            exact hP₀₁_mem x.1 y.1
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 ∈ 𝒜 (1 + 0)
            rw [add_zero, (hB₀_1 hx1 y.1).1, zero_add]
            have hP01_zero : P₀₁ x.1 y.1 = 0 := by
              have hc : ∀ i, c₀ x.1 i = 0 := fun i ↦ by
                have hz : (⟨proj 𝒜 0 x.1, proj_mem 𝒜 0 x.1⟩ : ↥(𝒜 0)) = 0 :=
                  Subtype.ext (proj_of_mem_ne 𝒜 hx1 (by decide : (1 : ZMod 2) ≠ 0))
                simp only [c₀, hz, map_zero, Finsupp.zero_apply]
              dsimp only [P₀₁]; split_ifs <;> simp [hc]
            rw [hP01_zero, zero_add]
            exact hP₁₀_mem x.1 y.1
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 ∈ 𝒜 (1 + 1)
            rw [h11, (hB₀_1 hx1 y.1).1, (hP_11 hx1 hy1).1, (hP_11 hx1 hy1).2, add_zero, add_zero]
            exact zero_mem _
        · change B₁ x.1 y.1 ∈ 𝒜 (i + j + 1)
          rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
          · rw [zero_add, zero_add, (hB₁_0 hx1 y.1).1]; exact zero_mem _
          · rw [zero_add, h11, (hB₁_0 hx1 y.1).1]; exact zero_mem _
          · rw [add_zero, h11, (hB₁_0 hy1 x.1).2]; exact zero_mem _
          · rw [h11, zero_add]; exact hB₁_mem x.1 y.1
      bracket_skew := fun {i j x y} hx hy ↦ by
        have hx1 : x.1 ∈ 𝒜 i := (mem_directProdGrading_iff.mp hx).1
        have hy1 : y.1 ∈ 𝒜 j := (mem_directProdGrading_iff.mp hy).1
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [koszulSign_zero_left, one_smul]
          refine Prod.ext (neg_zero).symm (Prod.ext ?_ ?_)
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 =
              -(B₀ y.1 x.1 + P₀₁ y.1 x.1 + P₁₀ y.1 x.1)
            rw [(hP_00 hx1 hy1).1, (hP_00 hx1 hy1).2, (hP_00 hy1 hx1).1, (hP_00 hy1 hx1).2,
              add_zero, add_zero, add_zero, add_zero]
            dsimp only [B₀]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← neg_smul]; congr 1; ring
          · change B₁ x.1 y.1 = -(B₁ y.1 x.1)
            rw [(hB₁_0 hx1 y.1).1, (hB₁_0 hy1 x.1).1, neg_zero]
        · rw [koszulSign_zero_left, one_smul]
          refine Prod.ext (neg_zero).symm (Prod.ext ?_ ?_)
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 =
              -(B₀ y.1 x.1 + P₀₁ y.1 x.1 + P₁₀ y.1 x.1)
            rw [(hB₀_1 hy1 x.1).2, (hB₀_1 hy1 x.1).1, zero_add, zero_add,
              hP₁₀_def x.1 y.1, hP₁₀_def y.1 x.1, neg_add, neg_neg, add_comm]
          · change B₁ x.1 y.1 = -(B₁ y.1 x.1)
            rw [(hB₁_0 hx1 y.1).1, (hB₁_0 hx1 y.1).2, neg_zero]
        · rw [koszulSign_zero_right, one_smul]
          refine Prod.ext (neg_zero).symm (Prod.ext ?_ ?_)
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 =
              -(B₀ y.1 x.1 + P₀₁ y.1 x.1 + P₁₀ y.1 x.1)
            rw [(hB₀_1 hx1 y.1).1, (hB₀_1 hx1 y.1).2, zero_add, zero_add,
              hP₁₀_def x.1 y.1, hP₁₀_def y.1 x.1, neg_add, neg_neg, add_comm]
          · change B₁ x.1 y.1 = -(B₁ y.1 x.1)
            rw [(hB₁_0 hy1 x.1).2, (hB₁_0 hy1 x.1).1, neg_zero]
        · rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · change B₀ x.1 y.1 + P₀₁ x.1 y.1 + P₁₀ x.1 y.1 =
              B₀ y.1 x.1 + P₀₁ y.1 x.1 + P₁₀ y.1 x.1
            rw [(hB₀_1 hx1 y.1).1, (hB₀_1 hx1 y.1).2, (hP_11 hx1 hy1).1, (hP_11 hx1 hy1).2,
              (hP_11 hy1 hx1).1, (hP_11 hy1 hx1).2]
          · change B₁ x.1 y.1 = B₁ y.1 x.1
            dsimp only [B₁]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm]
      bracket_jacobi := fun {i j x y} z _ _ ↦ by
        have h0 : ∀ a b : A × A × A, brFn a (brFn b z) = 0 := fun a b ↦ by
          have h1 : (brFn b z).1 = 0 := rfl
          change brFn a (0, (brFn b z).2) = 0
          dsimp only [brFn]
          have hB₀z : ∀ u, B₀ u 0 = 0 := fun u ↦ by simpa using hB₀_smul_r 0 u 0
          have hB₁z : ∀ u, B₁ u 0 = 0 := fun u ↦ by simpa using hB₁_smul_r 0 u 0
          have hP₀₁z : ∀ u, P₀₁ u 0 = 0 := fun u ↦ by simpa using hP₀₁_smul_r 0 u 0
          have hP₁₀z : ∀ u, P₁₀ u 0 = 0 := fun u ↦ by simpa using hP₁₀_smul_r 0 u 0
          rw [hB₀z, hP₀₁z, hP₁₀z, hB₁z, add_zero, add_zero]; rfl
        have h1 : brFn (brFn x y) z = 0 := hbr_zero_l z
        change brFn x (brFn y z) = brFn (brFn x y) z + koszulSign i j • brFn y (brFn x z)
        rw [h0 x y, h0 y x, h1, smul_zero, add_zero] }
  let p : Hom _ ℰ 𝒜 :=
    { toLinearMap := LinearMap.fst F A (A × A)
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
        rw [add_zero]; exact (mem_directProdGrading_iff.mp hx).1
      map_bracket' := fun x y ↦ ((isAbelian_iff 𝒜).mp hab x.1 y.1).symm }
  have hp : IsCentralExtension p :=
    { surjective := fun u ↦ ⟨(u, 0, 0), rfl⟩
      ker_le_center := fun x hx ↦ (mem_centerSubmodule_iff ℰ).mpr fun y ↦ by
        have hx1 : x.1 = 0 := p.mem_kerSubmodule_iff.mp hx
        change brFn x y = 0
        rw [show x = (0, x.2) from Prod.ext hx1 rfl]
        exact hbr_zero_l y }
  refine IsCapable.of_isCentralExtension_center_eq_bot hp (eq_bot_iff.mpr ?_)
  rintro _ ⟨x, hxZ, rfl⟩
  rw [Submodule.mem_bot]
  change x.1 = 0
  have hc1 : ∀ j : Fin n, c₁ x.1 j = 0 := fun j ↦ by
    have hbr := congrArg (fun q : A × A × A ↦ q.2.2)
      ((mem_centerSubmodule_iff ℰ).mp hxZ (((b₁ j : ↥(𝒜 1)) : A), 0, 0))
    have hc₁_basis : ∀ k : Fin n, c₁ ((b₁ j : ↥(𝒜 1)) : A) k = if j = k then 1 else 0 := fun k ↦ by
      have hbj : ⟨proj 𝒜 1 ((b₁ j : ↥(𝒜 1)) : A), proj_mem 𝒜 1 _⟩ = b₁ j :=
        Subtype.ext (proj_of_mem_same 𝒜 (b₁ j).2)
      dsimp only [c₁]; rw [hbj, Module.Basis.repr_self, Finsupp.single_apply]
    have h2 : B₁ x.1 ((b₁ j : ↥(𝒜 1)) : A) = c₁ x.1 j • ((b₁ j : ↥(𝒜 1)) : A) := by
      dsimp only [B₁]
      simp_rw [hc₁_basis]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    have hbr' : B₁ x.1 ((b₁ j : ↥(𝒜 1)) : A) = 0 := hbr
    rcases smul_eq_zero.mp (h2.symm.trans hbr') with hc | hbv
    · exact hc
    · exact absurd (Subtype.ext hbv) (b₁.ne_zero j)
  have hsub1 : (⟨proj 𝒜 1 x.1, proj_mem 𝒜 1 x.1⟩ : ↥(𝒜 1)) = 0 :=
    b₁.repr.injective (Finsupp.ext fun j ↦ by simp only [map_zero, Finsupp.zero_apply]; exact hc1 j)
  have hp1 : proj 𝒜 1 x.1 = 0 := congrArg Subtype.val hsub1
  have hc0 : ∀ i : Fin m, c₀ x.1 i = 0 := by
    by_cases hm0 : m = 0
    · intro i; exact Fin.elim0 (hm0 ▸ i)
    · by_cases hm2 : 2 ≤ m
      · intro i
        have hne : σ i ≠ i := by
          intro heq
          have hval : (i.1 + 1) % m = i.1 := congrArg Fin.val heq
          have hmod : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
            by_cases hlt : i.1 + 1 < m
            · simp [hlt, Nat.mod_eq_of_lt hlt]
            · simp [show i.1 + 1 = m by omega]
          rw [hmod] at hval; split_ifs at hval <;> omega
        have hbr := congrArg (fun q : A × A × A ↦ q.2.1)
          ((mem_centerSubmodule_iff ℰ).mp hxZ (((b₀ (σ i) : ↥(𝒜 0)) : A), 0, 0))
        have hbr' : B₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A) +
            P₀₁ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A) + P₁₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A) = 0 := hbr
        have hP01_zero : P₀₁ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A) = 0 := by
          dsimp only [P₀₁]; split_ifs
          · rw [proj_of_mem_ne 𝒜 (b₀ (σ i)).2 (by decide : (0 : ZMod 2) ≠ 1), smul_zero]
          · rfl
        have hP10_zero : P₁₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A) = 0 := by
          dsimp only [P₁₀]; split_ifs
          · rw [hp1, smul_zero, neg_zero]
          · rw [neg_zero]
        rw [hP01_zero, hP10_zero, add_zero, add_zero] at hbr'
        have hc₀_basis : ∀ k : Fin m,
            c₀ ((b₀ (σ i) : ↥(𝒜 0)) : A) k = if σ i = k then 1 else 0 := fun k ↦ by
          have hbi : ⟨proj 𝒜 0 ((b₀ (σ i) : ↥(𝒜 0)) : A), proj_mem 𝒜 0 _⟩ = b₀ (σ i) :=
            Subtype.ext (proj_of_mem_same 𝒜 (b₀ (σ i)).2)
          dsimp only [c₀]; rw [hbi, Module.Basis.repr_self, Finsupp.single_apply]
        have hB₀_mem' : B₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A) ∈ 𝒜 0 := hB₀_mem _ _
        have hcoord : b₀.repr ⟨B₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A), hB₀_mem'⟩ i = 0 := by
          have h0sub : (⟨B₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A), hB₀_mem'⟩ : ↥(𝒜 0)) = 0 :=
            Subtype.ext hbr'
          rw [h0sub, map_zero, Finsupp.zero_apply]
        have hcalc : b₀.repr ⟨B₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A), hB₀_mem'⟩ i = c₀ x.1 i := by
          have hsum_sub : (⟨B₀ x.1 ((b₀ (σ i) : ↥(𝒜 0)) : A), hB₀_mem'⟩ : ↥(𝒜 0)) =
              ∑ k : Fin m, (c₀ x.1 k * c₀ ((b₀ (σ i) : ↥(𝒜 0)) : A) (σ k) -
                c₀ ((b₀ (σ i) : ↥(𝒜 0)) : A) k * c₀ x.1 (σ k)) • b₀ k :=
            Subtype.ext (by simp [B₀])
          rw [hsum_sub, map_sum, Finset.sum_apply']
          simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
            Finsupp.single_apply]
          rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
          simp [hc₀_basis (σ i), hc₀_basis i, hne]
        exact hcalc.symm.trans hcoord
      · have hge2 : 2 ≤ m + n := by
          rcases hdim with ⟨hm0', _⟩ | hge2
          · exact absurd hm0' hm0
          · exact hge2
        have hm1 : m = 1 := by omega
        have hn1 : 1 ≤ n := by omega
        have h0lt : 0 < m := by omega
        intro i
        have hi0 : i = ⟨0, h0lt⟩ := Fin.ext (by omega)
        rw [hi0]
        have hbr := congrArg (fun q : A × A × A ↦ q.2.1)
          ((mem_centerSubmodule_iff ℰ).mp hxZ (((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A), 0, 0))
        have hbr' : B₀ x.1 ((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A) +
            P₀₁ x.1 ((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A) +
            P₁₀ x.1 ((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A) = 0 := hbr
        have hB0_zero : B₀ x.1 ((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A) = 0 :=
          (hB₀_1 (b₁ ⟨0, hn1⟩).2 x.1).2
        have hP10_zero : P₁₀ x.1 ((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A) = 0 := by
          simp [P₁₀, h0lt, hp1]
        rw [hB0_zero, hP10_zero, zero_add, add_zero] at hbr'
        have hP01_eq : P₀₁ x.1 ((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A) =
            c₀ x.1 ⟨0, h0lt⟩ • ((b₁ ⟨0, hn1⟩ : ↥(𝒜 1)) : A) := by
          simp [P₀₁, h0lt, proj_of_mem_same 𝒜 (b₁ ⟨0, hn1⟩).2]
        rw [hP01_eq] at hbr'
        rcases smul_eq_zero.mp hbr' with hc | hbv
        · exact hc
        · exact absurd (Subtype.ext hbv) (b₁.ne_zero ⟨0, hn1⟩)
  have hsub0 : (⟨proj 𝒜 0 x.1, proj_mem 𝒜 0 x.1⟩ : ↥(𝒜 0)) = 0 :=
    b₀.repr.injective (Finsupp.ext fun i ↦ by simp only [map_zero, Finsupp.zero_apply]; exact hc0 i)
  have hp0 : proj 𝒜 0 x.1 = 0 := congrArg Subtype.val hsub0
  rw [← proj_zero_add_proj_one 𝒜 x.1, hp0, hp1, add_zero]

/-- For a finite-dimensional class-two nilpotent Lie superalgebra `(L, ℒ)` (`L : Type u`) over a
field `F` of characteristic `≠ 2`, `epicenter.{u} ℒ ≤ derivedSubmodule ℒ`. -/
theorem epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo
    {F : Type*} {L : Type u} [Field F] [NeZero (2 : F)] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hcl2 : IsNilpotentOfClassTwo ℒ) :
    epicenter.{u} ℒ ≤ derivedSubmodule ℒ := by
  let D := derivedSubmodule ℒ
  let hD := isGradedIdeal_derivedSubmodule ℒ
  let _ : DirectSum.Decomposition (quotientGrading ℒ D) :=
    decompositionQuotientGrading ℒ hD.isGradedSubmodule
  let _ : LieSuperalgebra F (quotientGrading ℒ D) := LieSuperalgebra.quotientLieSuperalgebra ℒ hD
  have hab : IsAbelian (quotientGrading ℒ D) :=
    (isAbelian_iff _).mpr fun q₁ q₂ ↦
      Submodule.Quotient.induction_on D q₁ fun x ↦
        Submodule.Quotient.induction_on D q₂ fun y ↦ by
          rw [← Submodule.mkQ_apply D x, ← Submodule.mkQ_apply D y,
            ← mkQ_apply ℒ hD x, ← mkQ_apply ℒ hD y, ← (mkQ ℒ hD).map_bracket,
            mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact bracket_mem_derivedSubmodule ℒ x y
  have hdim : (Module.finrank F ↥(quotientGrading ℒ D 0) = 0 ∧
      Module.finrank F ↥(quotientGrading ℒ D 1) = 1) ∨
      2 ≤ Module.finrank F ↥(quotientGrading ℒ D 0) +
        Module.finrank F ↥(quotientGrading ℒ D 1) := by
    by_contra hlt
    push Not at hlt
    have hnot : ¬ IsAbelian ℒ := (isNilpotentOfClassTwo_def ℒ ▸ hcl2).1
    have hDZ : D ≤ centerSubmodule ℒ :=
      derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2
    have hq1_zero : quotientGrading ℒ D 1 = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hL1_le_D : ℒ 1 ≤ D := fun x hx ↦ by
      have hmem : D.mkQ x ∈ quotientGrading ℒ D 1 :=
        mem_quotientGrading_iff.mpr ⟨x, hx, rfl⟩
      rw [hq1_zero, Submodule.mem_bot] at hmem
      exact (Submodule.Quotient.mk_eq_zero D).mp hmem
    have hbr_zero : ∀ x y : L, bracket ℒ x y = 0 := by
      have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j → bracket ℒ a b = 0 := by
        intro i j a b ha hb
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · have h0_le_one : Module.finrank F ↥(quotientGrading ℒ D 0) ≤ 1 := by omega
          have hcol : ¬ LinearIndependent F ![D.mkQ a, D.mkQ b] := fun hli ↦ by
            have hmem0 : ∀ k : Fin 2, (![D.mkQ a, D.mkQ b] k) ∈ quotientGrading ℒ D 0 := by
              intro k; fin_cases k
              · exact mem_quotientGrading_iff.mpr ⟨a, ha, rfl⟩
              · exact mem_quotientGrading_iff.mpr ⟨b, hb, rfl⟩
            have hle2 := Submodule.finrank_mono (Submodule.span_le.mpr
              (Set.range_subset_iff.mpr hmem0))
            rw [finrank_span_eq_card hli, Fintype.card_fin] at hle2; omega
          rw [Fintype.linearIndependent_iff] at hcol
          push Not at hcol
          rcases hcol with ⟨g, hg_sum, idx, hidx⟩
          rw [Fin.sum_univ_two] at hg_sum
          dsimp at hg_sum
          rw [← Submodule.mkQ_apply D a, ← Submodule.mkQ_apply D b,
            ← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] at hg_sum
          have hgZ : g 0 • a + g 1 • b ∈ centerSubmodule ℒ := hDZ hg_sum
          fin_cases idx
          · have hbr := bracket_eq_zero_of_mem_center_left ℒ hgZ b
            rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
              LinearMap.smul_apply] at hbr
            have hbb : bracket ℒ b b = 0 := by
              have hsk := bracket_skew hb hb
              rw [koszulSign_zero_left, one_smul] at hsk
              have h2 : (2 : F) • bracket ℒ b b = 0 := by
                rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsk
              exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))
            rw [hbb, smul_zero, add_zero] at hbr
            exact (smul_eq_zero.mp hbr).resolve_left hidx
          · have hbr := bracket_eq_zero_of_mem_center_right ℒ a hgZ
            rw [map_add, map_smul, map_smul] at hbr
            have haa : bracket ℒ a a = 0 := by
              have hsk := bracket_skew ha ha
              rw [koszulSign_zero_left, one_smul] at hsk
              have h2 : (2 : F) • bracket ℒ a a = 0 := by
                rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsk
              exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))
            rw [haa, smul_zero, zero_add] at hbr
            exact (smul_eq_zero.mp hbr).resolve_left hidx
        · exact bracket_eq_zero_of_mem_center_right ℒ a (hDZ (hL1_le_D hb))
        · exact bracket_eq_zero_of_mem_center_left ℒ (hDZ (hL1_le_D ha)) b
        · exact bracket_eq_zero_of_mem_center_left ℒ (hDZ (hL1_le_D ha)) b
      intro x y
      rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
      simp only [map_add, LinearMap.add_apply, hhom (proj_mem ℒ _ _) (proj_mem ℒ _ _), add_zero]
    exact hnot ((isAbelian_iff ℒ).mpr hbr_zero)
  exact epicenter_le_of_isCapable_quotient hD (IsAbelian.isCapable_of_finiteDimensional hab hdim)

/-- **Lemma 1.9 (`\label{lemm2.9}`)**: Let `H` be a graded central ideal of a finite-dimensional
class-two nilpotent Lie superalgebra `(L, ℒ)` over a field `F` of characteristic `≠ 2`. Then
`H ≤ epicenter.{u} ℒ` iff `H ≤ centerSubmodule ℒ ⊓ derivedSubmodule ℒ` and every
`(r + [L, L]) ⊗ z` (`z ∈ H`) lies in `LinearMap.ker (ganeaMap P hcl2)`. -/
theorem le_epicenter_iff_le_center_inf_derived_and_ker_ganea
    {F : Type*} {L : Type u} {F' : Type u} [Field F] [NeZero (2 : F)] [AddCommGroup L]
    [Module F L] [FiniteDimensional F L] [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ)
    {H : Submodule F L} (hH : IsGradedIdeal ℒ H) :
    H ≤ epicenter.{u} ℒ ↔
      H ≤ centerSubmodule ℒ ⊓ derivedSubmodule ℒ ∧
        ∀ z ∈ H, ∀ (hz : z ∈ derivedSubmodule ℒ), ∀ (k : ZMod 2) (r : L), r ∈ ℒ k →
          (derivedSubmodule ℒ).mkQ r ⊗ₜ[F] ⟨z, hz⟩ ∈ LinearMap.ker (ganeaMap P hcl2) := by
  constructor
  · intro hHepi
    have hHZ : H ≤ centerSubmodule ℒ := hHepi.trans (epicenter_le_centerSubmodule ℒ)
    have hHD : H ≤ derivedSubmodule ℒ :=
      hHepi.trans (epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo hcl2)
    have hbot := (le_epicenter_iff_range_centralExtensionMap_eq_bot P hH hHZ).mp hHepi
    refine ⟨le_inf hHZ hHD, fun z hzH hzD k r _ ↦ ?_⟩
    rcases P.surjective r with ⟨x, rfl⟩
    rcases P.surjective z with ⟨s, hs⟩
    have hzH' : P.π s ∈ H := hs.symm ▸ hzH
    have hzD' : P.π s ∈ derivedSubmodule ℒ := hHD hzH'
    rw [LinearMap.mem_ker, Submodule.mkQ_apply,
      show (⟨z, hzD⟩ : ↥(derivedSubmodule ℒ)) = ⟨P.π s, hzD'⟩ from Subtype.ext hs.symm,
      ganeaMap_tmul, ← centralExtensionMap_tmul P hH hHZ x hzH',
      ← Submodule.mem_bot F, ← hbot]
    exact ⟨_, rfl⟩
  · rintro ⟨hHinf, hker⟩
    have hHZ : H ≤ centerSubmodule ℒ := hHinf.trans inf_le_left
    have hHD : H ≤ derivedSubmodule ℒ := hHinf.trans inf_le_right
    refine (le_epicenter_iff_range_centralExtensionMap_eq_bot P hH hHZ).mpr (eq_bot_iff.mpr ?_)
    rintro _ ⟨t, rfl⟩
    refine TensorProduct.inductionOn t (fun q z ↦ ?_) (fun u v hu hv ↦ by
      rw [map_add]; exact Submodule.add_mem _ hu hv)
    rcases Submodule.Quotient.mk_surjective _ q with ⟨l, rfl⟩
    have hhom : ∀ (k : ZMod 2) (r : L), r ∈ ℒ k →
        centralExtensionMap P hH hHZ ((derivedSubmodule ℒ).mkQ r ⊗ₜ[F] z) = 0 := by
      intro k r hr
      rcases P.surjective r with ⟨x, rfl⟩
      rcases P.surjective z.1 with ⟨s, hs⟩
      have hzD : P.π s ∈ derivedSubmodule ℒ := hs.symm ▸ hHD z.2
      have h0 : ganeaMap P hcl2 ((derivedSubmodule ℒ).mkQ (P.π x) ⊗ₜ[F] ⟨P.π s, hzD⟩) = 0 := by
        rw [show (⟨P.π s, hzD⟩ : ↥(derivedSubmodule ℒ)) = ⟨z.1, hHD z.2⟩ from Subtype.ext hs]
        exact LinearMap.mem_ker.mp (hker z.1 z.2 (hHD z.2) k (P.π x) hr)
      rw [show z = ⟨P.π s, hs ▸ z.2⟩ from Subtype.ext hs.symm, Submodule.mkQ_apply,
        centralExtensionMap_tmul]
      rwa [Submodule.mkQ_apply, ganeaMap_tmul] at h0
    have hsplit : (Submodule.Quotient.mk l : L ⧸ derivedSubmodule ℒ) =
        (derivedSubmodule ℒ).mkQ (proj ℒ 0 l) + (derivedSubmodule ℒ).mkQ (proj ℒ 1 l) := by
      rw [← map_add, proj_zero_add_proj_one]; rfl
    rw [hsplit, TensorProduct.add_tmul, map_add,
      hhom 0 _ (proj_mem ℒ 0 l), hhom 1 _ (proj_mem ℒ 1 l), add_zero]
    exact zero_mem _

/-- Pure-bracket necessity in Lemma `\label{lemm2.9}`: if `H ≤ epicenter.{u} ℒ`, then for every
bracket `[x, y] ∈ H`, parity `j : ZMod 2`, and `r ∈ ℒ k`,
`(-1)^{|r| j} (r + [L, L]) ⊗ [x, y] ∈ LinearMap.ker (ganeaMap P hcl2)`. -/
theorem le_epicenter_imp_bracket_ker_ganea
    {F : Type*} {L : Type u} {F' : Type u} [Field F] [NeZero (2 : F)] [AddCommGroup L]
    [Module F L] [FiniteDimensional F L] [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ)
    {H : Submodule F L} (hH : IsGradedIdeal ℒ H) (hHepi : H ≤ epicenter.{u} ℒ)
    {j : ZMod 2} {x y : L}
    (hbr : bracket ℒ x y ∈ H) (k : ZMod 2) {r : L} (hr : r ∈ ℒ k) :
    (Superalgebra.koszulSign k j • (derivedSubmodule ℒ).mkQ r) ⊗ₜ[F]
      ⟨bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩ ∈ LinearMap.ker (ganeaMap P hcl2) := by
  have hmem := ((le_epicenter_iff_le_center_inf_derived_and_ker_ganea P hcl2 hH).mp hHepi).2
    (bracket ℒ x y) hbr (bracket_mem_derivedSubmodule ℒ x y) k r hr
  rcases Int.units_eq_one_or (Superalgebra.koszulSign k j) with h | h
  · rw [h, one_smul]; exact hmem
  · rw [h, Units.neg_smul, one_smul, TensorProduct.neg_tmul]; exact Submodule.neg_mem _ hmem

/-- The submodule of `[L, L]` characterized by vanishing under `ganeaMap P hcl2`
(Corollary `\label{cor2.10}`). -/
def epicenterKerSubmodule
    {F L F' : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    Submodule F L where
  carrier := {z : L | ∃ hz : z ∈ derivedSubmodule ℒ,
    ∀ (k : ZMod 2) (r : L), r ∈ ℒ k →
      (derivedSubmodule ℒ).mkQ r ⊗ₜ[F] ⟨z, hz⟩ ∈ LinearMap.ker (ganeaMap P hcl2)}
  zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ by
    have h0 : (⟨0, zero_mem _⟩ : ↥(derivedSubmodule ℒ)) = 0 := rfl
    rw [h0, TensorProduct.tmul_zero]; exact zero_mem _⟩
  add_mem' := fun ⟨hz₁, h₁⟩ ⟨hz₂, h₂⟩ ↦ ⟨add_mem hz₁ hz₂, fun k r hr ↦ by
    have hsum : (⟨_ + _, add_mem hz₁ hz₂⟩ : ↥(derivedSubmodule ℒ)) = ⟨_, hz₁⟩ + ⟨_, hz₂⟩ := rfl
    rw [hsum, TensorProduct.tmul_add]
    exact add_mem (h₁ k r hr) (h₂ k r hr)⟩
  smul_mem' := fun c _ ⟨hz, h⟩ ↦ ⟨Submodule.smul_mem _ c hz, fun k r hr ↦ by
    have hsm : (⟨c • _, Submodule.smul_mem _ c hz⟩ : ↥(derivedSubmodule ℒ)) = c • ⟨_, hz⟩ := rfl
    rw [hsm, TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ c (h k r hr)⟩

/-- **Corollary 1.10 (`\label{cor2.10}`)**: For a finite-dimensional class-two nilpotent Lie
superalgebra `(L, ℒ)` over a field of characteristic `≠ 2`,
`epicenter.{u} ℒ = epicenterKerSubmodule P hcl2`. -/
theorem epicenter_eq_ker_ganea
    {F : Type*} {L : Type u} {F' : Type u} [Field F] [NeZero (2 : F)] [AddCommGroup L]
    [Module F L] [FiniteDimensional F L] [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) :
    epicenter.{u} ℒ = epicenterKerSubmodule P hcl2 := by
  let H := epicenterKerSubmodule P hcl2
  have hH_le_D : H ≤ derivedSubmodule ℒ := fun _ ⟨hz, _⟩ ↦ hz
  have hH_graded : IsGradedIdeal ℒ H :=
    (isGradedIdeal_iff ℒ).mpr
      ⟨fun i z ⟨hz, hker⟩ ↦ ⟨isGradedSubmodule_derivedSubmodule ℒ i z hz, fun k r hr ↦ by
          rcases P.surjective r with ⟨a₀, ha₀⟩
          let a := proj ℱ k a₀
          have ha : a ∈ ℱ k := proj_mem ℱ k a₀
          have hpa : P.π a = r := by rw [← P.π.proj_map k a₀, ha₀, proj_of_mem_same ℒ hr]
          rcases P.surjective z with ⟨s, hs⟩
          have hbr_mem : bracket ℱ a s ∈ bracketIdeal ℱ P.π.kerSubmodule := by
            have h0 := LinearMap.mem_ker.mp (hker k (P.π a) (hpa.symm ▸ hr))
            rw [Submodule.mkQ_apply,
              show (⟨z, hz⟩ : ↥(derivedSubmodule ℒ)) = ⟨P.π s, hs.symm ▸ hz⟩ from
                Subtype.ext hs.symm,
              ganeaMap_tmul, schurMultiplier.mk_eq_zero_iff] at h0
            exact h0
          have hproj_br : proj ℱ (k + i) (bracket ℱ a s) = bracket ℱ a (proj ℱ i s) := by
            have hsplit : bracket ℱ a s =
                bracket ℱ a (proj ℱ i s) + bracket ℱ a (proj ℱ (i + 1) s) := by
              rw [← map_add]
              rcases eq_zero_or_eq_one i with rfl | rfl
              · rw [zero_add, proj_zero_add_proj_one]
              · rw [show (1 : ZMod 2) + 1 = 0 from by decide, add_comm, proj_zero_add_proj_one]
            have hne : k + (i + 1) ≠ k + i := by
              rcases eq_zero_or_eq_one k with rfl | rfl <;>
                rcases eq_zero_or_eq_one i with rfl | rfl <;> decide
            rw [hsplit, map_add, proj_of_mem_same ℱ (bracket_mem_grading ha (proj_mem ℱ i s)),
              proj_of_mem_ne ℱ (bracket_mem_grading ha (proj_mem ℱ (i + 1) s)) hne, add_zero]
          have hbr_i : bracket ℱ a (proj ℱ i s) ∈ bracketIdeal ℱ P.π.kerSubmodule := by
            rw [← hproj_br]
            exact isGradedSubmodule_bracketIdeal ℱ
              P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule (k + i) _ hbr_mem
          have hpi : P.π (proj ℱ i s) = proj ℒ i z := by rw [← P.π.proj_map i s, hs]
          rw [← hpa, Submodule.mkQ_apply, show (⟨proj ℒ i z, _⟩ : ↥(derivedSubmodule ℒ)) =
            ⟨P.π (proj ℱ i s), hpi.symm ▸ isGradedSubmodule_derivedSubmodule ℒ i z hz⟩ from
              Subtype.ext hpi.symm, LinearMap.mem_ker, ganeaMap_tmul,
            schurMultiplier.mk_eq_zero_iff]
          exact hbr_i⟩,
       fun x hx y ↦ by
         rw [(mem_centerSubmodule_iff ℒ).mp
           (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2 (hH_le_D hx)) y]
         exact zero_mem H⟩
  have hH_le_epi : H ≤ epicenter.{u} ℒ :=
    (le_epicenter_iff_le_center_inf_derived_and_ker_ganea P hcl2 hH_graded).mpr
      ⟨le_inf (hH_le_D.trans (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2))
        hH_le_D, fun _ ⟨_, hker⟩ _ k r hr ↦ hker k r hr⟩
  have hepi_le_H : epicenter.{u} ℒ ≤ H := by
    have hprop := (le_epicenter_iff_le_center_inf_derived_and_ker_ganea P hcl2
      (isGradedIdeal_epicenter ℒ)).mp le_rfl
    exact fun z hz ↦ ⟨(hprop.1 hz).2, hprop.2 z hz (hprop.1 hz).2⟩
  exact le_antisymm hepi_le_H hH_le_epi

/-- Elementwise characterization of `epicenter.{u} ℒ` via `ganeaMap`
(Corollary `\label{cor2.10}`). -/
theorem mem_epicenter_iff_ker_ganea
    {F : Type*} {L : Type u} {F' : Type u} [Field F] [NeZero (2 : F)] [AddCommGroup L]
    [Module F L] [FiniteDimensional F L] [AddCommGroup F'] [Module F F']
    {ℒ : ZMod 2 → Submodule F L} {ℱ : ZMod 2 → Submodule F F'}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]
    (P : FreePresentation.{_, u, _, u} ℒ ℱ) (hcl2 : IsNilpotentOfClassTwo ℒ) (z : L) :
    z ∈ epicenter.{u} ℒ ↔
      ∃ hz : z ∈ derivedSubmodule ℒ,
        ∀ (k : ZMod 2) (r : L), r ∈ ℒ k →
          (derivedSubmodule ℒ).mkQ r ⊗ₜ[F] ⟨z, hz⟩ ∈ LinearMap.ker (ganeaMap P hcl2) := by
  rw [epicenter_eq_ker_ganea P hcl2]; rfl

end EpicenterCharacterization

end Papers.arxiv_2303_15088
