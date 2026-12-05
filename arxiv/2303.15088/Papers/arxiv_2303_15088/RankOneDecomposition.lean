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
public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Rank-One Nilpotent Lie Superalgebra Decomposition

Formalization of the lower central series nilpotency criterion and the Heisenberg × abelian
decomposition for rank-one nilpotent Lie superalgebras (`\label{th4.4,th5a}`, lines 200–202) in
Section 1 of Ibrahem Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie
superalgebras of class two and skew-supersymmetric bilinear maps" (`arXiv:2303.15088`):

1. `lowerCentralSeries`, `IsNilpotentLieSuperalgebra`, and
   `isNilpotentOfClassTwo_of_isNilpotent_finrank_derived_eq_one`: any nilpotent Lie superalgebra
   with `1`-dimensional derived subalgebra is nilpotent of class two.
2. `exists_iso_heisenberg_prod_abelian_of_finrank_derived_eq_one`,
   `rank_one_nilpotent_iso_evenHeisenberg_prod_abelian`, and
   `rank_one_nilpotent_iso_oddHeisenberg_prod_abelian`: over a quadratically closed field `F` of
   characteristic not `2`, every finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` of
   superdimension `(k | l)` with `1`-dimensional derived subalgebra is isomorphic to
   `H(m, n) × A(k - 2m - 1 | l - n)` (`1 ≤ m + n`) when `[L, L]` is even, or
   `H_m × A(k - m | l - m - 1)` (`1 ≤ m`) when `[L, L]` is odd.

## Main declarations

- `Papers.«arxiv-2303.15088».lowerCentralSeries`
- `Papers.«arxiv-2303.15088».IsNilpotentLieSuperalgebra`
- `Papers.«arxiv-2303.15088».isNilpotentOfClassTwo_of_isNilpotent_finrank_derived_eq_one`
- `Papers.«arxiv-2303.15088».finrank_inf_zero_add_finrank_inf_one`
- `Papers.«arxiv-2303.15088».exists_iso_heisenberg_prod_abelian_of_finrank_derived_eq_one`
- `Papers.«arxiv-2303.15088».rank_one_nilpotent_iso_evenHeisenberg_prod_abelian`
- `Papers.«arxiv-2303.15088».rank_one_nilpotent_iso_oddHeisenberg_prod_abelian`
-/


public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

/-! ### Lower central series and nilpotency (`lowerCentralSeries`, `IsNilpotentLieSuperalgebra`) -/

section LowerCentralSeries

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The lower central series `γ_n(L)` of a Lie superalgebra `(L, ℒ)`, defined recursively by
`γ_0(L) = ⊤` and `γ_{n + 1}(L) = [L, γ_n(L)]`. -/
@[expose] def lowerCentralSeries : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => bracketIdeal ℒ (lowerCentralSeries n)

/-- Base step `lowerCentralSeries ℒ 0 = ⊤`. -/
@[simp] theorem lowerCentralSeries_zero : lowerCentralSeries ℒ 0 = ⊤ := rfl

/-- Recursive step `lowerCentralSeries ℒ (n + 1) = bracketIdeal ℒ (lowerCentralSeries ℒ n)`. -/
@[simp] theorem lowerCentralSeries_succ (n : ℕ) :
    lowerCentralSeries ℒ (n + 1) = bracketIdeal ℒ (lowerCentralSeries ℒ n) := rfl

/-- The first lower central series term `lowerCentralSeries ℒ 1` equals `derivedSubmodule ℒ`. -/
theorem lowerCentralSeries_one : lowerCentralSeries ℒ 1 = derivedSubmodule ℒ := by
  refine le_antisymm ?_ ?_
  · rw [lowerCentralSeries_succ, lowerCentralSeries_zero, bracketIdeal_le_iff]
    exact fun x y _ ↦ bracket_mem_derivedSubmodule ℒ x y
  · rw [derivedSubmodule_le_iff]
    exact fun x y ↦ bracket_mem_bracketIdeal ℒ x Submodule.mem_top

/-- A Lie superalgebra `(L, ℒ)` is nilpotent if `lowerCentralSeries ℒ c = ⊥` for some `c : ℕ`. -/
def IsNilpotentLieSuperalgebra : Prop := ∃ c : ℕ, lowerCentralSeries ℒ c = ⊥

/-- Definitional unfolding of `IsNilpotentLieSuperalgebra ℒ`. -/
theorem isNilpotentLieSuperalgebra_def :
    IsNilpotentLieSuperalgebra ℒ = (∃ c : ℕ, lowerCentralSeries ℒ c = ⊥) := by rfl

/-- Characterization of `IsNilpotentLieSuperalgebra ℒ`. -/
@[simp] theorem isNilpotentLieSuperalgebra_iff :
    IsNilpotentLieSuperalgebra ℒ ↔ ∃ c : ℕ, lowerCentralSeries ℒ c = ⊥ := Iff.rfl

end LowerCentralSeries

/-- Every nilpotent Lie superalgebra over a field `F` whose derived subalgebra is
`1`-dimensional is nilpotent of class two. -/
theorem isNilpotentOfClassTwo_of_isNilpotent_finrank_derived_eq_one
    {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hnil : IsNilpotentLieSuperalgebra ℒ)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 1) :
    IsNilpotentOfClassTwo ℒ := by
  rw [isNilpotentOfClassTwo_iff]
  have hne_bot : derivedSubmodule ℒ ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank F (derivedSubmodule ℒ) = 0 := by
      rw [hbot]; exact finrank_bot F L
    omega
  refine ⟨hne_bot, ?_⟩
  have h2_le : lowerCentralSeries ℒ 2 ≤ derivedSubmodule ℒ := by
    rw [lowerCentralSeries_succ, lowerCentralSeries_one]
    exact (bracketIdeal_le_derivedSubmodule_inf ℒ (isGradedIdeal_derivedSubmodule ℒ)).trans
      inf_le_left
  have h2_ne : lowerCentralSeries ℒ 2 ≠ derivedSubmodule ℒ := by
    intro h2_eq
    have hconst : ∀ n : ℕ, lowerCentralSeries ℒ (n + 1) = derivedSubmodule ℒ := by
      intro n
      induction n with
      | zero => exact lowerCentralSeries_one ℒ
      | succ n ih =>
        calc lowerCentralSeries ℒ (n + 1 + 1)
            = bracketIdeal ℒ (lowerCentralSeries ℒ (n + 1)) := rfl
          _ = bracketIdeal ℒ (derivedSubmodule ℒ) := by rw [ih]
          _ = lowerCentralSeries ℒ 2 := by rw [← lowerCentralSeries_one ℒ]; rfl
          _ = derivedSubmodule ℒ := h2_eq
    rcases hnil with ⟨_ | n, hc⟩
    · rw [lowerCentralSeries_zero] at hc
      have hle : derivedSubmodule ℒ ≤ ⊥ := hc ▸ le_top
      exact hne_bot (le_bot_iff.mp hle)
    · exact hne_bot (hconst n ▸ hc)
  have hfinD : FiniteDimensional F ↥(derivedSubmodule ℒ) :=
    Module.finite_of_finrank_pos (hdim ▸ Nat.zero_lt_one)
  have hfin2 : FiniteDimensional F ↥(lowerCentralSeries ℒ 2) :=
    FiniteDimensional.of_injective (Submodule.inclusion h2_le) (Submodule.inclusion_injective h2_le)
  have h2_fin_le : Module.finrank F (lowerCentralSeries ℒ 2) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective h2_le)).trans_eq hdim
  have h2_fin_ne : Module.finrank F (lowerCentralSeries ℒ 2) ≠ 1 :=
    fun h1 ↦ h2_ne (Submodule.eq_of_le_of_finrank_eq h2_le (h1.trans hdim.symm))
  have h2_fin0 : Module.finrank F (lowerCentralSeries ℒ 2) = 0 :=
    Nat.lt_one_iff.mp (lt_of_le_of_ne h2_fin_le h2_fin_ne)
  have h2_bot : lowerCentralSeries ℒ 2 = ⊥ :=
    Submodule.finrank_eq_zero.mp h2_fin0
  rw [lowerCentralSeries_succ, lowerCentralSeries_one, ← le_bot_iff, bracketIdeal_le_iff] at h2_bot
  intro z hz
  rw [mem_centerSubmodule_iff]
  intro x
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → a ∈ derivedSubmodule ℒ → b ∈ ℒ j → bracket ℒ a b = 0 := by
    intro i j a b ha haD hb
    rw [bracket_skew ha hb, (Submodule.mem_bot F).mp (h2_bot b a haD), smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ z, ← proj_zero_add_proj_one ℒ x]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 z) (isGradedSubmodule_derivedSubmodule ℒ 0 z hz) (proj_mem ℒ 0 x),
      hhom (proj_mem ℒ 0 z) (isGradedSubmodule_derivedSubmodule ℒ 0 z hz) (proj_mem ℒ 1 x),
      hhom (proj_mem ℒ 1 z) (isGradedSubmodule_derivedSubmodule ℒ 1 z hz) (proj_mem ℒ 0 x),
      hhom (proj_mem ℒ 1 z) (isGradedSubmodule_derivedSubmodule ℒ 1 z hz) (proj_mem ℒ 1 x)]
  simp

/-! ### Private graded isomorphism, product, dimension, and central-extension utilities -/

section Helpers

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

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

private noncomputable def isoOfGradedEquiv
    {F L₁ L₂ : Type*} [Field F] [AddCommGroup L₁] [Module F L₁] [AddCommGroup L₂] [Module F L₂]
    (ℒ₁ : ZMod 2 → Submodule F L₁) (ℒ₂ : ZMod 2 → Submodule F L₂)
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra F ℒ₁] [LieSuperalgebra F ℒ₂]
    (e₀ : ↥(ℒ₁ 0) ≃ₗ[F] ↥(ℒ₂ 0)) (e₁ : ↥(ℒ₁ 1) ≃ₗ[F] ↥(ℒ₂ 1))
    (hbr00 : ∀ x y : ↥(ℒ₁ 0),
      (e₀ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        simpa only [zero_add] using bracket_mem_grading x.2 y.2⟩ : L₂) =
      bracket ℒ₂ (e₀ x : L₂) (e₀ y : L₂))
    (hbr01 : ∀ (x : ↥(ℒ₁ 0)) (y : ↥(ℒ₁ 1)),
      (e₁ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        simpa only [zero_add] using bracket_mem_grading x.2 y.2⟩ : L₂) =
      bracket ℒ₂ (e₀ x : L₂) (e₁ y : L₂))
    (hbr10 : ∀ (x : ↥(ℒ₁ 1)) (y : ↥(ℒ₁ 0)),
      (e₁ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        simpa only [add_zero] using bracket_mem_grading x.2 y.2⟩ : L₂) =
      bracket ℒ₂ (e₁ x : L₂) (e₀ y : L₂))
    (hbr11 : ∀ x y : ↥(ℒ₁ 1),
      (e₀ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simpa only [h11] using bracket_mem_grading x.2 y.2⟩ : L₂) =
      bracket ℒ₂ (e₁ x : L₂) (e₁ y : L₂)) :
    LieSuperalgebra.Equiv F ℒ₁ ℒ₂ := by
  let p₁0 : L₁ →ₗ[F] ↥(ℒ₁ 0) := (proj ℒ₁ 0).codRestrict (ℒ₁ 0) (proj_mem ℒ₁ 0)
  let p₁1 : L₁ →ₗ[F] ↥(ℒ₁ 1) := (proj ℒ₁ 1).codRestrict (ℒ₁ 1) (proj_mem ℒ₁ 1)
  let p₂0 : L₂ →ₗ[F] ↥(ℒ₂ 0) := (proj ℒ₂ 0).codRestrict (ℒ₂ 0) (proj_mem ℒ₂ 0)
  let p₂1 : L₂ →ₗ[F] ↥(ℒ₂ 1) := (proj ℒ₂ 1).codRestrict (ℒ₂ 1) (proj_mem ℒ₂ 1)
  let φ : L₁ →ₗ[F] L₂ :=
    (ℒ₂ 0).subtype.comp (e₀.toLinearMap.comp p₁0) +
      (ℒ₂ 1).subtype.comp (e₁.toLinearMap.comp p₁1)
  let ψ : L₂ →ₗ[F] L₁ :=
    (ℒ₁ 0).subtype.comp (e₀.symm.toLinearMap.comp p₂0) +
      (ℒ₁ 1).subtype.comp (e₁.symm.toLinearMap.comp p₂1)
  have hφ0 : ∀ x : ↥(ℒ₁ 0), φ (x : L₁) = (e₀ x : L₂) := fun x ↦ by
    have h0 : p₁0 (x : L₁) = x := Subtype.ext (proj_of_mem_same ℒ₁ x.2)
    have h1 : p₁1 (x : L₁) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₁ x.2 (by decide : (0 : ZMod 2) ≠ 1))
    dsimp only [φ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, add_zero]
  have hφ1 : ∀ y : ↥(ℒ₁ 1), φ (y : L₁) = (e₁ y : L₂) := fun y ↦ by
    have h0 : p₁0 (y : L₁) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₁ y.2 (by decide : (1 : ZMod 2) ≠ 0))
    have h1 : p₁1 (y : L₁) = y := Subtype.ext (proj_of_mem_same ℒ₁ y.2)
    dsimp only [φ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, zero_add]
  have hψ0 : ∀ x : ↥(ℒ₂ 0), ψ (x : L₂) = (e₀.symm x : L₁) := fun x ↦ by
    have h0 : p₂0 (x : L₂) = x := Subtype.ext (proj_of_mem_same ℒ₂ x.2)
    have h1 : p₂1 (x : L₂) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₂ x.2 (by decide : (0 : ZMod 2) ≠ 1))
    dsimp only [ψ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, add_zero]
  have hψ1 : ∀ y : ↥(ℒ₂ 1), ψ (y : L₂) = (e₁.symm y : L₁) := fun y ↦ by
    have h0 : p₂0 (y : L₂) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₂ y.2 (by decide : (1 : ZMod 2) ≠ 0))
    have h1 : p₂1 (y : L₂) = y := Subtype.ext (proj_of_mem_same ℒ₂ y.2)
    dsimp only [ψ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, zero_add]
  refine
    { toLinearEquiv :=
        { toFun := φ
          invFun := ψ
          map_add' := φ.map_add
          map_smul' := φ.map_smul
          left_inv := fun x ↦ by
            rw [← proj_zero_add_proj_one ℒ₁ x, map_add, map_add]
            exact congrArg₂ (· + ·)
              (by rw [hφ0 ⟨proj ℒ₁ 0 x, proj_mem ℒ₁ 0 x⟩, hψ0 (e₀ _), e₀.symm_apply_apply])
              (by rw [hφ1 ⟨proj ℒ₁ 1 x, proj_mem ℒ₁ 1 x⟩, hψ1 (e₁ _), e₁.symm_apply_apply])
          right_inv := fun y ↦ by
            rw [← proj_zero_add_proj_one ℒ₂ y, map_add, map_add]
            exact congrArg₂ (· + ·)
              (by rw [hψ0 ⟨proj ℒ₂ 0 y, proj_mem ℒ₂ 0 y⟩, hφ0 (e₀.symm _), e₀.apply_symm_apply])
              (by rw [hψ1 ⟨proj ℒ₂ 1 y, proj_mem ℒ₂ 1 y⟩, hφ1 (e₁.symm _), e₁.apply_symm_apply]) }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i x hx ↦ by
        rw [add_zero]
        change φ x ∈ ℒ₂ i
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [hφ0 ⟨x, hx⟩]; exact (e₀ ⟨x, hx⟩).2
        · rw [hφ1 ⟨x, hx⟩]; exact (e₁ ⟨x, hx⟩).2
      map_bracket' := fun x y ↦ by
        have hhom : ∀ {i j : ZMod 2} {a b : L₁}, a ∈ ℒ₁ i → b ∈ ℒ₁ j →
            φ (bracket ℒ₁ a b) = bracket ℒ₂ (φ a) (φ b) := by
          intro i j a b ha hb
          rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one j with rfl | rfl
          · rw [hφ0 ⟨a, ha⟩, hφ0 ⟨b, hb⟩, ← hbr00 ⟨a, ha⟩ ⟨b, hb⟩]
            exact hφ0 ⟨bracket ℒ₁ a b, by simpa only [zero_add] using bracket_mem_grading ha hb⟩
          · rw [hφ0 ⟨a, ha⟩, hφ1 ⟨b, hb⟩, ← hbr01 ⟨a, ha⟩ ⟨b, hb⟩]
            exact hφ1 ⟨bracket ℒ₁ a b, by simpa only [zero_add] using bracket_mem_grading ha hb⟩
          · rw [hφ1 ⟨a, ha⟩, hφ0 ⟨b, hb⟩, ← hbr10 ⟨a, ha⟩ ⟨b, hb⟩]
            exact hφ1 ⟨bracket ℒ₁ a b, by simpa only [add_zero] using bracket_mem_grading ha hb⟩
          · rw [hφ1 ⟨a, ha⟩, hφ1 ⟨b, hb⟩, ← hbr11 ⟨a, ha⟩ ⟨b, hb⟩]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            exact hφ0 ⟨bracket ℒ₁ a b, by simpa only [h11] using bracket_mem_grading ha hb⟩
        rw [← proj_zero_add_proj_one ℒ₁ x, ← proj_zero_add_proj_one ℒ₁ y]
        simp only [map_add, LinearMap.add_apply]
        rw [hhom (proj_mem ℒ₁ 0 x) (proj_mem ℒ₁ 0 y),
            hhom (proj_mem ℒ₁ 0 x) (proj_mem ℒ₁ 1 y),
            hhom (proj_mem ℒ₁ 1 x) (proj_mem ℒ₁ 0 y),
            hhom (proj_mem ℒ₁ 1 x) (proj_mem ℒ₁ 1 y)] }

private def prodIsoCongr
    {R H₁ H₂ A₁ A₂ : Type*} [CommRing R]
    [AddCommGroup H₁] [Module R H₁] [AddCommGroup H₂] [Module R H₂]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    {ℋ₁ : ZMod 2 → Submodule R H₁} {ℋ₂ : ZMod 2 → Submodule R H₂}
    {𝒜₁ : ZMod 2 → Submodule R A₁} {𝒜₂ : ZMod 2 → Submodule R A₂}
    [DirectSum.Decomposition ℋ₁] [DirectSum.Decomposition ℋ₂]
    [DirectSum.Decomposition 𝒜₁] [DirectSum.Decomposition 𝒜₂]
    [LieSuperalgebra R ℋ₁] [LieSuperalgebra R ℋ₂]
    [LieSuperalgebra R 𝒜₁] [LieSuperalgebra R 𝒜₂]
    (eH : LieSuperalgebra.Equiv R ℋ₁ ℋ₂) (eA : LieSuperalgebra.Equiv R 𝒜₁ 𝒜₂) :
    let _ := decompositionDirectProdGrading ℋ₁ 𝒜₁
    let _ := prod ℋ₁ 𝒜₁
    let _ := decompositionDirectProdGrading ℋ₂ 𝒜₂
    let _ := prod ℋ₂ 𝒜₂
    LieSuperalgebra.Equiv R (directProdGrading ℋ₁ 𝒜₁) (directProdGrading ℋ₂ 𝒜₂) :=
  let _ := decompositionDirectProdGrading ℋ₁ 𝒜₁
  let _ := prod ℋ₁ 𝒜₁
  let _ := decompositionDirectProdGrading ℋ₂ 𝒜₂
  let _ := prod ℋ₂ 𝒜₂
  { toLinearEquiv := eH.toLinearEquiv.prodCongr eA.toLinearEquiv
    map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
      rw [add_zero, mem_directProdGrading_iff]
      rw [mem_directProdGrading_iff] at hx
      exact ⟨eH.map_mem hx.1, eA.map_mem hx.2⟩
    map_bracket' := fun x y ↦ by
      rw [prod_bracket_apply, prod_bracket_apply]
      exact Prod.ext (eH.map_bracket x.1 y.1) (eA.map_bracket x.2 y.2) }

private def abelianGradingZeroEquiv (F : Type*) [Field F] (a b : ℕ) :
    ↥(abelianGrading F a b 0) ≃ₗ[F] (Fin a → F) where
  toFun x := x.1.1
  invFun u := ⟨(u, 0), by rw [abelianGrading_def, mem_prodGrading_zero_iff]⟩
  left_inv x := Subtype.ext (Prod.ext rfl (by
    have hx : x.1 ∈ Superalgebra.prodGrading F (Fin a → F) (Fin b → F) 0 := by
      rw [← abelianGrading_def F a b]; exact x.2
    rw [mem_prodGrading_zero_iff] at hx
    exact hx.symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def abelianGradingOneEquiv (F : Type*) [Field F] (a b : ℕ) :
    ↥(abelianGrading F a b 1) ≃ₗ[F] (Fin b → F) where
  toFun x := x.1.2
  invFun v := ⟨(0, v), by rw [abelianGrading_def, mem_prodGrading_one_iff]⟩
  left_inv x := Subtype.ext (Prod.ext (by
    have hx : x.1 ∈ Superalgebra.prodGrading F (Fin a → F) (Fin b → F) 1 := by
      rw [← abelianGrading_def F a b]; exact x.2
    rw [mem_prodGrading_one_iff] at hx
    exact hx.symm) rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def isoAbelianModelOfFinrankEq
    {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (𝒜 : ZMod 2 → Submodule F A) [DirectSum.Decomposition 𝒜] [LieSuperalgebra F 𝒜]
    (hab : IsAbelian 𝒜) {a b : ℕ}
    (ha : Module.finrank F ↥(𝒜 0) = a) (hb : Module.finrank F ↥(𝒜 1) = b) :
    let _ := abelianModel F a b
    LieSuperalgebra.Equiv F 𝒜 (abelianGrading F a b) := by
  let _ := abelianModel F a b
  let e₀ : ↥(𝒜 0) ≃ₗ[F] ↥(abelianGrading F a b 0) :=
    (Module.finBasisOfFinrankEq F ↥(𝒜 0) ha).equivFun.trans (abelianGradingZeroEquiv F a b).symm
  let e₁ : ↥(𝒜 1) ≃ₗ[F] ↥(abelianGrading F a b 1) :=
    (Module.finBasisOfFinrankEq F ↥(𝒜 1) hb).equivFun.trans (abelianGradingOneEquiv F a b).symm
  refine isoOfGradedEquiv 𝒜 (abelianGrading F a b) e₀ e₁ ?_ ?_ ?_ ?_
  · intro x y; have h0 := (isAbelian_iff 𝒜).mp hab x y; rw [abelianModel_bracket_apply]; simp [h0]
  · intro x y; have h0 := (isAbelian_iff 𝒜).mp hab x y; rw [abelianModel_bracket_apply]; simp [h0]
  · intro x y; have h0 := (isAbelian_iff 𝒜).mp hab x y; rw [abelianModel_bracket_apply]; simp [h0]
  · intro x y; have h0 := (isAbelian_iff 𝒜).mp hab x y; rw [abelianModel_bracket_apply]; simp [h0]

private def directProdGradingComponentEquiv
    {R H A : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup A] [Module R A]
    (ℋ : ZMod 2 → Submodule R H) (𝒜 : ZMod 2 → Submodule R A) (i : ZMod 2) :
    ↥(directProdGrading ℋ 𝒜 i) ≃ₗ[R] ↥(ℋ i) × ↥(𝒜 i) where
  toFun x := (⟨x.1.1, ((mem_directProdGrading_iff).mp x.2).1⟩,
    ⟨x.1.2, ((mem_directProdGrading_iff).mp x.2).2⟩)
  invFun p := ⟨(p.1.1, p.2.1), (mem_directProdGrading_iff).mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_directProdGrading
    {F H A : Type*} [Field F] [AddCommGroup H] [Module F H] [FiniteDimensional F H]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (ℋ : ZMod 2 → Submodule F H) (𝒜 : ZMod 2 → Submodule F A) (i : ZMod 2) :
    Module.finrank F ↥(directProdGrading ℋ 𝒜 i) =
      Module.finrank F ↥(ℋ i) + Module.finrank F ↥(𝒜 i) := by
  rw [(directProdGradingComponentEquiv ℋ 𝒜 i).finrank_eq, Module.finrank_prod]

private def isoGradingComponentEquiv
    {F L₁ L₂ : Type*} [Field F] [AddCommGroup L₁] [Module F L₁] [AddCommGroup L₂] [Module F L₂]
    {ℒ₁ : ZMod 2 → Submodule F L₁} {ℒ₂ : ZMod 2 → Submodule F L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra F ℒ₁] [LieSuperalgebra F ℒ₂]
    (e : LieSuperalgebra.Equiv F ℒ₁ ℒ₂) (i : ZMod 2) :
    ↥(ℒ₁ i) ≃ₗ[F] ↥(ℒ₂ i) where
  toFun x := ⟨e x.1, e.map_mem x.2⟩
  invFun y := ⟨e.symm y.1, e.symm.map_mem y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)

private def subGradingEquivInf {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℳ : ZMod 2 → Submodule F L) (S : Submodule F L) (i : ZMod 2) :
    ↥(subGrading ℳ S i) ≃ₗ[F] ↥(ℳ i ⊓ S) where
  toFun x := ⟨(x : L), x.2, x.1.2⟩
  invFun y := ⟨⟨(y : L), y.2.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For a finite-dimensional graded submodule `S` of `(L, ℒ)`, the sum of the `F`-dimensions
of `ℒ 0 ⊓ S` and `ℒ 1 ⊓ S` equals `Module.finrank F S`. -/
theorem finrank_inf_zero_add_finrank_inf_one
    {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℳ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℳ]
    {S : Submodule F L} (hS : IsGradedSubmodule ℳ S) [FiniteDimensional F S] :
    Module.finrank F ↥(ℳ 0 ⊓ S) + Module.finrank F ↥(ℳ 1 ⊓ S) = Module.finrank F S := by
  let _ := decompositionSubGrading ℳ hS
  have hcompl := Superalgebra.isCompl (subGrading ℳ S)
  have hprod :=
    (Submodule.prodEquivOfIsCompl (subGrading ℳ S 0) (subGrading ℳ S 1) hcompl).finrank_eq
  rw [Module.finrank_prod, (subGradingEquivInf ℳ S 0).finrank_eq,
    (subGradingEquivInf ℳ S 1).finrank_eq] at hprod
  exact hprod

end Helpers

/-! ### Rank-one decomposition into Heisenberg × Abelian and normal forms -/

section RankOneDecomposition

/-- Every finite-dimensional class-two nilpotent Lie superalgebra `(L, ℒ)` over a field `F` with
`1`-dimensional derived subalgebra decomposes as a direct product `H × A` of a Heisenberg Lie
superalgebra `(H, ℋ)` and an abelian Lie superalgebra `(A, 𝒜)` preserving homogeneous dimensions
and derived parity dimensions. -/
theorem exists_iso_heisenberg_prod_abelian_of_finrank_derived_eq_one
    {F : Type*} {L : Type u} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hcl2 : IsNilpotentOfClassTwo ℒ)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 1) :
    ∃ (H A : Type u) (_ : AddCommGroup H) (_ : Module F H)
      (_ : AddCommGroup A) (_ : Module F A)
      (ℋ : ZMod 2 → Submodule F H) (𝒜 : ZMod 2 → Submodule F A)
      (_ : DirectSum.Decomposition ℋ) (_ : LieSuperalgebra F ℋ)
      (_ : DirectSum.Decomposition 𝒜) (_ : LieSuperalgebra F 𝒜)
      (_ :
        let _ := decompositionDirectProdGrading ℋ 𝒜
        let _ := prod ℋ 𝒜
        LieSuperalgebra.Equiv F ℒ (directProdGrading ℋ 𝒜)),
      IsHeisenberg ℋ ∧
      IsAbelian 𝒜 ∧
      FiniteDimensional F H ∧
      FiniteDimensional F A ∧
      Module.finrank F ↥(ℒ 0) = Module.finrank F ↥(ℋ 0) + Module.finrank F ↥(𝒜 0) ∧
      Module.finrank F ↥(ℒ 1) = Module.finrank F ↥(ℋ 1) + Module.finrank F ↥(𝒜 1) ∧
      Module.finrank F ↥(ℒ 0 ⊓ derivedSubmodule ℒ) =
        Module.finrank F ↥(ℋ 0 ⊓ centerSubmodule ℋ) ∧
      Module.finrank F ↥(ℒ 1 ⊓ derivedSubmodule ℒ) =
        Module.finrank F ↥(ℋ 1 ⊓ centerSubmodule ℋ) := by
  let D := derivedSubmodule ℒ
  let Z := centerSubmodule ℒ
  have hcl2' := (isNilpotentOfClassTwo_iff ℒ).mp hcl2
  have hDZ : D ≤ Z := hcl2'.2
  let D₀ : Submodule F ↥(ℒ 0) := D.comap (ℒ 0).subtype
  let D₁ : Submodule F ↥(ℒ 1) := D.comap (ℒ 1).subtype
  let Z₀ : Submodule F ↥(ℒ 0) := Z.comap (ℒ 0).subtype
  let Z₁ : Submodule F ↥(ℒ 1) := Z.comap (ℒ 1).subtype
  obtain ⟨A₀, hA₀⟩ := Submodule.exists_isCompl (D₀.comap Z₀.subtype)
  obtain ⟨A₁, hA₁⟩ := Submodule.exists_isCompl (D₁.comap Z₁.subtype)
  let B₀ : Submodule F ↥(ℒ 0) := A₀.map Z₀.subtype
  let B₁ : Submodule F ↥(ℒ 1) := A₁.map Z₁.subtype
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl Z₀
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl Z₁
  have hDZ₀ : D₀ ≤ Z₀ := fun _ hx ↦ hDZ hx
  have hDZ₁ : D₁ ≤ Z₁ := fun _ hx ↦ hDZ hx
  have hZ₀_eq : D₀ ⊔ B₀ = Z₀ := by
    refine le_antisymm (sup_le hDZ₀ (Submodule.map_subtype_le Z₀ A₀)) fun z hz ↦ ?_
    rcases Submodule.mem_sup.mp (hA₀.sup_eq_top ▸ Submodule.mem_top : (⟨z, hz⟩ : ↥Z₀) ∈ _) with
      ⟨d, hd, a, ha, hda⟩
    exact Submodule.mem_sup.mpr ⟨d.1, hd, a.1, ⟨a, ha, rfl⟩, congrArg Subtype.val hda⟩
  have hZ₁_eq : D₁ ⊔ B₁ = Z₁ := by
    refine le_antisymm (sup_le hDZ₁ (Submodule.map_subtype_le Z₁ A₁)) fun z hz ↦ ?_
    rcases Submodule.mem_sup.mp (hA₁.sup_eq_top ▸ Submodule.mem_top : (⟨z, hz⟩ : ↥Z₁) ∈ _) with
      ⟨d, hd, a, ha, hda⟩
    exact Submodule.mem_sup.mpr ⟨d.1, hd, a.1, ⟨a, ha, rfl⟩, congrArg Subtype.val hda⟩
  have hDB₀ : Disjoint D₀ B₀ := disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxD, a, haA, hax⟩ ↦ by
    have haD : Z₀.subtype a ∈ D₀ := by rw [hax]; exact hxD
    have ha_mem : a ∈ Submodule.comap Z₀.subtype D₀ ⊓ A₀ := ⟨haD, haA⟩
    rw [hA₀.inf_eq_bot, Submodule.mem_bot] at ha_mem
    rw [← hax, ha_mem, map_zero]
    exact (Submodule.mem_bot F).mpr rfl)
  have hDB₁ : Disjoint D₁ B₁ := disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxD, a, haA, hax⟩ ↦ by
    have haD : Z₁.subtype a ∈ D₁ := by rw [hax]; exact hxD
    have ha_mem : a ∈ Submodule.comap Z₁.subtype D₁ ⊓ A₁ := ⟨haD, haA⟩
    rw [hA₁.inf_eq_bot, Submodule.mem_bot] at ha_mem
    rw [← hax, ha_mem, map_zero]
    exact (Submodule.mem_bot F).mpr rfl)
  let H_sub : Submodule F L :=
    (D₀ ⊔ W₀).map (ℒ 0).subtype ⊔ (D₁ ⊔ W₁).map (ℒ 1).subtype
  let A_sub : Submodule F L := B₀.map (ℒ 0).subtype ⊔ B₁.map (ℒ 1).subtype
  have hA_le_Z : A_sub ≤ Z := sup_le
    (by rintro _ ⟨b, ⟨a, _, rfl⟩, rfl⟩; exact a.2)
    (by rintro _ ⟨b, ⟨a, _, rfl⟩, rfl⟩; exact a.2)
  have hD_le_H : D ≤ H_sub := fun d hd ↦ by
    rw [← proj_zero_add_proj_one ℒ d]
    exact Submodule.add_mem_sup
      ⟨⟨proj ℒ 0 d, proj_mem ℒ 0 d⟩, Submodule.mem_sup_left
        (isGradedSubmodule_derivedSubmodule ℒ 0 d hd), rfl⟩
      ⟨⟨proj ℒ 1 d, proj_mem ℒ 1 d⟩, Submodule.mem_sup_left
        (isGradedSubmodule_derivedSubmodule ℒ 1 d hd), rfl⟩
  have hH_graded : IsGradedSubmodule ℒ H_sub := fun i x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, rfl⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [map_add, Submodule.coe_subtype,
        proj_of_mem_same ℒ u₀.2, proj_of_mem_ne ℒ u₁.2 (by decide : (1 : ZMod 2) ≠ 0), add_zero]
      exact Submodule.mem_sup_left ⟨u₀, hu₀, rfl⟩
    · simp only [map_add, Submodule.coe_subtype,
        proj_of_mem_ne ℒ u₀.2 (by decide : (0 : ZMod 2) ≠ 1), proj_of_mem_same ℒ u₁.2, zero_add]
      exact Submodule.mem_sup_right ⟨u₁, hu₁, rfl⟩
  have hA_graded : IsGradedSubmodule ℒ A_sub := fun i x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, rfl⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [map_add, Submodule.coe_subtype,
        proj_of_mem_same ℒ u₀.2, proj_of_mem_ne ℒ u₁.2 (by decide : (1 : ZMod 2) ≠ 0), add_zero]
      exact Submodule.mem_sup_left ⟨u₀, hu₀, rfl⟩
    · simp only [map_add, Submodule.coe_subtype,
        proj_of_mem_ne ℒ u₀.2 (by decide : (0 : ZMod 2) ≠ 1), proj_of_mem_same ℒ u₁.2, zero_add]
      exact Submodule.mem_sup_right ⟨u₁, hu₁, rfl⟩
  have hHA : IsCompl H_sub A_sub := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxH, hxA⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun l _ ↦ ?_)⟩
    · rcases Submodule.mem_sup.mp hxH with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, hux⟩
      rcases Submodule.mem_sup.mp hxA with ⟨_, ⟨v₀, hv₀, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, hvx⟩
      have heq0 : u₀ = v₀ := Subtype.ext <| by
        have hp := congrArg (proj ℒ 0) (hux.trans hvx.symm)
        simp only [map_add, Submodule.coe_subtype,
          proj_of_mem_same ℒ u₀.2, proj_of_mem_ne ℒ u₁.2 (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_same ℒ v₀.2, proj_of_mem_ne ℒ v₁.2 (by decide : (1 : ZMod 2) ≠ 0),
          add_zero] at hp
        exact hp
      have heq1 : u₁ = v₁ := Subtype.ext <| by
        have hp := congrArg (proj ℒ 1) (hux.trans hvx.symm)
        simp only [map_add, Submodule.coe_subtype,
          proj_of_mem_ne ℒ u₀.2 (by decide : (0 : ZMod 2) ≠ 1), proj_of_mem_same ℒ u₁.2,
          proj_of_mem_ne ℒ v₀.2 (by decide : (0 : ZMod 2) ≠ 1), proj_of_mem_same ℒ v₁.2,
          zero_add] at hp
        exact hp
      have hu₀0 : u₀ = 0 := by
        rcases Submodule.mem_sup.mp hu₀ with ⟨d, hd, w, hw, rfl⟩
        have hwZ : w ∈ Z₀ := by
          have hsum : d + w ∈ Z₀ := by rw [heq0]; exact hZ₀_eq ▸ Submodule.mem_sup_right hv₀
          simpa using Submodule.sub_mem Z₀ hsum (hDZ₀ hd)
        have hw_bot : w ∈ Z₀ ⊓ W₀ := ⟨hwZ, hw⟩
        rw [hW₀.inf_eq_bot, Submodule.mem_bot] at hw_bot
        rw [hw_bot, add_zero] at heq0 ⊢
        exact (Submodule.mem_bot _).mp (hDB₀.le_bot ⟨hd, heq0 ▸ hv₀⟩)
      have hu₁0 : u₁ = 0 := by
        rcases Submodule.mem_sup.mp hu₁ with ⟨d, hd, w, hw, rfl⟩
        have hwZ : w ∈ Z₁ := by
          have hsum : d + w ∈ Z₁ := by rw [heq1]; exact hZ₁_eq ▸ Submodule.mem_sup_right hv₁
          simpa using Submodule.sub_mem Z₁ hsum (hDZ₁ hd)
        have hw_bot : w ∈ Z₁ ⊓ W₁ := ⟨hwZ, hw⟩
        rw [hW₁.inf_eq_bot, Submodule.mem_bot] at hw_bot
        rw [hw_bot, add_zero] at heq1 ⊢
        exact (Submodule.mem_bot _).mp (hDB₁.le_bot ⟨hd, heq1 ▸ hv₁⟩)
      rw [← hux, hu₀0, hu₁0]; simp
    · have hl0 : (⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ : ↥(ℒ 0)) ∈ (D₀ ⊔ W₀) ⊔ B₀ := by
        rw [sup_right_comm, hZ₀_eq, hW₀.sup_eq_top]; exact Submodule.mem_top
      have hl1 : (⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩ : ↥(ℒ 1)) ∈ (D₁ ⊔ W₁) ⊔ B₁ := by
        rw [sup_right_comm, hZ₁_eq, hW₁.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hl0 with ⟨h₀, hh₀, a₀, ha₀, h0⟩
      rcases Submodule.mem_sup.mp hl1 with ⟨h₁, hh₁, a₁, ha₁, h1⟩
      have h0' : (h₀ : L) + (a₀ : L) = proj ℒ 0 l := congrArg Subtype.val h0
      have h1' : (h₁ : L) + (a₁ : L) = proj ℒ 1 l := congrArg Subtype.val h1
      rw [← proj_zero_add_proj_one ℒ l, ← h0', ← h1', add_add_add_comm]
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup (Submodule.mem_map_of_mem hh₀) (Submodule.mem_map_of_mem hh₁))
        (Submodule.add_mem_sup (Submodule.mem_map_of_mem ha₀) (Submodule.mem_map_of_mem ha₁))
  let ℋ := subGrading ℒ H_sub
  let 𝒜 := subGrading ℒ A_sub
  let _ := decompositionSubGrading ℒ hH_graded
  let _ := decompositionSubGrading ℒ hA_graded
  let _ := subalgebra ℒ hH_graded fun x _ y _ ↦ hD_le_H (bracket_mem_derivedSubmodule ℒ x y)
  let _ := subalgebra ℒ hA_graded fun x _ y hy ↦ by
    rw [bracket_eq_zero_of_mem_center_right ℒ x (hA_le_Z hy)]; exact zero_mem A_sub
  let _ := decompositionDirectProdGrading ℋ 𝒜
  let _ := prod ℋ 𝒜
  let linEquiv := (Submodule.prodEquivOfIsCompl H_sub A_sub hHA).symm
  let e : LieSuperalgebra.Equiv F ℒ (directProdGrading ℋ 𝒜) :=
    { toLinearEquiv := linEquiv
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i l hl ↦ by
        rw [add_zero, mem_directProdGrading_iff]
        have hsum : (linEquiv l).1.1 + (linEquiv l).2.1 = l :=
          (Submodule.prodEquivOfIsCompl H_sub A_sub hHA).apply_symm_apply l
        have hp_eq : proj ℒ (i + 1) (linEquiv l).1.1 + proj ℒ (i + 1) (linEquiv l).2.1 = 0 := by
          rw [← map_add, hsum]; exact proj_of_mem_ne ℒ hl (zmod2_ne_add_one i)
        have h0 : proj ℒ (i + 1) (linEquiv l).1.1 = 0 := by
          have hmem : proj ℒ (i + 1) (linEquiv l).1.1 ∈ H_sub ⊓ A_sub :=
            ⟨hH_graded _ _ (linEquiv l).1.2,
             eq_neg_of_add_eq_zero_left hp_eq ▸ neg_mem (hA_graded _ _ (linEquiv l).2.2)⟩
          rwa [hHA.inf_eq_bot, Submodule.mem_bot] at hmem
        have h1 : proj ℒ (i + 1) (linEquiv l).2.1 = 0 := by
          rw [h0, zero_add] at hp_eq; exact hp_eq
        have hbi : ∀ (u : L), proj ℒ (i + 1) u = 0 → u ∈ ℒ i := fun u hu ↦ by
          have hs := proj_zero_add_proj_one ℒ u
          rcases eq_zero_or_eq_one i with rfl | rfl
          · rw [zero_add] at hu; rw [hu, add_zero] at hs; rw [← hs]; exact proj_mem ℒ 0 u
          · rw [show (1 : ZMod 2) + 1 = 0 from by decide] at hu
            rw [hu, zero_add] at hs; rw [← hs]; exact proj_mem ℒ 1 u
        exact ⟨hbi _ h0, hbi _ h1⟩
      map_bracket' := fun x y ↦ by
        apply linEquiv.symm.injective
        change (linEquiv.symm (linEquiv (bracket ℒ x y))) =
          linEquiv.symm ((prod ℋ 𝒜).bracket (linEquiv x) (linEquiv y))
        rw [linEquiv.symm_apply_apply]
        have hx : (linEquiv x).1.1 + (linEquiv x).2.1 = x := linEquiv.symm_apply_apply x
        have hy : (linEquiv y).1.1 + (linEquiv y).2.1 = y := linEquiv.symm_apply_apply y
        rw [prod_bracket_apply]
        change bracket ℒ x y = (bracket ℋ (linEquiv x).1 (linEquiv y).1).1 +
          (bracket 𝒜 (linEquiv x).2 (linEquiv y).2).1
        rw [coe_subalgebra_bracket, coe_subalgebra_bracket,
          bracket_eq_zero_of_mem_center_right ℒ (linEquiv x).2.1 (hA_le_Z (linEquiv y).2.2),
          add_zero]
        conv_lhs => rw [← hx, ← hy]
        simp only [map_add, LinearMap.add_apply,
          bracket_eq_zero_of_mem_center_left ℒ (hA_le_Z (linEquiv x).2.2),
          bracket_eq_zero_of_mem_center_right ℒ _ (hA_le_Z (linEquiv y).2.2), add_zero] }
  have hab_A : IsAbelian 𝒜 := (isAbelian_iff 𝒜).mpr fun a₁ a₂ ↦ Subtype.ext <|
    bracket_eq_zero_of_mem_center_right ℒ a₁.1 (hA_le_Z a₂.2)
  have hD_map_eq : (derivedSubmodule ℋ).map H_sub.subtype = D := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨d, hd, rfl⟩
      rw [derivedSubmodule_def] at hd
      refine Submodule.span_induction ?_ (zero_mem _)
        (fun a b _ _ ha hb ↦ add_mem ha hb)
        (fun r a _ ha ↦ Submodule.smul_mem _ r ha) hd
      rintro _ ⟨h₁, h₂, rfl⟩
      exact bracket_mem_derivedSubmodule ℒ h₁.1 h₂.1
    · rw [derivedSubmodule_le_iff]
      intro x y
      rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : x ∈ H_sub ⊔ A_sub) with
        ⟨hx, hhx, ax, hax, rfl⟩
      rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : y ∈ H_sub ⊔ A_sub) with
        ⟨hy, hhy, ay, hay, rfl⟩
      refine ⟨bracket ℋ ⟨hx, hhx⟩ ⟨hy, hhy⟩, bracket_mem_derivedSubmodule ℋ _ _, ?_⟩
      change (bracket ℋ ⟨hx, hhx⟩ ⟨hy, hhy⟩).1 = bracket ℒ (hx + ax) (hy + ay)
      rw [coe_subalgebra_bracket]
      simp only [map_add, LinearMap.add_apply,
        bracket_eq_zero_of_mem_center_left ℒ (hA_le_Z hax),
        bracket_eq_zero_of_mem_center_right ℒ _ (hA_le_Z hay), add_zero]
  have hcen_eq_der_H : centerSubmodule ℋ = derivedSubmodule ℋ := by
    refine le_antisymm ?_ ?_
    · intro u huZ
      have huZL : u.1 ∈ Z := (mem_centerSubmodule_iff ℒ).mpr fun l ↦ by
        rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : l ∈ H_sub ⊔ A_sub) with
          ⟨h, hhH, a, haA, rfl⟩
        rw [map_add, bracket_eq_zero_of_mem_center_right ℒ u.1 (hA_le_Z haA), add_zero]
        exact congrArg Subtype.val ((mem_centerSubmodule_iff ℋ).mp huZ ⟨h, hhH⟩)
      have huD : u.1 ∈ D := by
        rcases Submodule.mem_sup.mp u.2 with ⟨_, ⟨v₀, hv₀, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, hvu⟩
        have hv₀Z : v₀ ∈ Z₀ := by
          have hmem : proj ℒ 0 (v₀.1 + v₁.1) ∈ Z :=
            isGradedSubmodule_centerSubmodule ℒ 0 _ (hvu ▸ huZL)
          rwa [map_add, proj_of_mem_same ℒ v₀.2, proj_of_mem_ne ℒ v₁.2 (by decide),
            add_zero] at hmem
        have hv₁Z : v₁ ∈ Z₁ := by
          have hmem : proj ℒ 1 (v₀.1 + v₁.1) ∈ Z :=
            isGradedSubmodule_centerSubmodule ℒ 1 _ (hvu ▸ huZL)
          rwa [map_add, proj_of_mem_ne ℒ v₀.2 (by decide), proj_of_mem_same ℒ v₁.2,
            zero_add] at hmem
        have hv₀D : v₀ ∈ D₀ := by
          rcases Submodule.mem_sup.mp hv₀ with ⟨d, hd, w, hw, rfl⟩
          have hw_bot : w ∈ Z₀ ⊓ W₀ := ⟨by simpa using Submodule.sub_mem Z₀ hv₀Z (hDZ₀ hd), hw⟩
          rw [hW₀.inf_eq_bot, Submodule.mem_bot] at hw_bot
          rwa [hw_bot, add_zero]
        have hv₁D : v₁ ∈ D₁ := by
          rcases Submodule.mem_sup.mp hv₁ with ⟨d, hd, w, hw, rfl⟩
          have hw_bot : w ∈ Z₁ ⊓ W₁ := ⟨by simpa using Submodule.sub_mem Z₁ hv₁Z (hDZ₁ hd), hw⟩
          rw [hW₁.inf_eq_bot, Submodule.mem_bot] at hw_bot
          rwa [hw_bot, add_zero]
        rw [← hvu]; exact add_mem hv₀D hv₁D
      rcases (hD_map_eq ▸ huD : u.1 ∈ (derivedSubmodule ℋ).map H_sub.subtype) with ⟨d, hd, hdu⟩
      rwa [← Subtype.ext hdu]
    · exact (derivedSubmodule_le_iff ℋ).mpr fun u v ↦ (mem_centerSubmodule_iff ℋ).mpr fun w ↦
        Subtype.ext ((mem_centerSubmodule_iff ℒ).mp
          (hDZ (bracket_mem_derivedSubmodule ℒ u.1 v.1)) w.1)
  have hfin_der_H : Module.finrank F (derivedSubmodule ℋ) = 1 := by
    have h1 := (Submodule.equivMapOfInjective H_sub.subtype
      (Submodule.injective_subtype H_sub) (derivedSubmodule ℋ)).finrank_eq
    rw [hD_map_eq, hdim] at h1
    exact h1
  have hHeis : IsHeisenberg ℋ :=
    (isHeisenberg_iff ℋ).mpr ⟨hcen_eq_der_H, by rw [hcen_eq_der_H, hfin_der_H]⟩
  have hfin_comp : ∀ i : ZMod 2,
      Module.finrank F ↥(ℒ i) = Module.finrank F ↥(ℋ i) + Module.finrank F ↥(𝒜 i) := fun i ↦ by
    rw [(isoGradingComponentEquiv e i).finrank_eq, finrank_directProdGrading]
  have hfin_der_comp : ∀ i : ZMod 2,
      Module.finrank F ↥(ℒ i ⊓ D) = Module.finrank F ↥(ℋ i ⊓ centerSubmodule ℋ) := fun i ↦ by
    rw [hcen_eq_der_H]
    let eqv : ↥(ℋ i ⊓ derivedSubmodule ℋ) ≃ₗ[F] ↥(ℒ i ⊓ D) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2.1, hD_map_eq ▸ ⟨x.1, x.2.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, hD_le_H y.2.2⟩, y.2.1, by
          have hyD : (y : L) ∈ (derivedSubmodule ℋ).map H_sub.subtype := by
            rw [hD_map_eq]; exact y.2.2
          rcases hyD with ⟨d, hd, hdy⟩
          have hd_eq : d = ⟨y.1, hD_le_H y.2.2⟩ := Subtype.ext hdy
          rwa [← hd_eq]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact eqv.finrank_eq.symm
  refine ⟨↥H_sub, ↥A_sub, inferInstance, inferInstance, inferInstance, inferInstance,
    ℋ, 𝒜, inferInstance, inferInstance, inferInstance, inferInstance, e,
    hHeis, hab_A, inferInstance, inferInstance,
    hfin_comp 0, hfin_comp 1, hfin_der_comp 0, hfin_der_comp 1⟩

/-- **Theorem `\label{th4.4,th5a}` (Even derived subalgebra, `r = 1, s = 0`)**: Over a
quadratically closed field `F` with `char F ≠ 2`, every finite-dimensional nilpotent Lie
superalgebra `(L, ℒ)` of superdimension `(k | l)` whose derived subalgebra is `1`-dimensional and
even decomposes as `H(m, n) × A(k - 2m - 1 | l - n)` for some `m, n : ℕ` with `1 ≤ m + n`. -/
theorem rank_one_nilpotent_iso_evenHeisenberg_prod_abelian
    {F : Type*} {L : Type u} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a)
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {k l : ℕ}
    (hnil : IsNilpotentLieSuperalgebra ℒ)
    (hk : Module.finrank F ↥(ℒ 0) = k)
    (hl : Module.finrank F ↥(ℒ 1) = l)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 1)
    (hr : Module.finrank F ↥(ℒ 0 ⊓ derivedSubmodule ℒ) = 1) :
    ∃ m n : ℕ, 1 ≤ m + n ∧ 2 * m + 1 ≤ k ∧ n ≤ l ∧
      Nonempty (
        let _ := evenHeisenbergModel F m n
        let _ := abelianModel F (k - 2 * m - 1) (l - n)
        let _ := decompositionDirectProdGrading
          (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
        let _ := prod (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
        LieSuperalgebra.Equiv F ℒ (directProdGrading
          (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n)))) := by
  have hcl2 := isNilpotentOfClassTwo_of_isNilpotent_finrank_derived_eq_one hnil hdim
  rcases exists_iso_heisenberg_prod_abelian_of_finrank_derived_eq_one hcl2 hdim with
    ⟨H, A, _, _, _, _, ℋ, 𝒜, _, _, _, _, e, hHeis, hab, _, _, hk_eq, hl_eq, hr_eq, _⟩
  let _ := decompositionDirectProdGrading ℋ 𝒜
  let _ := prod ℋ 𝒜
  have hHeisEven : IsEvenCenterHeisenberg ℋ :=
    (isEvenCenterHeisenberg_iff ℋ).mpr ⟨hHeis, hr_eq.symm.trans hr⟩
  rcases exists_iso_evenHeisenbergModel hsq ℋ hHeisEven with
    ⟨m, n, hmn, hH0, hH1, ⟨eH⟩⟩
  have h2m1 : 2 * m + 1 ≤ k := by omega
  have hnl : n ≤ l := by omega
  have ha_eq : Module.finrank F ↥(𝒜 0) = k - 2 * m - 1 := by omega
  have hb_eq : Module.finrank F ↥(𝒜 1) = l - n := by omega
  let _ := evenHeisenbergModel F m n
  let _ := abelianModel F (k - 2 * m - 1) (l - n)
  let _ := decompositionDirectProdGrading
    (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
  let _ := prod (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
  exact ⟨m, n, hmn, h2m1, hnl, ⟨e.trans (prodIsoCongr eH
    (isoAbelianModelOfFinrankEq 𝒜 hab ha_eq hb_eq))⟩⟩

/-- **Theorem `\label{th4.4,th5a}` (Odd derived subalgebra, `r = 0, s = 1`)**: Over any field `F`,
every finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` of superdimension `(k | l)` whose
derived subalgebra is `1`-dimensional and odd decomposes as `H_m × A(k - m | l - m - 1)` for some
`m : ℕ` with `1 ≤ m`. -/
theorem rank_one_nilpotent_iso_oddHeisenberg_prod_abelian
    {F : Type*} {L : Type u} [Field F]
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {k l : ℕ}
    (hnil : IsNilpotentLieSuperalgebra ℒ)
    (hk : Module.finrank F ↥(ℒ 0) = k)
    (hl : Module.finrank F ↥(ℒ 1) = l)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 1)
    (hs : Module.finrank F ↥(ℒ 1 ⊓ derivedSubmodule ℒ) = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ m + 1 ≤ l ∧
      Nonempty (
        let _ := oddHeisenbergModel F m
        let _ := abelianModel F (k - m) (l - m - 1)
        let _ := decompositionDirectProdGrading
          (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
        let _ := prod (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
        LieSuperalgebra.Equiv F ℒ (directProdGrading
          (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1)))) := by
  have hcl2 := isNilpotentOfClassTwo_of_isNilpotent_finrank_derived_eq_one hnil hdim
  rcases exists_iso_heisenberg_prod_abelian_of_finrank_derived_eq_one hcl2 hdim with
    ⟨H, A, _, _, _, _, ℋ, 𝒜, _, _, _, _, e, hHeis, hab, _, _, hk_eq, hl_eq, _, hs_eq⟩
  let _ := decompositionDirectProdGrading ℋ 𝒜
  let _ := prod ℋ 𝒜
  have hHeisOdd : IsOddCenterHeisenberg ℋ :=
    (isOddCenterHeisenberg_iff ℋ).mpr ⟨hHeis, hs_eq.symm.trans hs⟩
  rcases exists_iso_oddHeisenbergModel ℋ hHeisOdd with
    ⟨m, hm, hH0, hH1, ⟨eH⟩⟩
  have hmk : m ≤ k := by omega
  have hm1l : m + 1 ≤ l := by omega
  have ha_eq : Module.finrank F ↥(𝒜 0) = k - m := by omega
  have hb_eq : Module.finrank F ↥(𝒜 1) = l - m - 1 := by omega
  let _ := oddHeisenbergModel F m
  let _ := abelianModel F (k - m) (l - m - 1)
  let _ := decompositionDirectProdGrading
    (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
  let _ := prod (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
  exact ⟨m, hm, hmk, hm1l, ⟨e.trans (prodIsoCongr eH
    (isoAbelianModelOfFinrankEq 𝒜 hab ha_eq hb_eq))⟩⟩

end RankOneDecomposition

end Papers.arxiv_2303_15088
