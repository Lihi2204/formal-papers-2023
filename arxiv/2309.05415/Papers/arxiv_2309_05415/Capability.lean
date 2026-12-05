module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.CapabilityBasic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Central Extension Sequence and Theorem `tt` (`[15, Theorem 4.9]`)

This module develops functoriality `exteriorMap` / `schurMap` on `SuperExteriorSquare` and
`SchurMultiplier`, the central-extension transgression sequence `M(H) → M(L) → ker π ∩ H² → 0`,
explicit Schur covers (`exists_schurCover`) over fields with `2` invertible, and proves Theorem `tt`
(`[15, Theorem 4.9]`: `theorem_tt_general` and `theorem_tt`) on top of
`PaperLib.Algebra.LieSuperalgebra.HomQuotient`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `exteriorMap`, `schurMap`, `centralExtensionTransgression`, `centralExtensionSchurQuotEquiv`.
- `schurLiftMap`, `centralTransgression`, `schurQuotRangeEquiv`, `schurQuotRangeLieSuperEquiv`.
- `exists_schurCover`, `injective_schurLiftMap_of_le_epicenter`,
  `le_epicenter_of_injective_schurLiftMap`.
- `theorem_tt_general`, `schurQuot_finrank_relation`, `theorem_tt`, `schurDim_le_of_le_epicenter`.

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Theorem `tt` =
  `[15, Theorem 4.9]` (L152-160).

## Formalization notes
- None in this module.
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra
open scoped TensorProduct LieSuperalgebra

universe uR uL

private lemma zmod2_ne_zero_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_ne_one_zero : (1 : ZMod 2) ≠ 0 := by decide

/-! ### Functoriality on `SuperExteriorSquare` and Central-Extension Transgression -/

section ExteriorAndTransgression

section Functoriality
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
  {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
  [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]

/-- Functorial induced map `L₁ ∧ L₁ →ₗ[R] L₂ ∧ L₂` of a `LieSuperalgebra.Hom`. -/
noncomputable def exteriorMap (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    SuperExteriorSquare R ℒ₁ →ₗ[R] SuperExteriorSquare R ℒ₂ :=
  SuperExteriorSquare.lift ℒ₁
    (LinearMap.mk₂ R (fun x y ↦ superWedge ℒ₂ (f x) (f y))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp only [map_add])
      (fun _ _ _ ↦ by simp only [map_smul]))
    (fun {i j x y} hx hy ↦ by
      simp only [LinearMap.mk₂_apply]; exact superWedge_skew ℒ₂ (f.map_mem hx) (f.map_mem hy))
    (fun {x} hx ↦ by
      simp only [LinearMap.mk₂_apply]; exact superWedge_self_even ℒ₂ (f.map_mem hx))
    (fun {i j x y} w hx hy ↦ by
      simp only [LinearMap.mk₂_apply, f.map_bracket]
      exact superWedge_jacobi ℒ₂ (f w) (f.map_mem hx) (f.map_mem hy))

@[simp]
theorem exteriorMap_superWedge (f : ℒ₁ →ₗₛ[R] ℒ₂) (x y : L₁) :
    exteriorMap f (superWedge ℒ₁ x y) = superWedge ℒ₂ (f x) (f y) := by
  dsimp only [exteriorMap]
  rw [SuperExteriorSquare.lift_superWedge, LinearMap.mk₂_apply]

/-- Naturality of `exteriorKappa` with respect to `exteriorMap`. -/
@[simp]
theorem exteriorKappa_exteriorMap [Invertible (2 : R)] (f : ℒ₁ →ₗₛ[R] ℒ₂)
    (u : SuperExteriorSquare R ℒ₁) :
    exteriorKappa ℒ₂ (exteriorMap f u) = f (exteriorKappa ℒ₁ u) :=
  LinearMap.congr_fun
    (SuperExteriorSquare.ext (f := (exteriorKappa ℒ₂).comp (exteriorMap f))
      (g := f.toLinearMap.comp (exteriorKappa ℒ₁)) fun x y ↦ by
        simp only [LinearMap.comp_apply, exteriorMap_superWedge, exteriorKappa_superWedge,
          LieSuperalgebra.Hom.toLinearMap_apply, f.map_bracket])
    u

/-- `exteriorMap f` preserves the `ZMod 2`-grading on `SuperExteriorSquare`. -/
theorem exteriorMap_mem_grading (f : ℒ₁ →ₗₛ[R] ℒ₂) {k : ZMod 2}
    {u : SuperExteriorSquare R ℒ₁} (hu : u ∈ superExteriorGrading ℒ₁ k) :
    exteriorMap f u ∈ superExteriorGrading ℒ₂ k := by
  rw [superExteriorGrading_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, j, x, y, hx, hy, rfl, rfl⟩ := h
    rw [exteriorMap_superWedge]; exact superWedge_mem_grading ℒ₂ (f.map_mem hx) (f.map_mem hy)
  | zero => simp [zero_mem]
  | add _ _ _ _ ha hb => rw [LinearMap.map_add]; exact add_mem ha hb
  | smul r _ _ ha => rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r ha

/-- Functorial induced map `M(L₁) →ₗ[R] M(L₂)` on Schur multipliers. -/
noncomputable def schurMap [Invertible (2 : R)] (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    ↥(SchurMultiplier R ℒ₁) →ₗ[R] ↥(SchurMultiplier R ℒ₂) :=
  ((exteriorMap f).comp (SchurMultiplier R ℒ₁).subtype).codRestrict (SchurMultiplier R ℒ₂)
    fun ⟨u, hu⟩ ↦ by
      rw [mem_schurMultiplier_iff] at hu ⊢
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, exteriorKappa_exteriorMap, hu,
        map_zero]

@[simp]
theorem coe_schurMap_apply [Invertible (2 : R)] (f : ℒ₁ →ₗₛ[R] ℒ₂)
    (u : ↥(SchurMultiplier R ℒ₁)) :
    ((schurMap f u : ↥(SchurMultiplier R ℒ₂)) : SuperExteriorSquare R ℒ₂) =
      exteriorMap f (u : SuperExteriorSquare R ℒ₁) := by rfl

/-- `schurMap f` promoted to a `LieSuperalgebra.Hom` between abelian Schur multipliers. -/
noncomputable def schurMapHom [Invertible (2 : R)] (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    let _ := decompositionSchurMultiplier ℒ₁; let _ := schurMultiplierLieSuperalgebra ℒ₁
    let _ := decompositionSchurMultiplier ℒ₂; let _ := schurMultiplierLieSuperalgebra ℒ₂
    schurMultiplierGrading R ℒ₁ →ₗₛ[R] schurMultiplierGrading R ℒ₂ :=
  let _ := decompositionSchurMultiplier ℒ₁; let _ := schurMultiplierLieSuperalgebra ℒ₁
  let _ := decompositionSchurMultiplier ℒ₂; let _ := schurMultiplierLieSuperalgebra ℒ₂
  { toLinearMap := schurMap f
    map_mem' := fun _ x hx ↦ by
      rw [schurMultiplierGrading_def, mem_subGrading_iff] at hx ⊢
      change ((schurMap f x : ↥(SchurMultiplier R ℒ₂)) : SuperExteriorSquare R ℒ₂) ∈
        superExteriorGrading ℒ₂ _
      rw [coe_schurMap_apply]
      exact exteriorMap_mem_grading f hx
    map_bracket' := fun _ _ ↦ by simp }

@[simp]
theorem schurMapHom_apply [Invertible (2 : R)] (f : ℒ₁ →ₗₛ[R] ℒ₂)
    (u : ↥(SchurMultiplier R ℒ₁)) :
    let _ := decompositionSchurMultiplier ℒ₁; let _ := schurMultiplierLieSuperalgebra ℒ₁
    let _ := decompositionSchurMultiplier ℒ₂; let _ := schurMultiplierLieSuperalgebra ℒ₂
    (schurMapHom f u : ↥(SchurMultiplier R ℒ₂)) = schurMap f u := by rfl

end Functoriality

section KappaRange
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

theorem exteriorKappa_mem_derivedSubmodule [Invertible (2 : R)] (u : SuperExteriorSquare R ℒ) :
    exteriorKappa ℒ u ∈ derivedSubmodule ℒ := by
  obtain ⟨t, rfl⟩ := (superWedgeRel ℒ).mkQ_surjective u
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [← superWedge_apply, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule ℒ x y
  | add a b ha hb => rw [LinearMap.map_add, LinearMap.map_add]; exact add_mem ha hb

theorem exteriorKappa_mem_grading [Invertible (2 : R)] {k : ZMod 2}
    {u : SuperExteriorSquare R ℒ} (hu : u ∈ superExteriorGrading ℒ k) :
    exteriorKappa ℒ u ∈ ℒ k := by
  rw [superExteriorGrading_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, j, x, y, hx, hy, rfl, rfl⟩ := h
    rw [exteriorKappa_superWedge]; exact bracket_mem_grading hx hy
  | zero => simp [zero_mem]
  | add _ _ _ _ ha hb => rw [LinearMap.map_add]; exact add_mem ha hb
  | smul r _ _ ha => rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r ha

theorem range_exteriorKappa [Invertible (2 : R)] :
    LinearMap.range (exteriorKappa ℒ) = derivedSubmodule ℒ :=
  le_antisymm (fun _ ⟨u, hu⟩ ↦ hu ▸ exteriorKappa_mem_derivedSubmodule ℒ u)
    ((derivedSubmodule_le_iff ℒ).mpr fun x y ↦
      ⟨superWedge ℒ x y, exteriorKappa_superWedge ℒ x y⟩)

end KappaRange

section Transgression
variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup L] [Module R L] {ℋ : ZMod 2 → Submodule R H} {ℒ : ZMod 2 → Submodule R L}
  [DirectSum.Decomposition ℋ] [DirectSum.Decomposition ℒ]
  [LieSuperalgebra R ℋ] [LieSuperalgebra R ℒ]

/-- For a surjective `LieSuperalgebra.Hom` `π : H → L`, `exteriorMap π : H ∧ H → L ∧ L` is
surjective. -/
theorem exteriorMap_surjective {π : ℋ →ₗₛ[R] ℒ} (hsurj : Function.Surjective π) :
    Function.Surjective (exteriorMap π) := by
  intro v
  obtain ⟨t, rfl⟩ := (superWedgeRel ℒ).mkQ_surjective v
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
    exact ⟨superWedge ℋ x y, by rw [exteriorMap_superWedge, superWedge_apply]⟩
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂
    exact ⟨u₁ + u₂, by rw [LinearMap.map_add, hu₁, hu₂, LinearMap.map_add]⟩

/-- Kernel of `exteriorMap π` for a surjective `LieSuperalgebra.Hom` `π : H → L`. -/
theorem ker_exteriorMap_eq_span {π : ℋ →ₗₛ[R] ℒ} (hsurj : Function.Surjective π) :
    LinearMap.ker (exteriorMap π) =
      Submodule.span R {u | ∃ x : H, ∃ z ∈ LinearMap.ker π.toLinearMap,
        superWedge ℋ x z = u} := by
  let K := Submodule.span R {u | ∃ x : H, ∃ z ∈ LinearMap.ker π.toLinearMap,
    superWedge ℋ x z = u}
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨x, z, hz, hx⟩ ↦ hx ▸ by
    rw [SetLike.mem_coe, LinearMap.mem_ker, exteriorMap_superWedge]
    change superWedge ℒ (π.toLinearMap x) (π.toLinearMap z) = 0
    rw [LinearMap.mem_ker.mp hz, LinearMap.map_zero])
  have hmem_left : ∀ z ∈ LinearMap.ker π.toLinearMap, ∀ y : H, superWedge ℋ z y ∈ K := by
    intro z hz y
    have hker := π.isGradedIdeal_kerSubmodule
    have hterm : ∀ {i j : ZMod 2} {a b : H}, a ∈ ℋ i → b ∈ ℋ j →
        a ∈ LinearMap.ker π.toLinearMap → superWedge ℋ a b ∈ K := fun {i j a b} ha hb haK ↦ by
      rw [superWedge_skew ℋ ha hb]
      have hm : superWedge ℋ b a ∈ K := Submodule.subset_span ⟨b, a, haK, rfl⟩
      have hneg1 : ∀ t : SuperExteriorSquare R ℋ, (-1 : ℤˣ) • t = -t := fun t ↦ by simp
      rcases Int.units_eq_one_or (koszulSign i j) with c | c
      · rw [c, one_smul]; exact neg_mem hm
      · rw [c, hneg1, neg_neg]; exact hm
    rw [← proj_zero_add_proj_one ℋ z, ← proj_zero_add_proj_one ℋ y]
    simp only [LinearMap.map_add, LinearMap.add_apply]
    exact add_mem
      (add_mem (hterm (proj_mem ℋ 0 z) (proj_mem ℋ 0 y) (hker.isGradedSubmodule 0 z hz))
        (hterm (proj_mem ℋ 1 z) (proj_mem ℋ 0 y) (hker.isGradedSubmodule 1 z hz)))
      (add_mem (hterm (proj_mem ℋ 0 z) (proj_mem ℋ 1 y) (hker.isGradedSubmodule 0 z hz))
        (hterm (proj_mem ℋ 1 z) (proj_mem ℋ 1 y) (hker.isGradedSubmodule 1 z hz)))
  let I := LinearMap.ker π.toLinearMap
  let φ0 : H →ₗ[R] H →ₗ[R] (SuperExteriorSquare R ℋ ⧸ K) :=
    LinearMap.mk₂ R (fun x y ↦ K.mkQ (superWedge ℋ x y))
      (fun _ _ _ ↦ by simp only [LinearMap.map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [LinearMap.map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp only [LinearMap.map_add])
      (fun _ _ _ ↦ by simp only [LinearMap.map_smul])
  let φ1 : H →ₗ[R] (H ⧸ I) →ₗ[R] (SuperExteriorSquare R ℋ ⧸ K) :=
    { toFun := fun x ↦ I.liftQ (φ0 x) fun y hy ↦ by
        rw [LinearMap.mem_ker]
        exact (Submodule.mkQ_apply _ _).trans
          ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x, y, hy, rfl⟩))
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I q
        change K.mkQ (superWedge ℋ (x₁ + x₂) y) =
          K.mkQ (superWedge ℋ x₁ y) + K.mkQ (superWedge ℋ x₂ y)
        rw [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I q
        change K.mkQ (superWedge ℋ (r • x) y) = r • K.mkQ (superWedge ℋ x y)
        rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul] }
  let φ2 := I.liftQ φ1 fun x hx ↦ LinearMap.ext fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I q
    exact (Submodule.mkQ_apply _ _).trans ((Submodule.Quotient.mk_eq_zero _).mpr (hmem_left x hx y))
  let e := π.toLinearMap.quotKerEquivOfSurjective hsurj
  let ψ := ((LinearMap.llcomp R L (H ⧸ I) _).flip e.symm.toLinearMap).comp
    (φ2.comp e.symm.toLinearMap)
  have hψ_eval : ∀ x y : H, ψ (π x) (π y) = K.mkQ (superWedge ℋ x y) := fun x y ↦ by
    have he_symm : ∀ w : H, e.symm (π w) = I.mkQ w := fun w ↦
      e.injective (by rw [e.apply_symm_apply]; rfl)
    change φ2 (e.symm (π x)) (e.symm (π y)) = K.mkQ (superWedge ℋ x y)
    rw [he_symm, he_symm]; rfl
  let liftK := SuperExteriorSquare.lift ℒ ψ
    (fun {i j a b} ha hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Hom.exists_mem_preimage hsurj ha
      obtain ⟨y, hy, rfl⟩ := Hom.exists_mem_preimage hsurj hb
      rw [hψ_eval, hψ_eval, superWedge_skew ℋ hx hy, LinearMap.map_neg]
      rcases Int.units_eq_one_or (koszulSign i j) with c | c <;> simp [c])
    (fun {a} ha ↦ by
      obtain ⟨x, hx, rfl⟩ := Hom.exists_mem_preimage hsurj ha
      rw [hψ_eval, superWedge_self_even ℋ hx, LinearMap.map_zero])
    (fun {i j a b} c ha hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Hom.exists_mem_preimage hsurj ha
      obtain ⟨y, hy, rfl⟩ := Hom.exists_mem_preimage hsurj hb
      obtain ⟨w, rfl⟩ := hsurj c
      rw [← π.map_bracket, ← π.map_bracket, ← π.map_bracket, hψ_eval, hψ_eval, hψ_eval,
        superWedge_jacobi ℋ w hx hy, LinearMap.map_sub]
      rcases Int.units_eq_one_or (koszulSign i j) with s | s <;> simp [s])
  have hleft : liftK.comp (exteriorMap π) = K.mkQ := SuperExteriorSquare.ext fun x y ↦ by
    change liftK (exteriorMap π (superWedge ℋ x y)) = K.mkQ (superWedge ℋ x y)
    rw [exteriorMap_superWedge]
    exact (SuperExteriorSquare.lift_superWedge ψ _ _ _ (π x) (π y)).trans (hψ_eval x y)
  intro u hu
  have hq : K.mkQ u = 0 := by
    rw [← LinearMap.congr_fun hleft u, LinearMap.comp_apply, LinearMap.mem_ker.mp hu,
      LinearMap.map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp hq

/-- For a surjective central extension `π : H → L`,
`ker (exteriorMap π) ≤ ker (exteriorKappa ℋ)`. -/
theorem ker_exteriorMap_le_ker_kappa [Invertible (2 : R)] {π : ℋ →ₗₛ[R] ℒ}
    (hsurj : Function.Surjective π) (hcent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ) :
    LinearMap.ker (exteriorMap π) ≤ LinearMap.ker (exteriorKappa ℋ) := by
  rw [ker_exteriorMap_eq_span hsurj, Submodule.span_le]
  rintro _ ⟨x, z, hz, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, exteriorKappa_superWedge]
  exact bracket_eq_zero_of_mem_center_right ℋ x (hcent hz)

private noncomputable def kappaLift [Invertible (2 : R)] (π : ℋ →ₗₛ[R] ℒ)
    (hsurj : Function.Surjective π) (hcent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ) :
    SuperExteriorSquare R ℒ →ₗ[R] H :=
  ((LinearMap.ker (exteriorMap π)).liftQ (exteriorKappa ℋ)
    (ker_exteriorMap_le_ker_kappa hsurj hcent)).comp
    ((exteriorMap π).quotKerEquivOfSurjective (exteriorMap_surjective hsurj)).symm.toLinearMap

private theorem kappaLift_exteriorMap [Invertible (2 : R)] (π : ℋ →ₗₛ[R] ℒ)
    (hsurj : Function.Surjective π) (hcent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ)
    (u : SuperExteriorSquare R ℋ) :
    kappaLift π hsurj hcent (exteriorMap π u) = exteriorKappa ℋ u := by
  let e := (exteriorMap π).quotKerEquivOfSurjective (exteriorMap_surjective hsurj)
  have he : e.symm (exteriorMap π u) = (LinearMap.ker (exteriorMap π)).mkQ u :=
    e.injective (by rw [e.apply_symm_apply]; rfl)
  change (LinearMap.ker (exteriorMap π)).liftQ (exteriorKappa ℋ)
    (ker_exteriorMap_le_ker_kappa hsurj hcent) (e.symm (exteriorMap π u)) = exteriorKappa ℋ u
  rw [he, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- Transgression map `δ_π : M(L) →ₗ[R] ↥(ker π ⊓ H²)` of a surjective central extension
`π : H → L`. -/
noncomputable def centralExtensionTransgression [Invertible (2 : R)] (π : ℋ →ₗₛ[R] ℒ)
    (hsurj : Function.Surjective π) (hcent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ) :
    ↥(SchurMultiplier R ℒ) →ₗ[R] ↥(LinearMap.ker π.toLinearMap ⊓ derivedSubmodule ℋ) :=
  ((kappaLift π hsurj hcent).comp (SchurMultiplier R ℒ).subtype).codRestrict _ fun ⟨v, hv⟩ ↦ by
    obtain ⟨u, rfl⟩ := exteriorMap_surjective hsurj v
    have hkv := kappaLift_exteriorMap π hsurj hcent u
    rw [mem_schurMultiplier_iff, exteriorKappa_exteriorMap] at hv
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LieSuperalgebra.Hom.toLinearMap_apply]
      change π (kappaLift π hsurj hcent (exteriorMap π u)) = 0; rw [hkv, hv]
    · change kappaLift π hsurj hcent (exteriorMap π u) ∈ derivedSubmodule ℋ
      rw [hkv]; exact exteriorKappa_mem_derivedSubmodule ℋ u

/-- Exactness at `M(L)` in `M(H) → M(L) → ker π ∩ H²`. -/
theorem range_schurMap_eq_ker_centralExtensionTransgression [Invertible (2 : R)]
    (π : ℋ →ₗₛ[R] ℒ) (hsurj : Function.Surjective π)
    (hcent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ) :
    LinearMap.range (schurMap π) =
      LinearMap.ker (centralExtensionTransgression π hsurj hcent) := by
  ext ⟨v, hv⟩
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  simp only [Subtype.ext_iff, coe_schurMap_apply, ZeroMemClass.coe_zero]
  change (∃ u : ↥(SchurMultiplier R ℋ),
      exteriorMap π (u : SuperExteriorSquare R ℋ) = v) ↔
    kappaLift π hsurj hcent v = 0
  constructor
  · rintro ⟨⟨u, hu⟩, hEq⟩
    rw [mem_schurMultiplier_iff] at hu
    rw [← hEq, kappaLift_exteriorMap, hu]
  · intro hkv
    obtain ⟨u, rfl⟩ := exteriorMap_surjective hsurj v
    rw [kappaLift_exteriorMap] at hkv
    exact ⟨⟨u, mem_schurMultiplier_iff.mpr hkv⟩, rfl⟩

/-- Surjectivity of `centralExtensionTransgression π : M(L) → ker π ∩ H²`. -/
theorem centralExtensionTransgression_surjective [Invertible (2 : R)] (π : ℋ →ₗₛ[R] ℒ)
    (hsurj : Function.Surjective π) (hcent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ) :
    Function.Surjective (centralExtensionTransgression π hsurj hcent) := by
  rintro ⟨z, hzK, hzD⟩
  change z ∈ derivedSubmodule ℋ at hzD
  rw [← range_exteriorKappa ℋ, LinearMap.mem_range] at hzD
  obtain ⟨u, rfl⟩ := hzD
  have hv : exteriorMap π u ∈ SchurMultiplier R ℒ := by
    rw [mem_schurMultiplier_iff, exteriorKappa_exteriorMap,
      ← LieSuperalgebra.Hom.toLinearMap_apply, LinearMap.mem_ker.mp hzK]
  exact ⟨⟨exteriorMap π u, hv⟩, Subtype.ext (kappaLift_exteriorMap π hsurj hcent u)⟩

/-- Linear isomorphism `M(L) ⧸ im(M(H)) ≃ₗ[R] ker π ∩ H²` for any central extension. -/
noncomputable def centralExtensionSchurQuotEquiv [Invertible (2 : R)] (π : ℋ →ₗₛ[R] ℒ)
    (hsurj : Function.Surjective π) (hcent : LinearMap.ker π.toLinearMap ≤ centerSubmodule ℋ) :
    (↥(SchurMultiplier R ℒ) ⧸ LinearMap.range (schurMap π)) ≃ₗ[R]
      ↥(LinearMap.ker π.toLinearMap ⊓ derivedSubmodule ℋ) :=
  (Submodule.quotEquivOfEq _ _
    (range_schurMap_eq_ker_centralExtensionTransgression π hsurj hcent)).trans
    ((centralExtensionTransgression π hsurj hcent).quotKerEquivOfSurjective
      (centralExtensionTransgression_surjective π hsurj hcent))

end Transgression

end ExteriorAndTransgression

/-! ### Central quotient map `M(L) → M(L/N)`, Schur cover, and Theorem `tt` (`main.tex:152-160`) -/

section TheoremTT

section QuotMaps

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
  [Invertible (2 : R)]

/-- Natural map `M(L) →ₗ[R] M(L ⧸ N)` induced by the quotient `L → L ⧸ N`. -/
noncomputable def schurLiftMap {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    ↥(SchurMultiplier R ℒ) →ₗ[R] ↥(SchurMultiplier R (quotientGrading ℒ N)) :=
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  schurMap (mkQ ℒ hN)

theorem schurLiftMap_def {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    schurLiftMap ℒ hN = schurMap (mkQ ℒ hN) := by rfl

/-- `schurLiftMap ℒ hN` as a `LieSuperalgebra.Hom` between abelian Schur multipliers. -/
noncomputable def schurLiftMapHom {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    let _ := decompositionSchurMultiplier ℒ; let _ := schurMultiplierLieSuperalgebra ℒ
    let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
    let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
    schurMultiplierGrading R ℒ →ₗₛ[R] schurMultiplierGrading R (quotientGrading ℒ N) :=
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  schurMapHom (mkQ ℒ hN)

/-- The image of `schurLiftMap ℒ hN` is a graded ideal of `M(L ⧸ N)`. -/
theorem isGradedIdeal_range_schurLiftMap {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
    let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
    IsGradedIdeal (schurMultiplierGrading R (quotientGrading ℒ N))
      (LinearMap.range (schurLiftMap ℒ hN)) := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  let _ := decompositionSchurMultiplier ℒ; let _ := schurMultiplierLieSuperalgebra ℒ
  let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
  let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
  rw [isGradedIdeal_iff]
  refine ⟨fun k _ ⟨u, hu⟩ ↦ ?_, fun _ _ _ ↦ by simp [zero_mem]⟩
  rw [← hu]
  have hproj := (schurLiftMapHom ℒ hN).map_proj k u
  change schurLiftMap ℒ hN (proj (schurMultiplierGrading R ℒ) k u) =
    proj (schurMultiplierGrading R (quotientGrading ℒ N)) k (schurLiftMap ℒ hN u) at hproj
  exact ⟨proj (schurMultiplierGrading R ℒ) k u, hproj⟩

omit [Invertible (2 : R)] in
/-- `N ⊓ L²` is a graded submodule of `(L, ℒ)` whenever `N` is a graded ideal. -/
theorem isGradedSubmodule_inter_derived {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    IsGradedSubmodule ℒ (N ⊓ derivedSubmodule ℒ) := fun i x hx ↦
  ⟨hN.isGradedSubmodule i x hx.1, isGradedSubmodule_derivedSubmodule ℒ i x hx.2⟩

omit [Invertible (2 : R)] in
/-- `N ⊓ L²` is closed under the superbracket when `N ≤ Z(L)`. -/
theorem centralInterDerived_closed {N : Submodule R L} (hNZ : N ≤ centerSubmodule ℒ) :
    ∀ x ∈ N ⊓ derivedSubmodule ℒ, ∀ y ∈ N ⊓ derivedSubmodule ℒ,
      LieSuperalgebra.bracket ℒ x y ∈ N ⊓ derivedSubmodule ℒ := fun _ hx _ _ ↦ by
  rw [(mem_centerSubmodule_iff ℒ).mp (hNZ hx.1) _]; exact zero_mem _

/-- Transgression `M(L ⧸ N) →ₗ[R] ↥(N ⊓ L²)` for a central graded ideal `N ≤ Z(L)`. -/
noncomputable def centralTransgression {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    ↥(SchurMultiplier R (quotientGrading ℒ N)) →ₗ[R] ↥(N ⊓ derivedSubmodule ℒ) :=
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  let hker : LinearMap.ker (mkQ ℒ hN).toLinearMap = N := kerSubmodule_mkQ ℒ hN
  (LinearEquiv.ofEq _ _ (congrArg (· ⊓ derivedSubmodule ℒ) hker)).toLinearMap.comp
    (centralExtensionTransgression (mkQ ℒ hN) (mkQ_surjective ℒ hN) (hker.symm ▸ hNZ))

theorem centralTransgression_surjective {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    Function.Surjective (centralTransgression ℒ hN hNZ) := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  have hker : LinearMap.ker (mkQ ℒ hN).toLinearMap = N := kerSubmodule_mkQ ℒ hN
  exact (LinearEquiv.ofEq _ _ (congrArg (· ⊓ derivedSubmodule ℒ) hker)).surjective.comp
    (centralExtensionTransgression_surjective (mkQ ℒ hN)
      (mkQ_surjective ℒ hN) (hker.symm ▸ hNZ))

theorem range_schurLiftMap_eq_ker_centralTransgression {N : Submodule R L}
    (hN : IsGradedIdeal ℒ N) (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    LinearMap.range (schurLiftMap ℒ hN) = LinearMap.ker (centralTransgression ℒ hN hNZ) := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  have hker : LinearMap.ker (mkQ ℒ hN).toLinearMap = N := kerSubmodule_mkQ ℒ hN
  rw [schurLiftMap_def, range_schurMap_eq_ker_centralExtensionTransgression (mkQ ℒ hN)
    (mkQ_surjective ℒ hN) (hker.symm ▸ hNZ)]
  ext x
  simp only [centralTransgression, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff]

/-- Linear equivalence `(M(L ⧸ N) ⧸ range (schurLiftMap ℒ hN)) ≃ₗ[R] ↥(N ⊓ L²)` for any central
graded ideal `N ≤ Z(L)`. -/
noncomputable def schurQuotRangeEquiv {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    (↥(SchurMultiplier R (quotientGrading ℒ N)) ⧸ LinearMap.range (schurLiftMap ℒ hN)) ≃ₗ[R]
      ↥(N ⊓ derivedSubmodule ℒ) :=
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  (Submodule.quotEquivOfEq _ _ (range_schurLiftMap_eq_ker_centralTransgression ℒ hN hNZ)).trans
    ((centralTransgression ℒ hN hNZ).quotKerEquivOfSurjective
      (centralTransgression_surjective ℒ hN hNZ))

/-- Lie superalgebra isomorphism `(M(L ⧸ N) ⧸ range (schurLiftMap ℒ hN)) ≃ ↥(N ⊓ L²)` for any
central graded ideal `N ≤ Z(L)`. -/
noncomputable def schurQuotRangeLieSuperEquiv {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
    let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
    let _ := decompositionQuotientGrading (schurMultiplierGrading R (quotientGrading ℒ N))
      (isGradedIdeal_range_schurLiftMap ℒ hN).isGradedSubmodule
    let _ := quotientLieSuperalgebra (schurMultiplierGrading R (quotientGrading ℒ N))
      (isGradedIdeal_range_schurLiftMap ℒ hN)
    let _ := decompositionSubGrading ℒ (isGradedSubmodule_inter_derived ℒ hN)
    let _ := subalgebra ℒ (isGradedSubmodule_inter_derived ℒ hN)
      (centralInterDerived_closed ℒ hNZ)
    quotientGrading (schurMultiplierGrading R (quotientGrading ℒ N))
        (LinearMap.range (schurLiftMap ℒ hN)) ≃ₗₛ[R]
      subGrading ℒ (N ⊓ derivedSubmodule ℒ) := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
  let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_inter_derived ℒ hN)
  let _ := subalgebra ℒ (isGradedSubmodule_inter_derived ℒ hN) (centralInterDerived_closed ℒ hNZ)
  have htrans_mem : ∀ {k : ZMod 2} {u : ↥(SchurMultiplier R (quotientGrading ℒ N))},
      u ∈ schurMultiplierGrading R (quotientGrading ℒ N) k →
      centralTransgression ℒ hN hNZ u ∈ subGrading ℒ (N ⊓ derivedSubmodule ℒ) k := by
    intro k ⟨u, huM⟩ hu_gr
    rw [schurMultiplierGrading_def, mem_subGrading_iff] at hu_gr
    have hq_surj := mkQ_surjective ℒ hN
    obtain ⟨w₀, hw₀⟩ := exteriorMap_surjective hq_surj u
    let _ := decompositionSuperExteriorGrading ℒ
    let _ := decompositionSuperExteriorGrading (quotientGrading ℒ N)
    have hw : exteriorMap (mkQ ℒ hN) (proj (superExteriorGrading ℒ) k w₀) = u := by
      have hm0 := exteriorMap_mem_grading (mkQ ℒ hN)
        (proj_mem (superExteriorGrading ℒ) 0 w₀)
      have hm1 := exteriorMap_mem_grading (mkQ ℒ hN)
        (proj_mem (superExteriorGrading ℒ) 1 w₀)
      have hsum : exteriorMap (mkQ ℒ hN) (proj (superExteriorGrading ℒ) 0 w₀) +
          exteriorMap (mkQ ℒ hN) (proj (superExteriorGrading ℒ) 1 w₀) = u := by
        rw [← LinearMap.map_add, proj_zero_add_proj_one, hw₀]
      have hp := congrArg (proj (superExteriorGrading (quotientGrading ℒ N)) k) hsum
      rw [LinearMap.map_add, proj_of_mem_same _ hu_gr] at hp
      rcases eq_zero_or_eq_one k with rfl | rfl
      · simpa only [proj_of_mem_same _ hm0, proj_of_mem_ne _ hm1 zmod2_ne_one_zero, add_zero]
          using hp
      · simpa only [proj_of_mem_ne _ hm0 zmod2_ne_zero_one, proj_of_mem_same _ hm1, zero_add]
          using hp
    have hkv : ((centralTransgression ℒ hN hNZ ⟨u, huM⟩ : ↥(N ⊓ derivedSubmodule ℒ)) : L) =
        exteriorKappa ℒ (proj (superExteriorGrading ℒ) k w₀) := by
      have hker : LinearMap.ker (mkQ ℒ hN).toLinearMap = N := kerSubmodule_mkQ ℒ hN
      change kappaLift (mkQ ℒ hN) hq_surj (hker.symm ▸ hNZ) u = _
      rw [← hw, kappaLift_exteriorMap]
    rw [mem_subGrading_iff, hkv]
    exact exteriorKappa_mem_grading ℒ (proj_mem (superExteriorGrading ℒ) k w₀)
  let δHom : schurMultiplierGrading R (quotientGrading ℒ N) →ₗₛ[R]
      subGrading ℒ (N ⊓ derivedSubmodule ℒ) :=
    { toLinearMap := centralTransgression ℒ hN hNZ
      map_mem' := fun _ _ hx ↦ htrans_mem hx
      map_bracket' := fun x y ↦ Subtype.ext <| by
        rw [schurMultiplierLieSuperalgebra_bracket]
        change ((centralTransgression ℒ hN hNZ 0 : ↥(N ⊓ derivedSubmodule ℒ)) : L) =
          LieSuperalgebra.bracket ℒ
            ((centralTransgression ℒ hN hNZ x : ↥(N ⊓ derivedSubmodule ℒ)) : L)
            ((centralTransgression ℒ hN hNZ y : ↥(N ⊓ derivedSubmodule ℒ)) : L)
        rw [LinearMap.map_zero, ZeroMemClass.coe_zero,
          (mem_centerSubmodule_iff ℒ).mp (hNZ (centralTransgression ℒ hN hNZ x).2.1) _] }
  have hker_eq := (range_schurLiftMap_eq_ker_centralTransgression ℒ hN hNZ).symm
  let _ := decompositionQuotientGrading (schurMultiplierGrading R (quotientGrading ℒ N))
    (isGradedIdeal_range_schurLiftMap ℒ hN).isGradedSubmodule
  let _ := quotientLieSuperalgebra (schurMultiplierGrading R (quotientGrading ℒ N))
    (isGradedIdeal_range_schurLiftMap ℒ hN)
  let _ := decompositionQuotientGrading (schurMultiplierGrading R (quotientGrading ℒ N))
    δHom.isGradedIdeal_kerSubmodule.isGradedSubmodule
  let _ := quotientLieSuperalgebra (schurMultiplierGrading R (quotientGrading ℒ N))
    δHom.isGradedIdeal_kerSubmodule
  exact (quotientEquivOfEq (schurMultiplierGrading R (quotientGrading ℒ N))
    (isGradedIdeal_range_schurLiftMap ℒ hN) δHom.isGradedIdeal_kerSubmodule hker_eq.symm).trans
    (LieSuperalgebra.quotientEquivOfSurjective δHom (centralTransgression_surjective ℒ hN hNZ))

end QuotMaps

private theorem le_epicenter_of_injective_schurLiftMap_aux {R : Type uR} {L : Type uL}
    {H : Type uL} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ)
    (hinj :
      let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
      let _ := quotientLieSuperalgebra ℒ hN
      Function.Injective (schurLiftMap ℒ hN))
    [AddCommGroup H] [Module R H] (ℋ : ZMod 2 → Submodule R H)
    [DirectSum.Decomposition ℋ] [LieSuperalgebra R ℋ]
    (e :
      let _ := decompositionQuotientGrading ℒ (isGradedIdeal_epicenter ℒ).isGradedSubmodule
      let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_epicenter ℒ)
      let _ := decompositionQuotientGrading ℋ (isGradedIdeal_centerSubmodule ℋ).isGradedSubmodule
      let _ := quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)
      quotientGrading ℒ (epicenter ℒ) ≃ₗₛ[R] quotientGrading ℋ (centerSubmodule ℋ)) :
    N ≤ epicenter ℒ := by
  let _ := decompositionQuotientGrading ℒ (isGradedIdeal_epicenter ℒ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_epicenter ℒ)
  let _ := decompositionQuotientGrading ℋ (isGradedIdeal_centerSubmodule ℋ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)
  let _ := decompositionDirectProdGrading ℒ ℋ; let _ := LieSuperalgebra.prod ℒ ℋ
  let P : Submodule R (L × H) :=
    { carrier := {p | e ((epicenter ℒ).mkQ p.1) = (centerSubmodule ℋ).mkQ p.2}
      zero_mem' := by
        change e ((epicenter ℒ).mkQ 0) = (centerSubmodule ℋ).mkQ 0
        rw [LinearMap.map_zero, map_zero, LinearMap.map_zero]
      add_mem' := fun ha hb ↦ by
        change e ((epicenter ℒ).mkQ (_ + _)) = (centerSubmodule ℋ).mkQ (_ + _)
        rw [LinearMap.map_add, map_add, LinearMap.map_add, ha, hb]
      smul_mem' := fun r _ ha ↦ by
        change e ((epicenter ℒ).mkQ (r • _)) = (centerSubmodule ℋ).mkQ (r • _)
        rw [LinearMap.map_smul, map_smul, LinearMap.map_smul, ha] }
  have hPg : IsGradedSubmodule (directProdGrading ℒ ℋ) P := fun k p hp ↦ by
    have h1 : (proj (directProdGrading ℒ ℋ) k p).1 = proj ℒ k p.1 := by
      simpa only [fst_apply] using (fst ℒ ℋ).map_proj k p
    have h2 : (proj (directProdGrading ℒ ℋ) k p).2 = proj ℋ k p.2 := by
      simpa only [snd_apply] using (snd ℒ ℋ).map_proj k p
    change e ((epicenter ℒ).mkQ (proj (directProdGrading ℒ ℋ) k p).1) =
      (centerSubmodule ℋ).mkQ (proj (directProdGrading ℒ ℋ) k p).2
    rw [h1, h2]
    have hL := (e.toHom.comp (mkQ ℒ (isGradedIdeal_epicenter ℒ))).map_proj k p.1
    have hH := (mkQ ℋ (isGradedIdeal_centerSubmodule ℋ)).map_proj k p.2
    simp only [LieSuperalgebra.Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom,
      mkQ_apply] at hL hH
    rw [hL, hH, hp]
  have hPbr : ∀ p ∈ P, ∀ q ∈ P, LieSuperalgebra.bracket (directProdGrading ℒ ℋ) p q ∈ P :=
    fun p hp q hq ↦ by
      rw [prod_bracket_apply]
      change e ((epicenter ℒ).mkQ (LieSuperalgebra.bracket ℒ p.1 q.1)) =
        (centerSubmodule ℋ).mkQ (LieSuperalgebra.bracket ℋ p.2 q.2)
      have hL : e ((epicenter ℒ).mkQ (LieSuperalgebra.bracket ℒ p.1 q.1)) =
          (quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)).bracket
            (e ((epicenter ℒ).mkQ p.1)) (e ((epicenter ℒ).mkQ q.1)) := by
        simp only [Submodule.mkQ_apply]
        rw [← quotientLieSuperalgebra_bracket_mk ℒ (isGradedIdeal_epicenter ℒ) p.1 q.1,
          ← e.map_bracket]
      rw [hL, hp, hq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        quotientLieSuperalgebra_bracket_mk]
  let _ := decompositionSubGrading (directProdGrading ℒ ℋ) hPg
  let ℒP := subGrading (directProdGrading ℒ ℋ) P
  let _ := subalgebra (directProdGrading ℒ ℋ) hPg hPbr
  let π₁ : ℒP →ₗₛ[R] ℒ :=
    { toLinearMap := (LinearMap.fst R L H).comp P.subtype
      map_mem' := fun _ _ hx ↦ (mem_directProdGrading_iff.mp hx).1
      map_bracket' := fun x y ↦ by
        have h1 := coe_subalgebra_bracket (directProdGrading ℒ ℋ) hPg hPbr x y
        have h2 := prod_bracket_apply ℒ ℋ x.1 y.1
        change ((LieSuperalgebra.bracket ℒP x y : ↥P) : L × H).1 =
          LieSuperalgebra.bracket ℒ x.1.1 y.1.1
        exact congrArg Prod.fst (h1.trans h2) }
  have hπ₁_surj : Function.Surjective π₁ := fun x ↦
    let ⟨h, hh⟩ := Submodule.mkQ_surjective (centerSubmodule ℋ) (e ((epicenter ℒ).mkQ x))
    ⟨⟨(x, h), hh.symm⟩, rfl⟩
  have hπ₁_ker : LinearMap.ker π₁.toLinearMap ≤ centerSubmodule ℒP := fun ⟨⟨x, h⟩, hxh⟩ hx ↦ by
    rw [LinearMap.mem_ker] at hx; change x = 0 at hx; subst hx
    have hh : h ∈ centerSubmodule ℋ := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← hxh,
        LinearMap.map_zero, map_zero]
    rw [mem_centerSubmodule_iff]
    refine fun ⟨⟨y, h'⟩, hyh'⟩ ↦ Subtype.ext ?_
    have hbr := (coe_subalgebra_bracket (directProdGrading ℒ ℋ) hPg hPbr
      ⟨(0, h), hxh⟩ ⟨(y, h'), hyh'⟩).trans (prod_bracket_apply ℒ ℋ (0, h) (y, h'))
    change (LieSuperalgebra.bracket ℒP ⟨(0, h), hxh⟩ ⟨(y, h'), hyh'⟩ : L × H) = 0
    rw [hbr]
    exact Prod.ext
      (by change LieSuperalgebra.bracket ℒ 0 y = 0; rw [LinearMap.map_zero, LinearMap.zero_apply])
      ((mem_centerSubmodule_iff ℋ).mp hh h')
  have hZP_le : ∀ p ∈ centerSubmodule ℒP, π₁ p ∈ epicenter ℒ := fun ⟨⟨x, h⟩, hxh⟩ hp ↦ by
    have hhZ : h ∈ centerSubmodule ℋ := (mem_centerSubmodule_iff ℋ).mpr fun u ↦ by
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (epicenter ℒ)
        (e.symm ((centerSubmodule ℋ).mkQ u))
      have hyu : e ((epicenter ℒ).mkQ y) = (centerSubmodule ℋ).mkQ u := by
        rw [hy, e.apply_symm_apply]
      have h1 := (mem_centerSubmodule_iff ℒP).mp hp ⟨(y, u), hyu⟩
      have h2 := (coe_subalgebra_bracket (directProdGrading ℒ ℋ) hPg hPbr
        ⟨(x, h), hxh⟩ ⟨(y, u), hyu⟩).trans (prod_bracket_apply ℒ ℋ (x, h) (y, u))
      have hbr := congrArg (fun p : ↥P ↦ (p : L × H).2) h1
      change (LieSuperalgebra.bracket ℒP ⟨(x, h), hxh⟩ ⟨(y, u), hyu⟩ : L × H).2 = 0 at hbr
      rw [h2] at hbr
      exact hbr
    have hzero : e ((epicenter ℒ).mkQ x) = 0 := by
      rw [hxh, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hhZ]
    have hxepi : (epicenter ℒ).mkQ x = 0 := by
      simpa only [e.symm_apply_apply, map_zero] using congrArg e.symm hzero
    exact (Submodule.Quotient.mk_eq_zero _).mp hxepi
  intro z hzN; obtain ⟨h, hh⟩ := hπ₁_surj z
  have hz_center : h ∈ centerSubmodule ℒP := (mem_centerSubmodule_iff ℒP).mpr fun b ↦ by
    let w := π₁ b
    have huM : superWedge ℒ z w ∈ SchurMultiplier R ℒ := by
      rw [mem_schurMultiplier_iff, exteriorKappa_superWedge]
      exact (mem_centerSubmodule_iff ℒ).mp (hNZ hzN) w
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    have hu_zero : schurLiftMap ℒ hN ⟨superWedge ℒ z w, huM⟩ = 0 := Subtype.ext <| by
      rw [schurLiftMap_def, coe_schurMap_apply, exteriorMap_superWedge]
      change superWedge (quotientGrading ℒ N) (mkQ ℒ hN z) (mkQ ℒ hN w) = 0
      rw [mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hzN,
        LinearMap.map_zero, LinearMap.zero_apply]
    have hu_eq : superWedge ℒ z w = 0 :=
      congrArg Subtype.val (hinj (hu_zero.trans (LinearMap.map_zero _).symm))
    have hker_hb : superWedge ℒP h b ∈ LinearMap.ker (exteriorMap π₁) := by
      rw [LinearMap.mem_ker, exteriorMap_superWedge, hh]; exact hu_eq
    have hkb := ker_exteriorMap_le_ker_kappa hπ₁_surj hπ₁_ker hker_hb
    rwa [LinearMap.mem_ker, exteriorKappa_superWedge] at hkb
  rw [← hh]; exact hZP_le h hz_center

/-- Direction `(iii) → (ii)` of Theorem `tt`: injectivity of `M(L) → M(L ⧸ N)` forces
`N ≤ Z*(L)` (over any commutative ring `R` with `[Invertible (2 : R)]`). -/
theorem le_epicenter_of_injective_schurLiftMap {R : Type uR} {L : Type uL} [CommRing R]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] [Invertible (2 : R)] {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ)
    (hinj :
      let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
      let _ := quotientLieSuperalgebra ℒ hN
      Function.Injective (schurLiftMap ℒ hN)) :
    N ≤ epicenter ℒ := by
  have hcap := isCapable_quotient_epicenter ℒ
  rw [isCapable_def] at hcap
  rcases hcap with ⟨H, _, _, ℋ, _, _, ⟨e⟩⟩
  exact le_epicenter_of_injective_schurLiftMap_aux ℒ hN hNZ hinj ℋ e

section SchurCover

private noncomputable def gradedRetractionPart {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] (k : ZMod 2) :
    SuperExteriorSquare K ℒ →ₗ[K] ↥(SchurMultiplier K ℒ) :=
  let _ := decompositionSuperExteriorGrading ℒ
  let Ek := superExteriorGrading ℒ k
  let Mk : Submodule K ↥Ek := (SchurMultiplier K ℒ).comap Ek.subtype
  let hk := (Submodule.exists_isCompl Mk).choose_spec
  let ik : ↥Mk →ₗ[K] ↥(SchurMultiplier K ℒ) :=
    { toFun := fun x ↦ ⟨(x : ↥Ek), x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ik.comp ((Mk.projectionOnto _ hk).comp
    ((proj (superExteriorGrading ℒ) k).codRestrict Ek (proj_mem (superExteriorGrading ℒ) k)))

private noncomputable def gradedRetraction {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    SuperExteriorSquare K ℒ →ₗ[K] ↥(SchurMultiplier K ℒ) :=
  gradedRetractionPart ℒ 0 + gradedRetractionPart ℒ 1

private theorem gradedRetraction_mem_grading {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {k : ZMod 2} {u : SuperExteriorSquare K ℒ}
    (hu : u ∈ superExteriorGrading ℒ k) :
    gradedRetraction ℒ u ∈ schurMultiplierGrading K ℒ k := by
  let _ := decompositionSuperExteriorGrading ℒ
  rw [schurMultiplierGrading_def, mem_subGrading_iff]
  have hpart : ∀ j : ZMod 2, j ≠ k → gradedRetractionPart ℒ j u = 0 := fun j hne ↦ by
    have hp : (proj (superExteriorGrading ℒ) j).codRestrict (superExteriorGrading ℒ j)
        (proj_mem (superExteriorGrading ℒ) j) u = 0 :=
      Subtype.ext (proj_of_mem_ne (superExteriorGrading ℒ) hu hne.symm)
    change _ = (0 : ↥(SchurMultiplier K ℒ))
    dsimp only [gradedRetractionPart, LinearMap.comp_apply]
    rw [hp, LinearMap.map_zero, LinearMap.map_zero]
  dsimp only [gradedRetraction, LinearMap.add_apply]
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [hpart 1 zmod2_ne_one_zero, add_zero]; exact SetLike.coe_mem _
  · rw [hpart 0 zmod2_ne_zero_one, zero_add]; exact SetLike.coe_mem _

private theorem gradedRetraction_apply_mem {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] (m : ↥(SchurMultiplier K ℒ)) :
    gradedRetraction ℒ (m : SuperExteriorSquare K ℒ) = m := by
  let _ := decompositionSuperExteriorGrading ℒ
  have hpart : ∀ k : ZMod 2,
      ((gradedRetractionPart ℒ k (m : SuperExteriorSquare K ℒ) :
        ↥(SchurMultiplier K ℒ)) : SuperExteriorSquare K ℒ) =
        proj (superExteriorGrading ℒ) k (m : SuperExteriorSquare K ℒ) := fun k ↦ by
    let Ek := superExteriorGrading ℒ k
    let Mk : Submodule K ↥Ek := (SchurMultiplier K ℒ).comap Ek.subtype
    let hk := (Submodule.exists_isCompl Mk).choose_spec
    have hmk : (⟨proj (superExteriorGrading ℒ) k (m : SuperExteriorSquare K ℒ),
        proj_mem (superExteriorGrading ℒ) k (m : SuperExteriorSquare K ℒ)⟩ : ↥Ek) ∈ Mk :=
      isGradedSubmodule_schurMultiplier ℒ k (m : SuperExteriorSquare K ℒ) m.2
    have hpr := congrArg (fun x : ↥Mk ↦ ((x : ↥Ek) : SuperExteriorSquare K ℒ))
      (Submodule.projectionOnto_apply_of_mem_left hk hmk)
    dsimp only [gradedRetractionPart, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.codRestrict_apply]
    exact hpr
  apply Subtype.ext; dsimp only [gradedRetraction, LinearMap.add_apply]
  rw [Submodule.coe_add, hpart 0, hpart 1, proj_zero_add_proj_one]

@[instance_reducible]
private noncomputable def schurCoverLieSuperalgebra {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    let _ := decompositionSchurMultiplier ℒ
    let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
    LieSuperalgebra K (directProdGrading ℒ (schurMultiplierGrading K ℒ)) :=
  let _ := decompositionSchurMultiplier ℒ
  let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
  let ρ := gradedRetraction ℒ
  { bracket := LinearMap.mk₂ K
      (fun a b ↦ (LieSuperalgebra.bracket ℒ a.1 b.1, ρ (superWedge ℒ a.1 b.1)))
      (fun _ _ _ ↦ Prod.ext (by simp)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]))
      (fun _ _ _ ↦ Prod.ext (by simp)
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply]))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp only [Prod.fst_add, Prod.snd_add, map_add]))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul]))
    bracket_mem_grading := fun {_ _ _ _} ha hb ↦ by
      have ha1 := (mem_directProdGrading_iff.mp ha).1
      have hb1 := (mem_directProdGrading_iff.mp hb).1
      exact mem_directProdGrading_iff.mpr ⟨bracket_mem_grading ha1 hb1,
        gradedRetraction_mem_grading ℒ (superWedge_mem_grading ℒ ha1 hb1)⟩
    bracket_skew := fun {i j a b} ha hb ↦ by
      have ha1 := (mem_directProdGrading_iff.mp ha).1
      have hb1 := (mem_directProdGrading_iff.mp hb).1
      refine Prod.ext ?_ ?_
      · have h := LieSuperalgebra.bracket_skew (ℒ := ℒ) ha1 hb1
        rcases Int.units_eq_one_or (koszulSign i j) with c | c <;> simpa [c] using h
      · change ρ (superWedge ℒ a.1 b.1) = -(koszulSign i j • ρ (superWedge ℒ b.1 a.1))
        rw [superWedge_skew ℒ ha1 hb1, LinearMap.map_neg]
        rcases Int.units_eq_one_or (koszulSign i j) with c | c <;> simp [c]
    bracket_jacobi := fun {i j a b} c ha hb ↦ by
      have ha1 := (mem_directProdGrading_iff.mp ha).1
      have hb1 := (mem_directProdGrading_iff.mp hb).1
      refine Prod.ext ?_ ?_
      · have h := LieSuperalgebra.bracket_jacobi (ℒ := ℒ) c.1 ha1 hb1
        rcases Int.units_eq_one_or (koszulSign i j) with s | s <;> simpa [s] using h
      · have h' : superWedge ℒ a.1 (LieSuperalgebra.bracket ℒ b.1 c.1) =
            superWedge ℒ (LieSuperalgebra.bracket ℒ a.1 b.1) c.1 +
              koszulSign i j • superWedge ℒ b.1 (LieSuperalgebra.bracket ℒ a.1 c.1) := by
          rw [superWedge_jacobi ℒ c.1 ha1 hb1]; abel
        change ρ (superWedge ℒ a.1 (LieSuperalgebra.bracket ℒ b.1 c.1)) =
          ρ (superWedge ℒ (LieSuperalgebra.bracket ℒ a.1 b.1) c.1) +
            koszulSign i j • ρ (superWedge ℒ b.1 (LieSuperalgebra.bracket ℒ a.1 c.1))
        rw [h', LinearMap.map_add]
        rcases Int.units_eq_one_or (koszulSign i j) with s | s <;> simp [s] }

private noncomputable def schurCoverProj {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    let _ := decompositionSchurMultiplier ℒ
    let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
    let _ := schurCoverLieSuperalgebra ℒ
    directProdGrading ℒ (schurMultiplierGrading K ℒ) →ₗₛ[K] ℒ :=
  let _ := decompositionSchurMultiplier ℒ
  let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
  let _ := schurCoverLieSuperalgebra ℒ
  { toLinearMap := LinearMap.fst K L ↥(SchurMultiplier K ℒ)
    map_mem' := fun _ _ hx ↦ (mem_directProdGrading_iff.mp hx).1
    map_bracket' := fun _ _ ↦ rfl }

private theorem schurCoverProj_ker_le_center {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] :
    let _ := decompositionSchurMultiplier ℒ
    let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
    let _ := schurCoverLieSuperalgebra ℒ
    LinearMap.ker (schurCoverProj ℒ).toLinearMap ≤
      centerSubmodule (directProdGrading ℒ (schurMultiplierGrading K ℒ)) := by
  let _ := decompositionSchurMultiplier ℒ
  let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
  let _ := schurCoverLieSuperalgebra ℒ
  dsimp only
  rintro ⟨x, _⟩ hx
  rw [LinearMap.mem_ker] at hx; change x = 0 at hx; subst hx
  rw [mem_centerSubmodule_iff]
  exact fun ⟨y, _⟩ ↦ Prod.ext
    (by change LieSuperalgebra.bracket ℒ 0 y = 0; simp)
    (by change gradedRetraction ℒ (superWedge ℒ 0 y) = 0
        rw [LinearMap.map_zero, LinearMap.zero_apply, LinearMap.map_zero])

private theorem schurCover_kappa_eq {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    let _ := decompositionSchurMultiplier ℒ
    let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
    let _ := schurCoverLieSuperalgebra ℒ
    ∀ w : SuperExteriorSquare K (directProdGrading ℒ (schurMultiplierGrading K ℒ)),
      exteriorKappa (directProdGrading ℒ (schurMultiplierGrading K ℒ)) w =
        (exteriorKappa ℒ (exteriorMap (schurCoverProj ℒ) w),
          gradedRetraction ℒ (exteriorMap (schurCoverProj ℒ) w)) := by
  intro _ _ _ w
  exact LinearMap.congr_fun
    (SuperExteriorSquare.ext
      (f := exteriorKappa (directProdGrading ℒ (schurMultiplierGrading K ℒ)))
      (g := (LinearMap.prod (exteriorKappa ℒ) (gradedRetraction ℒ)).comp
        (exteriorMap (schurCoverProj ℒ))) fun a b ↦ by
        rw [exteriorKappa_superWedge, LinearMap.comp_apply, exteriorMap_superWedge,
          LinearMap.prod_apply]
        dsimp only [Function.prod]
        rw [exteriorKappa_superWedge]
        rfl)
    w

/-- Existence of a stem extension (Schur cover) `0 → M(L) → C → L → 0` over any field `K` with
`[Invertible (2 : K)]`. -/
theorem exists_schurCover {K : Type uR} {L : Type uL} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    ∃ (C : Type uL) (_ : AddCommGroup C) (_ : Module K C) (𝒞 : ZMod 2 → Submodule K C)
      (_ : DirectSum.Decomposition 𝒞) (_ : LieSuperalgebra K 𝒞) (π : 𝒞 →ₗₛ[K] ℒ),
      Function.Surjective π ∧
      LinearMap.ker π.toLinearMap ≤ centerSubmodule 𝒞 ⊓ derivedSubmodule 𝒞 ∧
      Nonempty (↥(SchurMultiplier K ℒ) ≃ₗ[K] ↥(LinearMap.ker π.toLinearMap)) := by
  let _ := decompositionSchurMultiplier ℒ
  let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
  let _ := schurCoverLieSuperalgebra ℒ
  let 𝒞 := directProdGrading ℒ (schurMultiplierGrading K ℒ); let π := schurCoverProj ℒ
  have hsurj : Function.Surjective π := fun x ↦ ⟨(x, 0), rfl⟩
  have hkerD : LinearMap.ker π.toLinearMap ≤ derivedSubmodule 𝒞 := fun ⟨x, m⟩ hx ↦ by
    rw [LinearMap.mem_ker] at hx; change x = 0 at hx; subst hx
    obtain ⟨w, hw⟩ := exteriorMap_surjective hsurj (m : SuperExteriorSquare K ℒ)
    have hkw := schurCover_kappa_eq ℒ w
    rw [hw, mem_schurMultiplier_iff.mp m.2, gradedRetraction_apply_mem] at hkw
    rw [← hkw]; exact exteriorKappa_mem_derivedSubmodule 𝒞 w
  let eKer : ↥(SchurMultiplier K ℒ) ≃ₗ[K] ↥(LinearMap.ker π.toLinearMap) :=
    LinearEquiv.ofBijective
      ({ toFun := fun m ↦ ⟨(0, m), rfl⟩
         map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
         map_smul' := fun r _ ↦ Subtype.ext (Prod.ext (by simp) rfl) } :
        ↥(SchurMultiplier K ℒ) →ₗ[K] ↥(LinearMap.ker π.toLinearMap))
      ⟨fun _ _ h ↦ congrArg (fun p : ↥(LinearMap.ker π.toLinearMap) ↦ p.1.2) h,
        fun ⟨⟨x, m⟩, hx⟩ ↦ by
          rw [LinearMap.mem_ker] at hx; change x = 0 at hx; subst hx; exact ⟨m, rfl⟩⟩
  exact ⟨L × ↥(SchurMultiplier K ℒ), inferInstance, inferInstance, 𝒞, inferInstance,
    inferInstance, π, hsurj, le_inf (schurCoverProj_ker_le_center ℒ) hkerD, ⟨eKer⟩⟩

/-- Direction `(ii) → (iii)` of Theorem `tt`: over a field `K` with `[Invertible (2 : K)]`,
`N ≤ Z*(L)` implies injectivity of `M(L) → M(L ⧸ N)`. -/
theorem injective_schurLiftMap_of_le_epicenter {K : Type uR} {L : Type uL} [Field K]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] {N : Submodule K L} (hN : IsGradedIdeal ℒ N)
    (hle : N ≤ epicenter ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    Function.Injective (schurLiftMap ℒ hN) := by
  let _ := decompositionSchurMultiplier ℒ
  let _ := decompositionDirectProdGrading ℒ (schurMultiplierGrading K ℒ)
  let _ := schurCoverLieSuperalgebra ℒ
  let 𝒞 := directProdGrading ℒ (schurMultiplierGrading K ℒ); let π := schurCoverProj ℒ
  have hπ_cent : IsCentralExtension π :=
    ⟨fun x ↦ ⟨(x, 0), rfl⟩, schurCoverProj_ker_le_center ℒ⟩
  have hepi_le := epicenter_le_map_center hπ_cent
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hu_ker : (u : SuperExteriorSquare K ℒ) ∈
      LinearMap.ker (exteriorMap (mkQ ℒ hN)) := by
    rw [LinearMap.mem_ker]; exact congrArg Subtype.val hu
  rw [ker_exteriorMap_eq_span (mkQ_surjective ℒ hN)] at hu_ker
  have hspan_le :
      Submodule.span K {v | ∃ x : L, ∃ z ∈ LinearMap.ker (mkQ ℒ hN).toLinearMap,
          superWedge ℒ x z = v} ≤
        (LinearMap.ker (exteriorKappa 𝒞)).map (exteriorMap π) := by
    rw [Submodule.span_le]; rintro _ ⟨x, z, hz, rfl⟩
    have hker : LinearMap.ker (mkQ ℒ hN).toLinearMap = N := kerSubmodule_mkQ ℒ hN
    have hzN : z ∈ N := hker ▸ hz
    obtain ⟨c, hcZ, hcz⟩ := Submodule.mem_map.mp (hepi_le (hle hzN))
    refine SetLike.mem_coe.mpr (Submodule.mem_map.mpr ⟨superWedge 𝒞 (x, 0) c, ?_, ?_⟩)
    · rw [LinearMap.mem_ker, exteriorKappa_superWedge]
      exact bracket_eq_zero_of_mem_center_right 𝒞 (x, 0) hcZ
    · rw [exteriorMap_superWedge]
      have hpx : π (x, 0) = x := rfl
      have hcz' : π c = z := hcz
      rw [hpx, hcz']
  obtain ⟨w, hwK, hwu⟩ := Submodule.mem_map.mp (hspan_le hu_ker)
  have hprod := schurCover_kappa_eq ℒ w
  change exteriorKappa 𝒞 w =
    (exteriorKappa ℒ (exteriorMap π w), gradedRetraction ℒ (exteriorMap π w)) at hprod
  rw [LinearMap.mem_ker.mp hwK, hwu] at hprod
  have h2 := congrArg Prod.snd hprod
  change 0 = gradedRetraction ℒ (u : SuperExteriorSquare K ℒ) at h2
  rw [gradedRetraction_apply_mem] at h2
  exact h2.symm

end SchurCover

/-- General (possibly infinite-dimensional) Theorem `tt` over any field `K` with
`[Invertible (2 : K)]`: equivalence of short-exact quotient `M(L ⧸ N) ⧸ im(M(L)) ≃ N ∩ L²`,
`N ≤ Z*(L)`, and injectivity of `M(L) → M(L ⧸ N)`. -/
theorem theorem_tt_general {K : Type uR} {L : Type uL} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {N : Submodule K L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
    let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
    let _ := decompositionQuotientGrading (schurMultiplierGrading K (quotientGrading ℒ N))
      (isGradedIdeal_range_schurLiftMap ℒ hN).isGradedSubmodule
    let _ := quotientLieSuperalgebra (schurMultiplierGrading K (quotientGrading ℒ N))
      (isGradedIdeal_range_schurLiftMap ℒ hN)
    let _ := decompositionSubGrading ℒ (isGradedSubmodule_inter_derived ℒ hN)
    let _ := subalgebra ℒ (isGradedSubmodule_inter_derived ℒ hN)
      (centralInterDerived_closed ℒ hNZ)
    List.TFAE
      [Function.Injective (schurLiftMap ℒ hN) ∧
          Nonempty (quotientGrading (schurMultiplierGrading K (quotientGrading ℒ N))
              (LinearMap.range (schurLiftMap ℒ hN)) ≃ₗₛ[K]
            subGrading ℒ (N ⊓ derivedSubmodule ℒ)),
        Function.Injective (schurLiftMap ℒ hN) ∧
          Nonempty ((↥(SchurMultiplier K (quotientGrading ℒ N)) ⧸
            LinearMap.range (schurLiftMap ℒ hN)) ≃ₗ[K] ↥(N ⊓ derivedSubmodule ℒ)),
        N ≤ epicenter ℒ,
        Function.Injective (schurLiftMap ℒ hN)] := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
  let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
  let _ := decompositionQuotientGrading (schurMultiplierGrading K (quotientGrading ℒ N))
    (isGradedIdeal_range_schurLiftMap ℒ hN).isGradedSubmodule
  let _ := quotientLieSuperalgebra (schurMultiplierGrading K (quotientGrading ℒ N))
    (isGradedIdeal_range_schurLiftMap ℒ hN)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_inter_derived ℒ hN)
  let _ := subalgebra ℒ (isGradedSubmodule_inter_derived ℒ hN) (centralInterDerived_closed ℒ hNZ)
  tfae_have 1 → 2 := fun ⟨hinj, ⟨e⟩⟩ ↦ ⟨hinj, ⟨e.toLinearEquiv⟩⟩
  tfae_have 2 → 4 := fun ⟨hinj, _⟩ ↦ hinj
  tfae_have 4 → 3 := fun hinj ↦ le_epicenter_of_injective_schurLiftMap ℒ hN hNZ hinj
  tfae_have 3 → 1 := fun hle ↦
    ⟨injective_schurLiftMap_of_le_epicenter ℒ hN hle, ⟨schurQuotRangeLieSuperEquiv ℒ hN hNZ⟩⟩
  tfae_finish

/-- Exact finrank relation for `M(L) → M(L ⧸ N) → N ∩ L² → 0` when `L` is finite-dimensional. -/
theorem schurQuot_finrank_relation {K : Type uR} {L : Type uL} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] [FiniteDimensional K L] {N : Submodule K L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    schurDim (quotientGrading ℒ N) + Module.finrank K ↥(LinearMap.ker (schurLiftMap ℒ hN)) =
      schurDim ℒ + Module.finrank K ↥(N ⊓ derivedSubmodule ℒ) := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  have : Module.Finite K (SuperExteriorSquare K ℒ) := Module.Finite.quotient K _
  have : Module.Finite K ↥(SchurMultiplier K ℒ) := inferInstance
  have : Module.Finite K (SuperExteriorSquare K (quotientGrading ℒ N)) :=
    Module.Finite.quotient K _
  have : Module.Finite K ↥(SchurMultiplier K (quotientGrading ℒ N)) := inferInstance
  have h1 := LinearMap.finrank_range_add_finrank_ker (schurLiftMap ℒ hN)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (schurLiftMap ℒ hN))
  have h3 := (schurQuotRangeEquiv ℒ hN hNZ).finrank_eq
  simp only [schurDim_def]; omega

/-- `[15, Theorem 4.9]` (`main.tex:152-160`, Theorem `tt`): for a central graded ideal `N ≤ Z(L)`
in a finite-dimensional Lie superalgebra `L` over a field `K` with `[Invertible (2 : K)]`, the
quotient formula `M(L ⧸ N) / M(L) ≅ N ∩ L²`, `N ≤ Z*(L)`, and injectivity of
`M(L) → M(L ⧸ N)` are equivalent. -/
theorem theorem_tt {K : Type uR} {L : Type uL} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] [FiniteDimensional K L] {N : Submodule K L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
    let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
    let _ := decompositionQuotientGrading (schurMultiplierGrading K (quotientGrading ℒ N))
      (isGradedIdeal_range_schurLiftMap ℒ hN).isGradedSubmodule
    let _ := quotientLieSuperalgebra (schurMultiplierGrading K (quotientGrading ℒ N))
      (isGradedIdeal_range_schurLiftMap ℒ hN)
    let _ := decompositionSubGrading ℒ (isGradedSubmodule_inter_derived ℒ hN)
    let _ := subalgebra ℒ (isGradedSubmodule_inter_derived ℒ hN)
      (centralInterDerived_closed ℒ hNZ)
    List.TFAE
      [(schurDim (quotientGrading ℒ N) : ℤ) - (schurDim ℒ : ℤ) =
          (Module.finrank K ↥(N ⊓ derivedSubmodule ℒ) : ℤ),
        ∃ ι : ↥(SchurMultiplier K ℒ) →ₗ[K] ↥(SchurMultiplier K (quotientGrading ℒ N)),
          Function.Injective ι ∧
            Nonempty ((↥(SchurMultiplier K (quotientGrading ℒ N)) ⧸ LinearMap.range ι) ≃ₗ[K]
              ↥(N ⊓ derivedSubmodule ℒ)),
        Function.Injective (schurLiftMap ℒ hN) ∧
          Nonempty (quotientGrading (schurMultiplierGrading K (quotientGrading ℒ N))
              (LinearMap.range (schurLiftMap ℒ hN)) ≃ₗₛ[K]
            subGrading ℒ (N ⊓ derivedSubmodule ℒ)),
        N ≤ epicenter ℒ,
        Function.Injective (schurLiftMap ℒ hN)] := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  let _ := decompositionSchurMultiplier (quotientGrading ℒ N)
  let _ := schurMultiplierLieSuperalgebra (quotientGrading ℒ N)
  let _ := decompositionQuotientGrading (schurMultiplierGrading K (quotientGrading ℒ N))
    (isGradedIdeal_range_schurLiftMap ℒ hN).isGradedSubmodule
  let _ := quotientLieSuperalgebra (schurMultiplierGrading K (quotientGrading ℒ N))
    (isGradedIdeal_range_schurLiftMap ℒ hN)
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_inter_derived ℒ hN)
  let _ := subalgebra ℒ (isGradedSubmodule_inter_derived ℒ hN) (centralInterDerived_closed ℒ hNZ)
  have : Module.Finite K (SuperExteriorSquare K ℒ) := Module.Finite.quotient K _
  have : Module.Finite K ↥(SchurMultiplier K ℒ) := inferInstance
  have : Module.Finite K (SuperExteriorSquare K (quotientGrading ℒ N)) :=
    Module.Finite.quotient K _
  have : Module.Finite K ↥(SchurMultiplier K (quotientGrading ℒ N)) := inferInstance
  have hrel := schurQuot_finrank_relation ℒ hN hNZ
  tfae_have 5 → 3 := fun hinj ↦ ⟨hinj, ⟨schurQuotRangeLieSuperEquiv ℒ hN hNZ⟩⟩
  tfae_have 3 → 2 := fun ⟨hinj, ⟨e⟩⟩ ↦ ⟨schurLiftMap ℒ hN, hinj, ⟨e.toLinearEquiv⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨ι, hι, ⟨e⟩⟩
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range ι)
    have hr := (LinearEquiv.ofInjective ι hι).finrank_eq
    have he := e.finrank_eq
    simp only [schurDim_def] at hq hr ⊢; omega
  tfae_have 1 → 5 := fun hdim ↦ by
    have hker0 : Module.finrank K ↥(LinearMap.ker (schurLiftMap ℒ hN)) = 0 := by omega
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at hker0; exact hker0
  tfae_have 4 ↔ 5 := (theorem_tt_general ℒ hN hNZ).out 3 4
  tfae_finish

/-- Dimension monotonicity `dim M(L) ≤ dim M(L ⧸ N)` whenever `N ≤ Z*(L)` is a central graded
ideal of a finite-dimensional Lie superalgebra. -/
theorem schurDim_le_of_le_epicenter {K : Type uR} {L : Type uL} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] [FiniteDimensional K L] {N : Submodule K L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) (hle : N ≤ epicenter ℒ) :
    let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hN
    schurDim ℒ ≤ schurDim (quotientGrading ℒ N) := by
  let _ := decompositionQuotientGrading ℒ hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hN
  have hdim : (schurDim (quotientGrading ℒ N) : ℤ) - (schurDim ℒ : ℤ) =
      (Module.finrank K ↥(N ⊓ derivedSubmodule ℒ) : ℤ) :=
    ((theorem_tt ℒ hN hNZ).out 4 1).mp hle
  omega

end TheoremTT

end Papers.arxiv_2309_05415
