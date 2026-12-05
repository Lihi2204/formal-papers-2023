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

public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Papers.arxiv_2303_15088.EpicenterCharacterization

/-!
# Generalized Heisenberg Direct-Product Decomposition for Class-Two Lie Superalgebras

Formalization of the generalized Heisenberg × abelian decomposition (`\label{the2.14}`,
lines 369–372) together with epicenter preservation under isomorphisms and abelian direct factors
in Section 1 of Ibrahem Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie
superalgebras of class two and skew-supersymmetric bilinear maps" (`arXiv:2303.15088`):

- `Iso.map_epicenter`: Lie superalgebra isomorphisms preserve `epicenter.{u}`.
- `epicenter_directProdGrading_abelian`: `Z^*(H × A) = Z^*(H) × {0}` for class-two nilpotent `H`
  and abelian `A` over a field of characteristic not `2`.
- `exists_iso_generalizedHeisenberg_prod_abelian` (`\label{the2.14}`): every finite-dimensional
  class-two nilpotent Lie superalgebra `(L, ℒ)` over a field of characteristic not `2` decomposes
  as `H × A` with `H` generalized Heisenberg, `A` abelian, `Z^*(L) ≅ Z^*(H)`,
  `dim L² = dim H²`, and `dim L = dim H + dim A`.

## Main declarations

- `Papers.«arxiv-2303.15088».Iso.map_epicenter`
- `Papers.«arxiv-2303.15088».epicenter_directProdGrading_abelian`
- `Papers.«arxiv-2303.15088».exists_iso_generalizedHeisenberg_prod_abelian`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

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

section GeneralizedHeisenbergDecomposition

/-- Lie superalgebra isomorphisms preserve the epicenter `epicenter.{u}`. -/
theorem Iso.map_epicenter
    {R : Type*} {L₁ L₂ : Type u} [CommRing R] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]
    (e : LieSuperalgebra.Equiv.{_, u, u} R ℒ₁ ℒ₂) :
    (epicenter.{u} ℒ₁).map e.toHom.toLinearMap = epicenter.{u} ℒ₂ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_epicenter_iff]
    intro E _ _ ℰ _ _ p hp
    have hp' : IsCentralExtension (e.symm.toHom.comp p) :=
      { surjective := fun x ↦ let ⟨c, hc⟩ := hp.surjective (e x); ⟨c, by
          rw [Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom, hc, e.symm_apply_apply]⟩
        ker_le_center := fun x hx ↦ hp.ker_le_center (p.mem_kerSubmodule_iff.mpr <| by
          have h0 : e.symm 0 = 0 := map_zero e.symm
          exact e.symm.injective (by
            rw [← LieSuperalgebra.Equiv.coe_toHom, ← Hom.comp_apply,
              (e.symm.toHom.comp p).mem_kerSubmodule_iff.mp hx, h0])) }
    rcases epicenter_le_map_center hp' hz with ⟨c, hcZ, hcz⟩
    have hcz' : e.symm (p c) = z := by
      simpa only [Hom.toLinearMap_apply, Hom.comp_apply,
        LieSuperalgebra.Equiv.coe_toHom] using hcz
    exact ⟨c, hcZ, e.symm.injective (hcz'.trans (e.symm_apply_apply z).symm)⟩
  · intro y hy
    have hy' : e.symm y ∈ epicenter.{u} ℒ₁ := by
      rw [mem_epicenter_iff]
      intro E _ _ ℰ _ _ p hp
      have hp' : IsCentralExtension (e.toHom.comp p) :=
        { surjective := fun x ↦ let ⟨c, hc⟩ := hp.surjective (e.symm x); ⟨c, by
            rw [Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom, hc, e.apply_symm_apply]⟩
          ker_le_center := fun x hx ↦ hp.ker_le_center (p.mem_kerSubmodule_iff.mpr <| by
            have h0 : e 0 = 0 := map_zero e
            exact e.injective (by
              rw [← LieSuperalgebra.Equiv.coe_toHom, ← Hom.comp_apply,
                (e.toHom.comp p).mem_kerSubmodule_iff.mp hx, h0])) }
      rcases epicenter_le_map_center hp' hy with ⟨c, hcZ, hcy⟩
      have hcy' : e (p c) = y := by
        simpa only [Hom.toLinearMap_apply, Hom.comp_apply,
          LieSuperalgebra.Equiv.coe_toHom] using hcy
      exact ⟨c, hcZ, e.injective (hcy'.trans (e.apply_symm_apply y).symm)⟩
    exact ⟨e.symm y, hy', by
      rw [Hom.toLinearMap_apply, LieSuperalgebra.Equiv.coe_toHom, e.apply_symm_apply]⟩

/-- For a finite-dimensional class-two nilpotent Lie superalgebra `(H, ℋ)` (`H : Type u`) and a
finite-dimensional abelian Lie superalgebra `(A, 𝒜)` (`A : Type u`) over a field of characteristic
`≠ 2`, `epicenter.{u} (directProdGrading ℋ 𝒜) = (epicenter.{u} ℋ).map (LinearMap.inl F H A)`. -/
theorem epicenter_directProdGrading_abelian
    {F : Type*} {H A : Type u} [Field F] [NeZero (2 : F)] [AddCommGroup H] [Module F H]
    [FiniteDimensional F H] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    {ℋ : ZMod 2 → Submodule F H} {𝒜 : ZMod 2 → Submodule F A}
    [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    [DirectSum.Decomposition 𝒜] [LieSuperalgebra F 𝒜]
    (hcl2 : IsNilpotentOfClassTwo ℋ) (hab : IsAbelian 𝒜) :
    let _ := decompositionDirectProdGrading ℋ 𝒜
    let _ := prod ℋ 𝒜
    epicenter.{u} (directProdGrading ℋ 𝒜) = (epicenter.{u} ℋ).map (LinearMap.inl F H A) := by
  let _ : DirectSum.Decomposition (directProdGrading ℋ 𝒜) := decompositionDirectProdGrading ℋ 𝒜
  let _ : LieSuperalgebra F (directProdGrading ℋ 𝒜) := prod ℋ 𝒜
  let ℒ := directProdGrading ℋ 𝒜
  refine le_antisymm ?_ ?_
  · have hcl2_prod : IsNilpotentOfClassTwo ℒ := by
      rw [isNilpotentOfClassTwo_iff] at hcl2 ⊢
      refine ⟨fun hbot ↦ hcl2.1 (eq_bot_iff.mpr (derivedSubmodule_le_iff ℋ |>.mpr fun x y ↦ ?_)),
        derivedSubmodule_le_iff ℒ |>.mpr fun x y ↦ (mem_centerSubmodule_iff ℒ).mpr fun z ↦ ?_⟩
      · have h0 : bracket ℒ (x, 0) (y, 0) = 0 := by
          rw [← Submodule.mem_bot F, ← hbot]; exact bracket_mem_derivedSubmodule ℒ _ _
        change (prod ℋ 𝒜).bracket (x, 0) (y, 0) = 0 at h0
        rw [prod_bracket_apply] at h0
        exact congrArg Prod.fst h0
      · change (prod ℋ 𝒜).bracket ((prod ℋ 𝒜).bracket x y) z = 0
        rw [prod_bracket_apply, prod_bracket_apply]
        exact Prod.ext ((mem_centerSubmodule_iff ℋ).mp (hcl2.2 (bracket_mem_derivedSubmodule ℋ
          x.1 y.1)) z.1) ((isAbelian_iff 𝒜).mp hab _ _)
    intro z hz
    have hzD := epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo hcl2_prod hz
    have hz2 : z.2 = 0 := by
      have hle : derivedSubmodule ℒ ≤ LinearMap.ker (LinearMap.snd F H A) :=
        (derivedSubmodule_le_iff ℒ).mpr fun x y ↦ by
          change ((prod ℋ 𝒜).bracket x y).2 = 0
          rw [prod_bracket_apply]; exact (isAbelian_iff 𝒜).mp hab x.2 y.2
      exact hle hzD
    have hz1 : z.1 ∈ epicenter.{u} ℋ := by
      rw [mem_epicenter_iff]
      intro E _ _ ℰ _ _ p hp
      let _ : DirectSum.Decomposition (directProdGrading ℰ 𝒜) := decompositionDirectProdGrading ℰ 𝒜
      let _ : LieSuperalgebra F (directProdGrading ℰ 𝒜) := prod ℰ 𝒜
      let p' : Hom _ (directProdGrading ℰ 𝒜) ℒ :=
        { toLinearMap := p.toLinearMap.prodMap LinearMap.id
          map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
            rw [add_zero]
            have hx' := mem_directProdGrading_iff.mp hx
            exact mem_directProdGrading_iff.mpr ⟨p.map_mem_grading hx'.1, hx'.2⟩
          map_bracket' := fun x y ↦ by
            change (p.toLinearMap.prodMap LinearMap.id) ((prod ℰ 𝒜).bracket x y) =
              (prod ℋ 𝒜).bracket ((p.toLinearMap.prodMap LinearMap.id) x)
                ((p.toLinearMap.prodMap LinearMap.id) y)
            rw [prod_bracket_apply, prod_bracket_apply]
            exact Prod.ext (p.map_bracket x.1 y.1) rfl }
      have hp' : IsCentralExtension p' :=
        { surjective := fun w ↦ let ⟨e, he⟩ := hp.surjective w.1; ⟨(e, w.2), Prod.ext he rfl⟩
          ker_le_center := fun x hx ↦ (mem_centerSubmodule_iff _).mpr fun y ↦ by
            have hqx := p'.mem_kerSubmodule_iff.mp hx
            change (prod ℰ 𝒜).bracket x y = 0
            rw [prod_bracket_apply]
            exact Prod.ext ((mem_centerSubmodule_iff ℰ).mp
              (hp.ker_le_center (p.mem_kerSubmodule_iff.mpr (congrArg Prod.fst hqx))) y.1)
              ((isAbelian_iff 𝒜).mp hab x.2 y.2) }
      rcases epicenter_le_map_center hp' hz with ⟨c, hcZ, hcz⟩
      refine ⟨c.1, (mem_centerSubmodule_iff ℰ).mpr fun e ↦ ?_, congrArg Prod.fst hcz⟩
      have hc0 := (mem_centerSubmodule_iff _).mp hcZ (e, 0)
      change (prod ℰ 𝒜).bracket c (e, 0) = 0 at hc0
      rw [prod_bracket_apply] at hc0
      exact congrArg Prod.fst hc0
    exact ⟨z.1, hz1, Prod.ext rfl hz2.symm⟩
  · rintro _ ⟨h, hh, rfl⟩
    rw [mem_epicenter_iff]
    intro E _ _ ℰ _ _ q hq
    let q₁ : Hom _ ℰ ℋ := (fst ℋ 𝒜).comp q
    let q₂ : Hom _ ℰ 𝒜 := (snd ℋ 𝒜).comp q
    have hq₁ : ∀ x, q₁ x = (q x).1 := fun x ↦ by rw [Hom.comp_apply, fst_apply]
    have hq₂ : ∀ x, q₂ x = (q x).2 := fun x ↦ by rw [Hom.comp_apply, snd_apply]
    let hE₀ := q₂.isGradedIdeal_kerSubmodule
    let _ : DirectSum.Decomposition (subGrading ℰ q₂.kerSubmodule) :=
      decompositionSubGrading ℰ hE₀.isGradedSubmodule
    let _ : LieSuperalgebra F (subGrading ℰ q₂.kerSubmodule) :=
      subalgebra ℰ hE₀.isGradedSubmodule fun x hx y _ ↦ hE₀.bracket_mem_left hx y
    let p₀ : Hom _ (subGrading ℰ q₂.kerSubmodule) ℋ :=
      { toLinearMap := q₁.toLinearMap.comp q₂.kerSubmodule.subtype
        map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
          rw [add_zero]; exact q₁.map_mem_grading hx
        map_bracket' := fun _ _ ↦ q₁.map_bracket _ _ }
    have hp₀ : IsCentralExtension p₀ :=
      { surjective := fun x ↦ by
          rcases hq.surjective (x, 0) with ⟨e, he⟩
          exact ⟨⟨e, q₂.mem_kerSubmodule_iff.mpr ((hq₂ e).trans (congrArg Prod.snd he))⟩,
            (hq₁ e).trans (congrArg Prod.fst he)⟩
        ker_le_center := fun x hx ↦ (mem_centerSubmodule_iff _).mpr fun y ↦ Subtype.ext <| by
          have hq1 : (q x.1).1 = 0 := (hq₁ x.1).symm.trans (p₀.mem_kerSubmodule_iff.mp hx)
          have hq2 : (q x.1).2 = 0 := (hq₂ x.1).symm.trans (q₂.mem_kerSubmodule_iff.mp x.2)
          exact (mem_centerSubmodule_iff ℰ).mp (hq.ker_le_center (q.mem_kerSubmodule_iff.mpr
            (Prod.ext hq1 hq2))) y.1 }
    rcases epicenter_le_map_center hp₀ hh with ⟨c₀, hc₀Z, hqc₀⟩
    have hhD : h ∈ derivedSubmodule ℋ :=
      epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo hcl2 hh
    rw [derivedSubmodule_def] at hhD
    have hex_d : ∃ d ∈ q₂.kerSubmodule, q d = (h, 0) ∧
        ∀ w ∈ q₁.kerSubmodule, bracket ℰ d w = 0 := by
      refine Submodule.span_induction ?_
        ⟨0, zero_mem _, map_zero q, fun _ _ ↦ by simp⟩
        (fun a b _ _ ⟨da, hda₀, hqa, hda₁⟩ ⟨db, hdb₀, hqb, hdb₁⟩ ↦
          ⟨da + db, add_mem hda₀ hdb₀, by rw [map_add, hqa, hqb, Prod.mk_add_mk, add_zero],
           fun w hw ↦ by rw [map_add, LinearMap.add_apply, hda₁ w hw, hdb₁ w hw, add_zero]⟩)
        (fun r a _ ⟨da, hda₀, hqa, hda₁⟩ ↦
          ⟨r • da, Submodule.smul_mem _ r hda₀,
            by rw [map_smul, hqa, Prod.smul_mk, smul_zero],
           fun w hw ↦ by rw [map_smul, LinearMap.smul_apply, hda₁ w hw, smul_zero]⟩) hhD
      rintro _ ⟨x, y, rfl⟩
      rcases hq.surjective (x, 0) with ⟨u, hu⟩
      rcases hq.surjective (y, 0) with ⟨v, hv⟩
      have hu₀ : u ∈ q₂.kerSubmodule :=
        q₂.mem_kerSubmodule_iff.mpr ((hq₂ u).trans (congrArg Prod.snd hu))
      have hv₀ : v ∈ q₂.kerSubmodule :=
        q₂.mem_kerSubmodule_iff.mpr ((hq₂ v).trans (congrArg Prod.snd hv))
      refine ⟨bracket ℰ u v, hE₀.bracket_mem_right u hv₀, ?_, fun w hw ↦ ?_⟩
      · rw [q.map_bracket, hu, hv, prod_bracket_apply, (isAbelian_iff 𝒜).mp hab 0 0]
      have hhom : ∀ {i j k : ZMod 2} {a b c : E},
          a ∈ ℰ i → b ∈ ℰ j → c ∈ ℰ k → a ∈ q₂.kerSubmodule → b ∈ q₂.kerSubmodule →
          c ∈ q₁.kerSubmodule → bracket ℰ (bracket ℰ a b) c = 0 := by
        intro i j k a b c ha hb hc ha₀ hb₀ hc₁
        have hbcZ : bracket ℰ b c ∈ centerSubmodule ℰ := hq.ker_le_center <| by
          rw [Hom.mem_kerSubmodule_iff, q.map_bracket]
          change (prod ℋ 𝒜).bracket (q b) (q c) = 0
          rw [prod_bracket_apply]
          exact Prod.ext
            (by dsimp only; rw [← hq₁ c, q₁.mem_kerSubmodule_iff.mp hc₁, map_zero]; rfl)
            (by
              dsimp only
              rw [← hq₂ b, q₂.mem_kerSubmodule_iff.mp hb₀, map_zero, LinearMap.zero_apply]; rfl)
        have hacZ : bracket ℰ a c ∈ centerSubmodule ℰ := hq.ker_le_center <| by
          rw [Hom.mem_kerSubmodule_iff, q.map_bracket]
          change (prod ℋ 𝒜).bracket (q a) (q c) = 0
          rw [prod_bracket_apply]
          exact Prod.ext
            (by dsimp only; rw [← hq₁ c, q₁.mem_kerSubmodule_iff.mp hc₁, map_zero]; rfl)
            (by
              dsimp only
              rw [← hq₂ a, q₂.mem_kerSubmodule_iff.mp ha₀, map_zero, LinearMap.zero_apply]; rfl)
        have hjac := eq_sub_of_add_eq (bracket_jacobi c ha hb).symm
        rw [hjac, bracket_eq_zero_of_mem_center_right ℰ a hbcZ,
          bracket_eq_zero_of_mem_center_right ℰ b hacZ, smul_zero, sub_self]
      rw [← proj_zero_add_proj_one ℰ u, ← proj_zero_add_proj_one ℰ v, ← proj_zero_add_proj_one ℰ w]
      simp only [map_add, LinearMap.add_apply,
        hhom (proj_mem ℰ _ _) (proj_mem ℰ _ _) (proj_mem ℰ _ _)
          (hE₀.isGradedSubmodule _ _ hu₀) (hE₀.isGradedSubmodule _ _ hv₀)
          (q₁.isGradedIdeal_kerSubmodule.isGradedSubmodule _ _ hw), add_zero]
    rcases hex_d with ⟨d, _, hqd, hd₁⟩
    have hdiffZ : d - c₀.1 ∈ centerSubmodule ℰ := hq.ker_le_center <| by
      rw [Hom.mem_kerSubmodule_iff, map_sub, hqd]
      have hc₀1 : (q c₀.1).1 = h := (hq₁ c₀.1).symm.trans hqc₀
      have hc₀2 : (q c₀.1).2 = 0 := (hq₂ c₀.1).symm.trans (q₂.mem_kerSubmodule_iff.mp c₀.2)
      rw [show q c₀.1 = (h, 0) from Prod.ext hc₀1 hc₀2, sub_self]
    refine ⟨d, (mem_centerSubmodule_iff ℰ).mpr fun e ↦ ?_, hqd⟩
    rcases hq.surjective ((q e).1, 0) with ⟨e₀, he₀⟩
    have he₀_mem : e₀ ∈ q₂.kerSubmodule :=
      q₂.mem_kerSubmodule_iff.mpr ((hq₂ e₀).trans (congrArg Prod.snd he₀))
    have he₁_mem : e - e₀ ∈ q₁.kerSubmodule := by
      rw [q₁.mem_kerSubmodule_iff, map_sub, hq₁ e, hq₁ e₀]
      exact sub_eq_zero.mpr (congrArg Prod.fst he₀).symm
    have hd₀ : bracket ℰ d e₀ = 0 := by
      rw [← sub_add_cancel d c₀.1, map_add, LinearMap.add_apply,
        bracket_eq_zero_of_mem_center_left ℰ hdiffZ e₀, zero_add]
      exact congrArg Subtype.val ((mem_centerSubmodule_iff _).mp hc₀Z ⟨e₀, he₀_mem⟩)
    rw [← add_sub_cancel e₀ e, map_add, hd₀, hd₁ (e - e₀) he₁_mem, add_zero]

/-- **Theorem 1.14 (`\label{the2.14}`)**: Every finite-dimensional class-two nilpotent Lie
superalgebra `(L, ℒ)` over a field of characteristic `≠ 2` decomposes as a direct product of a
generalized Heisenberg Lie superalgebra `(H, ℋ)` and an abelian Lie superalgebra `(A, 𝒜)` with
`Z^*(L) ≅ Z^*(H)`, `dim Z^*(L) = dim Z^*(H)`, `dim L² = dim H²`, and `dim L = dim H + dim A`. -/
theorem exists_iso_generalizedHeisenberg_prod_abelian
    {F : Type*} {L : Type u} [Field F] [NeZero (2 : F)] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hcl2 : IsNilpotentOfClassTwo ℒ) :
    ∃ (H A : Type u) (_ : AddCommGroup H) (_ : Module F H)
      (_ : AddCommGroup A) (_ : Module F A)
      (ℋ : ZMod 2 → Submodule F H) (𝒜 : ZMod 2 → Submodule F A)
      (dH : DirectSum.Decomposition ℋ) (lh : @LieSuperalgebra F H _ _ _ ℋ dH)
      (dA : DirectSum.Decomposition 𝒜) (la : @LieSuperalgebra F A _ _ _ 𝒜 dA),
      let _ := dH
      let _ := lh
      let _ := dA
      let _ := la
      let _ := decompositionDirectProdGrading ℋ 𝒜
      let _ := prod ℋ 𝒜
      ∃ (e : LieSuperalgebra.Equiv.{_, u, u} F ℒ (directProdGrading ℋ 𝒜)),
        IsGeneralizedHeisenberg ℋ ∧
        IsAbelian 𝒜 ∧
        FiniteDimensional F A ∧
        (epicenter.{u} ℒ).map e.toHom.toLinearMap = epicenter.{u} (directProdGrading ℋ 𝒜) ∧
        epicenter.{u} (directProdGrading ℋ 𝒜) = (epicenter.{u} ℋ).map (LinearMap.inl F H A) ∧
        Module.finrank F (epicenter.{u} ℒ) = Module.finrank F (epicenter.{u} ℋ) ∧
        Module.finrank F (derivedSubmodule ℒ) = Module.finrank F (derivedSubmodule ℋ) ∧
        Module.finrank F L = Module.finrank F H + Module.finrank F A := by
  let D := derivedSubmodule ℒ
  let Z := centerSubmodule ℒ
  have hDZ : D ≤ Z := derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo hcl2
  let D_i (i : ZMod 2) : Submodule F ↥(ℒ i) := D.comap (ℒ i).subtype
  let Z_i (i : ZMod 2) : Submodule F ↥(ℒ i) := Z.comap (ℒ i).subtype
  have hDZ_i : ∀ i, D_i i ≤ Z_i i := fun _ _ hx ↦ hDZ hx
  choose A_i hA_i using fun i : ZMod 2 ↦ Submodule.exists_isCompl ((D_i i).comap (Z_i i).subtype)
  let B_i (i : ZMod 2) : Submodule F ↥(ℒ i) := (A_i i).map (Z_i i).subtype
  choose W_i hW_i using fun i : ZMod 2 ↦ Submodule.exists_isCompl (Z_i i)
  have hZ_eq : ∀ i, D_i i ⊔ B_i i = Z_i i := fun i ↦ by
    refine le_antisymm (sup_le (hDZ_i i) (Submodule.map_subtype_le _ _)) fun z hz ↦ ?_
    rcases Submodule.mem_sup.mp ((hA_i i).sup_eq_top ▸ Submodule.mem_top : (⟨z, hz⟩ : ↥(Z_i i)) ∈ _)
      with ⟨d, hd, a, ha, hda⟩
    exact Submodule.mem_sup.mpr ⟨d.1, hd, a.1, ⟨a, ha, rfl⟩, congrArg Subtype.val hda⟩
  have hDB_disj : ∀ i, Disjoint (D_i i) (B_i i) := fun i ↦
    disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxD, a, haA, hax⟩ ↦ by
      have hmem : a ∈ (D_i i).comap (Z_i i).subtype ⊓ A_i i :=
        ⟨show (Z_i i).subtype a ∈ D_i i by rw [hax]; exact hxD, haA⟩
      rw [(hA_i i).inf_eq_bot, Submodule.mem_bot] at hmem
      simp [← hax, hmem])
  let H_sub : Submodule F L :=
    (D_i 0 ⊔ W_i 0).map (ℒ 0).subtype ⊔ (D_i 1 ⊔ W_i 1).map (ℒ 1).subtype
  let A_sub : Submodule F L := (B_i 0).map (ℒ 0).subtype ⊔ (B_i 1).map (ℒ 1).subtype
  have hA_le_Z : A_sub ≤ Z := sup_le
    (by rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact a.2)
    (by rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact a.2)
  have hD_le_H : D ≤ H_sub := fun d hd ↦ by
    rw [← proj_zero_add_proj_one ℒ d]
    exact Submodule.add_mem_sup
      ⟨⟨proj ℒ 0 d, proj_mem ℒ 0 d⟩, Submodule.mem_sup_left
        (isGradedSubmodule_derivedSubmodule ℒ 0 d hd), rfl⟩
      ⟨⟨proj ℒ 1 d, proj_mem ℒ 1 d⟩, Submodule.mem_sup_left
        (isGradedSubmodule_derivedSubmodule ℒ 1 d hd), rfl⟩
  have hsup_graded : ∀ (P₀ : Submodule F ↥(ℒ 0)) (P₁ : Submodule F ↥(ℒ 1)),
      IsGradedSubmodule ℒ (P₀.map (ℒ 0).subtype ⊔ P₁.map (ℒ 1).subtype) := by
    intro P₀ P₁ i x hx
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, rfl⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [map_add, Submodule.coe_subtype, proj_of_mem_same ℒ u₀.2,
        proj_of_mem_ne ℒ u₁.2 (by decide : (1 : ZMod 2) ≠ 0), add_zero]
      exact Submodule.mem_sup_left ⟨u₀, hu₀, rfl⟩
    · simp only [map_add, Submodule.coe_subtype,
        proj_of_mem_ne ℒ u₀.2 (by decide : (0 : ZMod 2) ≠ 1),
        proj_of_mem_same ℒ u₁.2, zero_add]
      exact Submodule.mem_sup_right ⟨u₁, hu₁, rfl⟩
  have hH_graded : IsGradedSubmodule ℒ H_sub := hsup_graded _ _
  have hA_graded : IsGradedSubmodule ℒ A_sub := hsup_graded _ _
  have hDW_disj_B : ∀ {i : ZMod 2} {u v : ↥(ℒ i)},
      u ∈ D_i i ⊔ W_i i → v ∈ B_i i → u = v → u = 0 := by
    intro i u v hu hv heq
    rcases Submodule.mem_sup.mp hu with ⟨d, hd, w, hw, rfl⟩
    have hw0 : w = 0 := (Submodule.mem_bot F).mp <| by
      rw [← (hW_i i).inf_eq_bot]
      have hsum : d + w ∈ Z_i i := heq ▸ (hZ_eq i ▸ Submodule.mem_sup_right hv)
      exact ⟨by simpa using Submodule.sub_mem _ hsum (hDZ_i i hd), hw⟩
    rw [hw0, add_zero] at heq ⊢
    exact (Submodule.mem_bot _).mp ((hDB_disj i).le_bot ⟨hd, heq ▸ hv⟩)
  have hHA : IsCompl H_sub A_sub := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxH, hxA⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun l _ ↦ ?_)⟩
    · rcases Submodule.mem_sup.mp hxH with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, hux⟩
      rcases Submodule.mem_sup.mp hxA with ⟨_, ⟨v₀, hv₀, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, hvx⟩
      have heq0 : u₀ = v₀ := Subtype.ext <| by
        have hp := congrArg (proj ℒ 0) (hux.trans hvx.symm)
        simpa [proj_of_mem_same ℒ u₀.2,
          proj_of_mem_ne ℒ u₁.2 (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_same ℒ v₀.2,
          proj_of_mem_ne ℒ v₁.2 (by decide : (1 : ZMod 2) ≠ 0)] using hp
      have heq1 : u₁ = v₁ := Subtype.ext <| by
        have hp := congrArg (proj ℒ 1) (hux.trans hvx.symm)
        simpa [proj_of_mem_ne ℒ u₀.2 (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_same ℒ u₁.2,
          proj_of_mem_ne ℒ v₀.2 (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_same ℒ v₁.2] using hp
      rw [← hux, hDW_disj_B hu₀ hv₀ heq0, hDW_disj_B hu₁ hv₁ heq1]; simp
    · have hl_i : ∀ i : ZMod 2, (⟨proj ℒ i l, proj_mem ℒ i l⟩ : ↥(ℒ i)) ∈ (D_i i ⊔ W_i i) ⊔ B_i i :=
        fun i ↦ by rw [sup_right_comm, hZ_eq i, (hW_i i).sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp (hl_i 0) with ⟨h₀, hh₀, a₀, ha₀, h0⟩
      rcases Submodule.mem_sup.mp (hl_i 1) with ⟨h₁, hh₁, a₁, ha₁, h1⟩
      have hl0 : proj ℒ 0 l = h₀.1 + a₀.1 := (congrArg Subtype.val h0).symm
      have hl1 : proj ℒ 1 l = h₁.1 + a₁.1 := (congrArg Subtype.val h1).symm
      rw [← proj_zero_add_proj_one ℒ l, hl0, hl1, add_add_add_comm]
      have h0H : h₀.1 ∈ (D_i 0 ⊔ W_i 0).map (ℒ 0).subtype := ⟨h₀, hh₀, rfl⟩
      have h1H : h₁.1 ∈ (D_i 1 ⊔ W_i 1).map (ℒ 1).subtype := ⟨h₁, hh₁, rfl⟩
      have h0A : a₀.1 ∈ (B_i 0).map (ℒ 0).subtype := ⟨a₀, ha₀, rfl⟩
      have h1A : a₁.1 ∈ (B_i 1).map (ℒ 1).subtype := ⟨a₁, ha₁, rfl⟩
      have hmemH : h₀.1 + h₁.1 ∈ H_sub := Submodule.add_mem_sup h0H h1H
      have hmemA : a₀.1 + a₁.1 ∈ A_sub := Submodule.add_mem_sup h0A h1A
      exact Submodule.add_mem_sup hmemH hmemA
  let ℋ := subGrading ℒ H_sub
  let 𝒜 := subGrading ℒ A_sub
  let _ : DirectSum.Decomposition ℋ := decompositionSubGrading ℒ hH_graded
  let _ : DirectSum.Decomposition 𝒜 := decompositionSubGrading ℒ hA_graded
  let _ : LieSuperalgebra F ℋ :=
    subalgebra ℒ hH_graded fun x _ y _ ↦ hD_le_H (bracket_mem_derivedSubmodule ℒ x y)
  let _ : LieSuperalgebra F 𝒜 :=
    subalgebra ℒ hA_graded fun x _ y hy ↦ by
      rw [bracket_eq_zero_of_mem_center_right ℒ x (hA_le_Z hy)]; exact zero_mem A_sub
  let _ : DirectSum.Decomposition (directProdGrading ℋ 𝒜) := decompositionDirectProdGrading ℋ 𝒜
  let _ : LieSuperalgebra F (directProdGrading ℋ 𝒜) := prod ℋ 𝒜
  let linEquiv := (Submodule.prodEquivOfIsCompl H_sub A_sub hHA).symm
  let e : LieSuperalgebra.Equiv.{_, u, u} F ℒ (directProdGrading ℋ 𝒜) :=
    { toLinearEquiv := linEquiv
      map_mem' := fun i l hl ↦ by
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
        exact mem_directProdGrading_iff.mpr ⟨hbi _ h0, hbi _ h1⟩
      map_bracket' := fun x y ↦ by
        apply linEquiv.symm.injective
        change linEquiv.symm (linEquiv (bracket ℒ x y)) =
          linEquiv.symm (bracket (directProdGrading ℋ 𝒜) (linEquiv x) (linEquiv y))
        rw [linEquiv.symm_apply_apply]
        have hx : (linEquiv x).1.1 + (linEquiv x).2.1 = x :=
          (Submodule.coe_prodEquivOfIsCompl' H_sub A_sub hHA (linEquiv x)).symm.trans
            ((Submodule.prodEquivOfIsCompl H_sub A_sub hHA).apply_symm_apply x)
        have hy : (linEquiv y).1.1 + (linEquiv y).2.1 = y :=
          (Submodule.coe_prodEquivOfIsCompl' H_sub A_sub hHA (linEquiv y)).symm.trans
            ((Submodule.prodEquivOfIsCompl H_sub A_sub hHA).apply_symm_apply y)
        have hsymm_eq : ∀ p : ↥H_sub × ↥A_sub,
            linEquiv.symm p = p.1.1 + p.2.1 :=
          fun p ↦ Submodule.coe_prodEquivOfIsCompl' H_sub A_sub hHA p
        rw [hsymm_eq]
        change bracket ℒ x y = ((prod ℋ 𝒜).bracket (linEquiv x) (linEquiv y)).1.1 +
          ((prod ℋ 𝒜).bracket (linEquiv x) (linEquiv y)).2.1
        rw [prod_bracket_apply,
          show (bracket ℋ (linEquiv x).1 (linEquiv y).1 : L) =
            bracket ℒ (linEquiv x).1.1 (linEquiv y).1.1 from rfl,
          show (bracket 𝒜 (linEquiv x).2 (linEquiv y).2 : L) =
            bracket ℒ (linEquiv x).2.1 (linEquiv y).2.1 from rfl,
          bracket_eq_zero_of_mem_center_right ℒ (linEquiv x).2.1 (hA_le_Z (linEquiv y).2.2),
          add_zero]
        nth_rw 1 [← hx, ← hy]
        simp only [map_add, LinearMap.add_apply,
          bracket_eq_zero_of_mem_center_left ℒ (hA_le_Z (linEquiv x).2.2),
          bracket_eq_zero_of_mem_center_right ℒ _ (hA_le_Z (linEquiv y).2.2), add_zero] }
  have hab_A : IsAbelian 𝒜 := (isAbelian_iff 𝒜).mpr fun a₁ a₂ ↦ Subtype.ext <|
    bracket_eq_zero_of_mem_center_right ℒ a₁.1 (hA_le_Z a₂.2)
  have hcl2_H : IsNilpotentOfClassTwo ℋ := by
    rw [isNilpotentOfClassTwo_iff]
    refine ⟨?_, ?_⟩
    · intro hbot
      apply ((isNilpotentOfClassTwo_iff ℒ).mp hcl2).1
      rw [eq_bot_iff, derivedSubmodule_le_iff]
      intro x y
      rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : x ∈ H_sub ⊔ A_sub) with
        ⟨hx, hhx, ax, hax, rfl⟩
      rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : y ∈ H_sub ⊔ A_sub) with
        ⟨hy, hhy, ay, hay, rfl⟩
      have h0 : bracket ℋ ⟨hx, hhx⟩ ⟨hy, hhy⟩ = 0 := by
        rw [← Submodule.mem_bot F, ← hbot]; exact bracket_mem_derivedSubmodule ℋ _ _
      simp only [Submodule.mem_bot, map_add, LinearMap.add_apply,
        bracket_eq_zero_of_mem_center_left ℒ (hA_le_Z hax),
        bracket_eq_zero_of_mem_center_right ℒ _ (hA_le_Z hay), add_zero]
      exact congrArg Subtype.val h0
    · exact (derivedSubmodule_le_iff ℋ).mpr fun u v ↦ (mem_centerSubmodule_iff ℋ).mpr fun w ↦
        Subtype.ext ((mem_centerSubmodule_iff ℒ).mp
          (hDZ (bracket_mem_derivedSubmodule ℒ u.1 v.1)) w.1)
  have hHeis : IsGeneralizedHeisenberg ℋ := by
    rw [isGeneralizedHeisenberg_iff]
    refine ⟨inferInstance, le_antisymm ?_ ((isNilpotentOfClassTwo_iff ℋ).mp hcl2_H).2⟩
    intro u huZ
    have huZL : u.1 ∈ Z := (mem_centerSubmodule_iff ℒ).mpr fun l ↦ by
      rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : l ∈ H_sub ⊔ A_sub) with
        ⟨h, hhH, a, haA, rfl⟩
      rw [map_add, bracket_eq_zero_of_mem_center_right ℒ u.1 (hA_le_Z haA), add_zero]
      exact congrArg Subtype.val ((mem_centerSubmodule_iff ℋ).mp huZ ⟨h, hhH⟩)
    have hv_D : ∀ {i : ZMod 2} {v : ↥(ℒ i)},
        v ∈ D_i i ⊔ W_i i → (v : L) ∈ Z → v ∈ D_i i := by
      intro i v hv hvZ
      rcases Submodule.mem_sup.mp hv with ⟨d, hd, w, hw, rfl⟩
      have hw0 : w = 0 := (Submodule.mem_bot F).mp <| by
        rw [← (hW_i i).inf_eq_bot]
        refine ⟨?_, hw⟩
        change (w : L) ∈ Z
        have hdZ : (d : L) ∈ Z := hDZ hd
        have hdwZ : (d : L) + (w : L) ∈ Z := by
          simpa only [Submodule.coe_add,
            proj_of_mem_same ℒ (Submodule.add_mem (ℒ i) d.2 w.2)] using
            isGradedSubmodule_centerSubmodule ℒ i (d + w : ↥(ℒ i)) hvZ
        simpa using Submodule.sub_mem Z hdwZ hdZ
      rwa [hw0, add_zero]
    have huD : u.1 ∈ D := by
      rcases Submodule.mem_sup.mp u.2 with ⟨_, ⟨v₀, hv₀, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, hvu⟩
      have hv₀Z : (v₀ : L) ∈ Z := by
        have hp := isGradedSubmodule_centerSubmodule ℒ 0 _ (hvu ▸ huZL)
        rw [map_add, Submodule.coe_subtype, Submodule.coe_subtype,
          proj_of_mem_same ℒ v₀.2, proj_of_mem_ne ℒ v₁.2 (by decide : (1 : ZMod 2) ≠ 0),
          add_zero] at hp
        exact hp
      have hv₁Z : (v₁ : L) ∈ Z := by
        have hp := isGradedSubmodule_centerSubmodule ℒ 1 _ (hvu ▸ huZL)
        rw [map_add, Submodule.coe_subtype, Submodule.coe_subtype,
          proj_of_mem_ne ℒ v₀.2 (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_same ℒ v₁.2, zero_add] at hp
        exact hp
      rw [← hvu]; exact add_mem (hv_D hv₀ hv₀Z) (hv_D hv₁ hv₁Z)
    have hD_map : D ≤ (derivedSubmodule ℋ).map H_sub.subtype := by
      rw [derivedSubmodule_le_iff]
      intro x y
      rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : x ∈ H_sub ⊔ A_sub) with
        ⟨hx, hhx, ax, hax, rfl⟩
      rcases Submodule.mem_sup.mp (hHA.sup_eq_top ▸ Submodule.mem_top : y ∈ H_sub ⊔ A_sub) with
        ⟨hy, hhy, ay, hay, rfl⟩
      refine ⟨bracket ℋ ⟨hx, hhx⟩ ⟨hy, hhy⟩, bracket_mem_derivedSubmodule ℋ _ _, ?_⟩
      dsimp only [Submodule.coe_subtype]
      rw [show (bracket ℋ ⟨hx, hhx⟩ ⟨hy, hhy⟩ : L) = bracket ℒ hx hy from rfl]
      simp only [map_add, LinearMap.add_apply,
        bracket_eq_zero_of_mem_center_left ℒ (hA_le_Z hax),
        bracket_eq_zero_of_mem_center_right ℒ _ (hA_le_Z hay), add_zero]
    rcases hD_map huD with ⟨d, hd, hdu⟩
    rwa [← Subtype.ext hdu]
  have hepi_map := Iso.map_epicenter e
  have hepi_prod := epicenter_directProdGrading_abelian hcl2_H hab_A
  refine ⟨↥H_sub, ↥A_sub, inferInstance, inferInstance, inferInstance, inferInstance,
    ℋ, 𝒜, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  dsimp only
  refine ⟨e, hHeis, hab_A, inferInstance, hepi_map, hepi_prod, ?_, ?_, ?_⟩
  · have h1 := (Submodule.equivMapOfInjective e.toHom.toLinearMap e.injective
      (epicenter.{u} ℒ)).finrank_eq
    have h2 := (Submodule.equivMapOfInjective (LinearMap.inl F ↥H_sub ↥A_sub)
      LinearMap.inl_injective (epicenter.{u} ℋ)).finrank_eq
    rw [hepi_map, hepi_prod] at h1
    exact h1.trans h2.symm
  · have hD_eq : (derivedSubmodule ℒ).map e.toHom.toLinearMap =
        (derivedSubmodule ℋ).map (LinearMap.inl F ↥H_sub ↥A_sub) := by
      rw [e.toHom.map_derivedSubmodule_eq_of_surjective e.surjective]
      refine le_antisymm ?_ ?_
      · rw [derivedSubmodule_le_iff]
        intro p₁ p₂
        change (prod ℋ 𝒜).bracket p₁ p₂ ∈ _
        rw [prod_bracket_apply]
        exact ⟨bracket ℋ p₁.1 p₂.1, bracket_mem_derivedSubmodule ℋ _ _,
          Prod.ext rfl ((isAbelian_iff 𝒜).mp hab_A p₁.2 p₂.2).symm⟩
      · rintro _ ⟨d, hd, rfl⟩
        rw [derivedSubmodule_def] at hd
        refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hd
        rintro _ ⟨h₁, h₂, rfl⟩
        have heq : LinearMap.inl F ↥H_sub ↥A_sub (bracket ℋ h₁ h₂) =
            bracket (directProdGrading ℋ 𝒜) (h₁, 0) (h₂, 0) := by
          change (bracket ℋ h₁ h₂, (0 : ↥A_sub)) = (prod ℋ 𝒜).bracket (h₁, 0) (h₂, 0)
          rw [prod_bracket_apply]; exact Prod.ext rfl (by simp)
        rw [heq]
        exact bracket_mem_derivedSubmodule _ _ _
    have h1 := (Submodule.equivMapOfInjective e.toHom.toLinearMap e.injective
      (derivedSubmodule ℒ)).finrank_eq
    have h2 := (Submodule.equivMapOfInjective (LinearMap.inl F ↥H_sub ↥A_sub)
      LinearMap.inl_injective (derivedSubmodule ℋ)).finrank_eq
    rw [hD_eq] at h1
    exact h1.trans h2.symm
  · rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod]

end GeneralizedHeisenbergDecomposition

end Papers.arxiv_2303_15088
