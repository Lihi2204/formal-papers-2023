module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Groupoid Morphisms and Cotranslations

Algebraic foundations of groupoids, groupoid morphisms, cotranslations, and discrete
nonautonomous difference equations on groups, formalizing Section 3 of Néstor Jara,
*Groupoid morphisms as an algebraic structure for nonautonomous dynamics* (`arXiv:2306.17655`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_17655`:
* **Groupoids & morphisms**: `unitsSpace`, `unitsSpace_eq_identities`, `williams_assoc`,
  `williams_inv_inv`, `williams_identity`, `ofWilliams`, `pathsPartialGroupoid`,
  `nontrivial_pathsPartialGroupoid_real`, `actionPartialGroupoid`, `leftTranslationGroupoid`,
  `leftTranslationGroupoid_not_comm`, `isHom_map_mem_unitsSpace`, `hom_map_inv`,
  `hom_map_isIdentity`, `hom_map_mem_unitsSpace`.
* **Cotranslations & presentations**: `IsCotranslation`, `isCotranslation_iff_isHom_ofGroup`,
  `IsAddCotranslation`, `isCotranslation_const_left`, `cotranslationInv`,
  `IsCotranslation.apply_one`, `IsCotranslation.inv_eq`, `IsCotranslation.mul_commuting_hom`,
  `IsAutonomousCotranslation`, `isAutonomousCotranslation_iff`, `intAddCotranslationOfMap`,
  `intAddCotranslationEquiv`, `intCotranslationEquiv`, `differenceEq_iff_intAddCotranslation`,
  `freeGroupOfList`, `posRelEval`, `PreservesPositiveRelations`, `CocycleGroup`, `cocycleEval`,
  `PreservesGroupRelations`, `preservesPositiveRelationsEquiv`, `preservesGroupRelationsEquiv`,
  `preservesGroupRelationsPresentedGroupEquiv`, `multivariableDifferenceEq_iff_cotranslation`,
  `zmod2_presentation_surj_and_ker`, `badIntProdMaps_not_cotranslation`,
  `intProd_commutator_presentation_and_failure`.

## Source correspondence & errata

* `main.tex` (§3, lines 283–358, 411–517): Def. 3.1 (`unitsSpace`),
  Ex. 3.2 (`pathsPartialGroupoid`), Ex. 3.3 (`actionPartialGroupoid`, `leftTranslationGroupoid`),
  Def. 3.4 (`hom_map_*`), Ex. 3.5, Def. 3.7 (`IsCotranslation`), Not. 3.10 &
  Lem. 3.11 (, `cotranslationInv`), Prop. 3.12, Def. 3.14 & Prop. 3.15, Prop. 3.16
  (`intAddCotranslationEquiv`), Def. 3.17 & Prop. 3.18 (`PreservesPositiveRelations`,
  `PreservesGroupRelations`, `ℤ × ℤ` counterexample).
* Errata: Def. 3.17 / Prop. 3.18 require surjectivity of `FreeGroup.lift ξ` and the positive
  relators to normally generate `MonoidHom.ker (FreeGroup.lift ξ)` (otherwise `ℤ × ℤ` fails;
  see `badIntProdMaps_not_cotranslation` and `intProd_commutator_presentation_and_failure`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2306_17655

open CategoryTheory

/-! ### Williams Groupoids and Unit Space -/

section Williams
open CategoryTheory.PartialGroupoid
variable {G : Type u} (𝒢 : PartialGroupoid G)
/-- The Williams units space `𝒢⁽⁰⁾ = {η | η = η⁻¹ ∧ η • η = η}` of a partial groupoid. -/
def unitsSpace : Set G := {η : G | η = 𝒢.inv η ∧ 𝒢.mul? η η = some η}
/-- Definitional equality for `unitsSpace`. -/
lemma unitsSpace_def : unitsSpace 𝒢 = {η : G | η = 𝒢.inv η ∧ 𝒢.mul? η η = some η} := rfl
/-- Membership characterization for `unitsSpace`. -/
lemma mem_unitsSpace_iff {η : G} : η ∈ unitsSpace 𝒢 ↔ η = 𝒢.inv η ∧ 𝒢.mul? η η = some η :=
  Iff.rfl
/-- Williams's units space coincides with `PartialGroupoid.identities`. -/
@[simp, grind =] theorem unitsSpace_eq_identities : unitsSpace 𝒢 = 𝒢.identities := by
  ext η; rw [mem_identities_iff, 𝒢.isIdentity_iff_mul?_self_eq_some]
  refine ⟨fun h ↦ h.2, fun h ↦ ?_⟩
  exact ⟨(𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_iff_mul?_self_eq_some.mpr h)).symm, h⟩
/-- Williams axiom (i) (associativity) holds for every `PartialGroupoid`. -/
theorem williams_assoc {η ξ ζ : G} (h₁ : 𝒢.Comp η ξ) (h₂ : 𝒢.Comp ξ ζ) :
    𝒢.Comp (𝒢.mul η ξ h₁) ζ ∧ 𝒢.Comp η (𝒢.mul ξ ζ h₂) ∧
      𝒢.mul (𝒢.mul η ξ h₁) ζ (𝒢.comp_mul_left h₁ h₂) =
        𝒢.mul η (𝒢.mul ξ ζ h₂) (𝒢.comp_mul_right h₁ h₂) :=
  ⟨𝒢.comp_mul_left h₁ h₂, 𝒢.comp_mul_right h₁ h₂, (𝒢.mul_assoc h₁ h₂).symm⟩
/-- Williams axiom (ii) (involution) holds for every `PartialGroupoid`. -/
theorem williams_inv_inv (η : G) : 𝒢.inv (𝒢.inv η) = η := 𝒢.inv_inv η
/-- Williams axiom (iii) (inverse and identity cancellation) holds for every `PartialGroupoid`. -/
theorem williams_identity (η : G) :
    𝒢.Comp η (𝒢.inv η) ∧ ∀ {ξ : G} (h : 𝒢.Comp η ξ),
      𝒢.mul? (𝒢.inv η) (𝒢.mul η ξ h) = some ξ ∧ 𝒢.mul? (𝒢.mul η ξ h) (𝒢.inv ξ) = some η :=
  ⟨𝒢.comp_self_inv η, fun h ↦ ⟨𝒢.mul?_inv_mul_left h, 𝒢.mul?_mul_inv_right h⟩⟩
/-- Construct a `PartialGroupoid` from data satisfying Williams's axioms (i)–(iii). -/
def ofWilliams (mul? : G → G → Option G) (inv : G → G)
    (hassoc : ∀ η ξ ζ : G, (mul? η ξ).isSome → (mul? ξ ζ).isSome →
      ((mul? ξ ζ).bind (mul? η ·)).isSome ∧
      (mul? ξ ζ).bind (mul? η ·) = (mul? η ξ).bind (mul? · ζ))
    (hinv : ∀ η : G, inv (inv η) = η) (hcomp_inv : ∀ η : G, (mul? η (inv η)).isSome)
    (hcancel_l : ∀ η ξ : G, (mul? η ξ).isSome → (mul? η ξ).bind (mul? (inv η) ·) = some ξ)
    (hcancel_r : ∀ η ξ : G, (mul? η ξ).isSome → (mul? η ξ).bind (mul? · (inv ξ)) = some η) :
    PartialGroupoid G := ofRenaultGroupoid ⟨mul?, inv, hinv, hassoc,
  fun η ↦ by simpa [hinv η] using hcomp_inv (inv η), hcancel_l, hcomp_inv, hcancel_r⟩
/-- Multiplication in `ofWilliams` coincides with `mul?`. -/
@[simp, grind =] lemma ofWilliams_mul? (mul? : G → G → Option G) (inv : G → G)
    (hassoc hinv hcomp_inv hcancel_l hcancel_r) (g h : G) :
    (ofWilliams mul? inv hassoc hinv hcomp_inv hcancel_l hcancel_r).mul? g h = mul? g h := rfl
/-- Inversion in `ofWilliams` coincides with `inv`. -/
@[simp, grind =] lemma ofWilliams_inv (mul? : G → G → Option G) (inv : G → G)
    (hassoc hinv hcomp_inv hcancel_l hcancel_r) (g : G) :
    (ofWilliams mul? inv hassoc hinv hcomp_inv hcancel_l hcancel_r).inv g = inv g :=
  ofRenaultGroupoid_inv _ g
end Williams

/-! ### Paths Groupoid (Fundamental Groupoid) -/

section PathsGroupoid
open CategoryTheory.PartialGroupoid
variable (T : Type u) [TopologicalSpace T]
/-- The partial groupoid of path homotopy classes on `T`, via `ofCatGroupoid`. -/
noncomputable def pathsPartialGroupoid : PartialGroupoid (Σ x y : FundamentalGroupoid T, x ⟶ y) :=
  PartialGroupoid.ofCatGroupoid (FundamentalGroupoid T)
/-- Definitional equality for `pathsPartialGroupoid`. -/
lemma pathsPartialGroupoid_def :
    pathsPartialGroupoid T = PartialGroupoid.ofCatGroupoid (FundamentalGroupoid T) := rfl
variable {T}
/-- Two path classes are composable in `pathsPartialGroupoid T` iff `q.2.1 = p.1`. -/
@[simp, grind =] lemma pathsPartialGroupoid_comp_iff
    {p q : Σ x y : FundamentalGroupoid T, x ⟶ y} :
    (pathsPartialGroupoid T).Comp p q ↔ q.2.1 = p.1 := ofCatGroupoid_comp_iff
/-- Multiplication in `pathsPartialGroupoid T` concatenates path homotopy classes. -/
@[simp, grind =] lemma pathsPartialGroupoid_mul?_eq {x y z : T} (p : Path y z) (q : Path x y) :
    (pathsPartialGroupoid T).mul? ⟨⟨y⟩, ⟨z⟩, Path.Homotopic.Quotient.mk p⟩
        ⟨⟨x⟩, ⟨y⟩, Path.Homotopic.Quotient.mk q⟩ =
      some ⟨⟨x⟩, ⟨z⟩, Path.Homotopic.Quotient.mk (q.trans p)⟩ := by
  have h1 : (Path.Homotopic.Quotient.mk q ≫ Path.Homotopic.Quotient.mk p :
      FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk z) =
      Path.Homotopic.Quotient.mk (q.trans p) := rfl
  simp [pathsPartialGroupoid_def, h1]
/-- Piecewise evaluation of concatenated paths on `[0, 1]`. -/
theorem pathsPartialGroupoid_concat_eval {x y z : T} (p : Path y z) (q : Path x y)
    (t : unitInterval) : (q.trans p) t =
      if (t : ℝ) ≤ 1 / 2 then q.extend (2 * (t : ℝ)) else p.extend (2 * (t : ℝ) - 1) := by
  rw [Path.trans_apply]; split_ifs with h
  · exact (Path.extend_apply q ((unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩)).symm
  · exact (Path.extend_apply p
      (unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩)).symm
/-- Inversion in `pathsPartialGroupoid T` reverses path homotopy classes. -/
@[simp, grind =] lemma pathsPartialGroupoid_inv_eq {x y : T} (p : Path x y) :
    (pathsPartialGroupoid T).inv ⟨⟨x⟩, ⟨y⟩, Path.Homotopic.Quotient.mk p⟩ =
      ⟨⟨y⟩, ⟨x⟩, Path.Homotopic.Quotient.mk p.symm⟩ := by
  rw [pathsPartialGroupoid_def, ofCatGroupoid_inv]; rfl
/-- Reverse-path evaluation on `[0, 1]` evaluates at `1 - t`. -/
theorem pathsPartialGroupoid_inv_eval {x y : T} (p : Path x y) (t : unitInterval) :
    p.symm t = p ⟨1 - (t : ℝ), (unitInterval.symm t).2⟩ := rfl
/-- The units space of `pathsPartialGroupoid T` consists of constant-path homotopy classes. -/
theorem pathsPartialGroupoid_mem_unitsSpace_iff {p : Σ x y : FundamentalGroupoid T, x ⟶ y} :
    p ∈ unitsSpace (pathsPartialGroupoid T) ↔
      ∃ x : T, p = ⟨⟨x⟩, ⟨x⟩, Path.Homotopic.Quotient.mk (Path.refl x)⟩ := by
  rw [unitsSpace_eq_identities, mem_identities_iff, pathsPartialGroupoid_def,
    ofCatGroupoid_isIdentity_iff]
  exact ⟨fun ⟨⟨x⟩, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x⟩, hx⟩⟩
/-- Straight-line path from `0` to `1` in `ℝ`. -/
noncomputable def unitIntervalRealPath : Path (0 : ℝ) (1 : ℝ) where
  toFun := Subtype.val; continuous_toFun := continuous_subtype_val; source' := rfl; target' := rfl
/-- Nontriviality witness for `pathsPartialGroupoid ℝ`. -/
theorem nontrivial_pathsPartialGroupoid_real : let 𝒢 := pathsPartialGroupoid ℝ
    let p : Σ x y : FundamentalGroupoid ℝ, x ⟶ y :=
      ⟨⟨0⟩, ⟨1⟩, Path.Homotopic.Quotient.mk unitIntervalRealPath⟩
    p ∉ unitsSpace 𝒢 ∧ ¬ 𝒢.Comp p p ∧ 𝒢.Comp (𝒢.inv p) p := by
  intro 𝒢 p; refine ⟨fun hp ↦ ?_, fun hpp ↦ ?_, 𝒢.comp_inv_self p⟩
  · obtain ⟨_, hx⟩ := pathsPartialGroupoid_mem_unitsSpace_iff.mp hp
    have h01 : (0 : ℝ) = 1 :=
      (congrArg (fun q ↦ q.1.as) hx).trans (congrArg (fun q ↦ q.2.1.as) hx).symm
    norm_num at h01
  · have h10 : (1 : ℝ) = 0 := congrArg FundamentalGroupoid.as (pathsPartialGroupoid_comp_iff.mp hpp)
    norm_num at h10
end PathsGroupoid

/-! ### Action Groupoids and Left Translations Groupoid -/

section ActionGroupoid
open CategoryTheory.PartialGroupoid
variable (G : Type u) (M : Type v) [Group G] [MulAction G M]
/-- The partial action groupoid `M × G` with `Comp ((x, g), (y, h)) ↔ x = h • y`, multiplication
`(y, g * h)`, and inversion `(g • x, g⁻¹)`. -/
noncomputable def actionPartialGroupoid : PartialGroupoid (M × G) :=
  ofRenaultGroupoid
    { mul? := fun p q ↦ by
        classical exact if p.1 = q.2 • q.1 then some (q.1, p.2 * q.2) else none
      inv := fun p ↦ (p.2 • p.1, p.2⁻¹)
      inv_inv := fun ⟨x, g⟩ ↦ Prod.ext (inv_smul_smul g x) (_root_.inv_inv g)
      mul?_assoc_of_comp := fun p q r hpq hqr ↦ by
        classical rcases p with ⟨x, g⟩; rcases q with ⟨y, h⟩; rcases r with ⟨z, l⟩
        simp only [Option.isSome_ite] at hpq hqr; simp [hpq, hqr, mul_smul, _root_.mul_assoc]
      comp_inv_self := fun ⟨x, g⟩ ↦ by classical simp
      inv_mul_cancel_left := fun p q hpq ↦ by
        classical rcases p with ⟨x, g⟩; rcases q with ⟨y, h⟩
        simp only [Option.isSome_ite] at hpq; simp [hpq, mul_smul]
      comp_self_inv := fun ⟨x, g⟩ ↦ by classical simp [inv_smul_smul]
      mul_inv_cancel_right := fun p q hpq ↦ by
        classical rcases p with ⟨x, g⟩; rcases q with ⟨y, h⟩
        simp only [Option.isSome_ite] at hpq; simp [hpq, inv_smul_smul, _root_.mul_assoc] }
variable {G M}
/-- Composability in `actionPartialGroupoid G M`: `Comp p q ↔ p.1 = q.2 • q.1`. -/
@[simp, grind =] lemma actionPartialGroupoid_comp_iff {p q : M × G} :
    (actionPartialGroupoid G M).Comp p q ↔ p.1 = q.2 • q.1 := by
  classical simp [comp_iff_isSome, actionPartialGroupoid, ofRenaultGroupoid_mul?]
/-- Explicit `mul?` in `actionPartialGroupoid G M` when composable. -/
lemma actionPartialGroupoid_mul?_of_eq {p q : M × G} (h : p.1 = q.2 • q.1) :
    (actionPartialGroupoid G M).mul? p q = some (q.1, p.2 * q.2) := by
  classical change (ofRenaultGroupoid _).mul? p q = _; rw [ofRenaultGroupoid_mul?]; simp [h]
/-- Explicit `mul?` in `actionPartialGroupoid G M` when non-composable. -/
lemma actionPartialGroupoid_mul?_of_ne {p q : M × G} (h : p.1 ≠ q.2 • q.1) :
    (actionPartialGroupoid G M).mul? p q = none := by
  classical change (ofRenaultGroupoid _).mul? p q = _; rw [ofRenaultGroupoid_mul?]; simp [h]
/-- Canonical `mul?` normal form for composable pairs in `actionPartialGroupoid G M`. -/
@[simp, grind =] lemma actionPartialGroupoid_mul?_eq (y : M) (g h : G) :
    (actionPartialGroupoid G M).mul? (h • y, g) (y, h) = some (y, g * h) :=
  actionPartialGroupoid_mul?_of_eq rfl
/-- Explicit `if`-expression for `mul?` in `actionPartialGroupoid G M`. -/
lemma actionPartialGroupoid_mul? [DecidableEq M] (p q : M × G) :
    (actionPartialGroupoid G M).mul? p q =
      if p.1 = q.2 • q.1 then some (q.1, p.2 * q.2) else none := by
  by_cases h : p.1 = q.2 • q.1 <;>
    simp [h, actionPartialGroupoid_mul?_of_eq, actionPartialGroupoid_mul?_of_ne]
/-- Inversion in `actionPartialGroupoid G M` is `(x, g) ↦ (g • x, g⁻¹)`. -/
@[simp, grind =] lemma actionPartialGroupoid_inv (p : M × G) :
    (actionPartialGroupoid G M).inv p = (p.2 • p.1, p.2⁻¹) := ofRenaultGroupoid_inv _ p
private lemma actionPartialGroupoid_isIdentity_pair_one (x : M) :
    (actionPartialGroupoid G M).IsIdentity (x, (1 : G)) := by
  rw [(actionPartialGroupoid G M).isIdentity_iff_mul?_self_eq_some]
  exact (actionPartialGroupoid_mul?_of_eq (p := (x, 1)) (q := (x, 1))
    (one_smul G x).symm).trans (by simp)
/-- Domain identity in `actionPartialGroupoid G M`. -/
@[simp, grind =] lemma actionPartialGroupoid_dom (p : M × G) :
    (actionPartialGroupoid G M).dom p = (p.1, 1) :=
  ((actionPartialGroupoid G M).dom_unique (actionPartialGroupoid_isIdentity_pair_one p.1)
    (actionPartialGroupoid_comp_iff.mpr (one_smul G p.1).symm)).symm
/-- Range identity in `actionPartialGroupoid G M`. -/
@[simp, grind =] lemma actionPartialGroupoid_ran (p : M × G) :
    (actionPartialGroupoid G M).ran p = (p.2 • p.1, 1) :=
  ((actionPartialGroupoid G M).ran_unique (actionPartialGroupoid_isIdentity_pair_one (p.2 • p.1))
    (actionPartialGroupoid_comp_iff.mpr rfl)).symm
/-- Identities and units space of `actionPartialGroupoid G M` are pairs `(x, 1)`. -/
@[simp, grind =] lemma actionPartialGroupoid_isIdentity_iff {p : M × G} :
    (actionPartialGroupoid G M).IsIdentity p ↔ p.2 = 1 := by
  rw [(actionPartialGroupoid G M).isIdentity_iff_eq_dom, actionPartialGroupoid_dom]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Prod.ext rfl h⟩
/-- The units space of `actionPartialGroupoid G M` consists of pairs `(x, 1)`. -/
theorem actionPartialGroupoid_mem_unitsSpace_iff {p : M × G} :
    p ∈ unitsSpace (actionPartialGroupoid G M) ↔ p.2 = 1 := by simp
end ActionGroupoid

section LeftTranslationGroupoid
/-- The left translations groupoid on `G × G` (`G` acting on itself by left multiplication). -/
noncomputable def leftTranslationGroupoid (G : Type u) [Group G] : PartialGroupoid (G × G) :=
  actionPartialGroupoid G G
/-- Definitional equality for `leftTranslationGroupoid`. -/
lemma leftTranslationGroupoid_def (G : Type u) [Group G] :
    leftTranslationGroupoid G = actionPartialGroupoid G G := rfl
/-- Composability in `leftTranslationGroupoid G`: `Comp p q ↔ p.1 = q.2 * q.1`. -/
@[simp, grind =] lemma leftTranslationGroupoid_comp_iff {G : Type u} [Group G] {p q : G × G} :
    (leftTranslationGroupoid G).Comp p q ↔ p.1 = q.2 * q.1 := actionPartialGroupoid_comp_iff
/-- Multiplication of composable pairs in `leftTranslationGroupoid G`. -/
@[simp, grind =] lemma leftTranslationGroupoid_mul?_eq {G : Type u} [Group G] (y g h : G) :
    (leftTranslationGroupoid G).mul? (h * y, g) (y, h) = some (y, g * h) :=
  actionPartialGroupoid_mul?_eq y g h
/-- Inversion in `leftTranslationGroupoid G`. -/
@[simp, grind =] lemma leftTranslationGroupoid_inv {G : Type u} [Group G] (p : G × G) :
    (leftTranslationGroupoid G).inv p = (p.2 * p.1, p.2⁻¹) := actionPartialGroupoid_inv p
/-- Identities in `leftTranslationGroupoid G` are pairs `(x, 1)`. -/
@[simp, grind =] lemma leftTranslationGroupoid_isIdentity_iff {G : Type u} [Group G]
    {p : G × G} : (leftTranslationGroupoid G).IsIdentity p ↔ p.2 = 1 :=
  actionPartialGroupoid_isIdentity_iff
/-- For any nontrivial group `G`, composability in `leftTranslationGroupoid G` is not symmetric. -/
theorem leftTranslationGroupoid_not_comm (G : Type u) [Group G] [Nontrivial G] :
    ¬ ∀ p q : G × G, (leftTranslationGroupoid G).Comp p q →
      (leftTranslationGroupoid G).Comp q p := fun hcomm ↦ by
  obtain ⟨h, hh⟩ := exists_ne (1 : G)
  have h2 := hcomm (1, h) (1, 1) (by simp)
  simp only [leftTranslationGroupoid_comp_iff, mul_one] at h2; exact hh h2.symm
/-- Concrete non-commutativity witness for `leftTranslationGroupoid` on `Multiplicative ℤ`. -/
theorem leftTranslationGroupoid_not_comm_int :
    (leftTranslationGroupoid (Multiplicative ℤ)).Comp (1, Multiplicative.ofAdd 1) (1, 1) ∧
      ¬ (leftTranslationGroupoid (Multiplicative ℤ)).Comp (1, 1) (1, Multiplicative.ofAdd 1) := by
  refine ⟨by simp, fun h ↦ ?_⟩
  simp only [leftTranslationGroupoid_comp_iff, mul_one] at h
  have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h; omega
end LeftTranslationGroupoid

/-! ### Morphism Preservation Properties -/

section Morphisms
open CategoryTheory.PartialGroupoid
variable {G₁ : Type u} {G₂ : Type v} {𝒢₁ : PartialGroupoid G₁} {𝒢₂ : PartialGroupoid G₂}
/-- Partial groupoid homomorphisms map the units space into the units space. -/
theorem isHom_map_mem_unitsSpace {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) {η : G₁}
    (hη : η ∈ unitsSpace 𝒢₁) : φ η ∈ unitsSpace 𝒢₂ := by
  rw [unitsSpace_eq_identities, mem_identities_iff] at hη ⊢; exact hφ.map_isIdentity hη
/-- Bundled partial groupoid homomorphisms preserve inversions. -/
theorem hom_map_inv (φ : 𝒢₁.Hom 𝒢₂) (g : G₁) : φ (𝒢₁.inv g) = 𝒢₂.inv (φ g) := φ.isHom.map_inv g
/-- Bundled partial groupoid homomorphisms preserve identities. -/
theorem hom_map_isIdentity (φ : 𝒢₁.Hom 𝒢₂) {e : G₁} (he : 𝒢₁.IsIdentity e) :
    𝒢₂.IsIdentity (φ e) := φ.isHom.map_isIdentity he
/-- Bundled partial groupoid homomorphisms map the units space into the units space. -/
theorem hom_map_mem_unitsSpace (φ : 𝒢₁.Hom 𝒢₂) {η : G₁} (hη : η ∈ unitsSpace 𝒢₁) :
    φ η ∈ unitsSpace 𝒢₂ := isHom_map_mem_unitsSpace φ.isHom hη
end Morphisms

/-! ### Cotranslations and Basic Properties -/

section Cotranslation
variable {G : Type u} {A : Type v} [Group G] [Group A]
/-- A map `Z : G → G → A` is a *cotranslation* if `Z g (k * h) = Z (h * g) k * Z g h`. -/
def IsCotranslation (Z : G → G → A) : Prop := ∀ g h k : G, Z g (k * h) = Z (h * g) k * Z g h
/-- Definitional equality for `IsCotranslation`. -/
lemma isCotranslation_def (Z : G → G → A) :
    IsCotranslation Z = (∀ g h k : G, Z g (k * h) = Z (h * g) k * Z g h) := rfl
/-- Characterization of `IsCotranslation`. -/
@[simp, grind =] lemma isCotranslation_iff (Z : G → G → A) :
    IsCotranslation Z ↔ ∀ g h k : G, Z g (k * h) = Z (h * g) k * Z g h := Iff.rfl
/-- `Z` is a cotranslation iff `Function.uncurry Z` is a partial groupoid homomorphism from
`leftTranslationGroupoid G` to `ofGroup A`. -/
theorem isCotranslation_iff_isHom_ofGroup (Z : G → G → A) : IsCotranslation Z ↔
    (leftTranslationGroupoid G).IsHom (PartialGroupoid.ofGroup A)
      (Function.uncurry Z) := by
  rw [PartialGroupoid.isHom_def]; constructor
  · rintro hZ ⟨x, k⟩ ⟨g, h⟩ hpq
    have hx : x = h * g := leftTranslationGroupoid_comp_iff.mp hpq; subst hx
    rw [leftTranslationGroupoid_mul?_eq, PartialGroupoid.ofGroup_mul?,
      Option.map_some]; exact congrArg some (hZ g h k).symm
  · intro hHom g h k
    have hm := hHom (show (leftTranslationGroupoid G).Comp (h * g, k) (g, h) by
      simp)
    rw [leftTranslationGroupoid_mul?_eq, PartialGroupoid.ofGroup_mul?,
      Option.map_some] at hm; exact Option.some.inj hm.symm
/-- Package a cotranslation as a bundled `PartialGroupoid.Hom`. -/
noncomputable def IsCotranslation.toHom {Z : G → G → A} (hZ : IsCotranslation Z) :
    (leftTranslationGroupoid G).Hom (PartialGroupoid.ofGroup A) :=
  ⟨Function.uncurry Z, (isCotranslation_iff_isHom_ofGroup Z).mp hZ⟩
/-- Extract a cotranslation from a bundled `PartialGroupoid.Hom`. -/
theorem isCotranslation_of_hom
    (φ : (leftTranslationGroupoid G).Hom (PartialGroupoid.ofGroup A)) :
    IsCotranslation (Function.curry φ) :=
  (isCotranslation_iff_isHom_ofGroup (Function.curry φ)).mpr
    (by simpa [Function.uncurry_curry] using φ.isHom)
/-- Every group homomorphism `γ : G →* A` gives an autonomous cotranslation `(g, h) ↦ γ h`. -/
theorem isCotranslation_const_left (γ : G →* A) : IsCotranslation (fun _ h ↦ γ h) :=
  fun _ h k ↦ γ.map_mul k h
/-- A cotranslation maps `(g, 1)` to `1`. -/
theorem IsCotranslation.apply_one {Z : G → G → A} (hZ : IsCotranslation Z) (g : G) : Z g 1 = 1 :=
  PartialGroupoid.ofGroup_isIdentity_iff.mp
    (((isCotranslation_iff_isHom_ofGroup Z).mp hZ).map_isIdentity
      (leftTranslationGroupoid_isIdentity_iff.mpr (rfl : (g, (1 : G)).2 = 1)))
/-- A cotranslation satisfies `(Z g h)⁻¹ = Z (h * g) h⁻¹`. -/
theorem IsCotranslation.inv_eq {Z : G → G → A} (hZ : IsCotranslation Z) (g h : G) :
    (Z g h)⁻¹ = Z (h * g) h⁻¹ := by
  have hinv := ((isCotranslation_iff_isHom_ofGroup Z).mp hZ).map_inv (g, h)
  rw [leftTranslationGroupoid_inv, PartialGroupoid.ofGroup_inv] at hinv
  exact hinv.symm
/-- Multiplying a cotranslation by a commuting homomorphism preserves `IsCotranslation`. -/
theorem IsCotranslation.mul_commuting_hom {Z : G → G → A} (hZ : IsCotranslation Z) (γ : G →* A)
    (hcomm : ∀ g h k : G, γ k * Z g h = Z g h * γ k) :
    IsCotranslation (fun g h ↦ Z g h * γ h) := fun g h k ↦ by
  simp only [hZ g h k, γ.map_mul, mul_assoc]
  rw [← mul_assoc (Z g h), ← hcomm g h k, mul_assoc]
end Cotranslation

section CotranslationInv
/-- Inverse notation `Z^{\mathrm{inv}}(g, h) = (Z(g, h))⁻¹` for cotranslations. -/
def cotranslationInv {G : Type u} {A : Type v} [Inv A] (Z : G → G → A) (g h : G) : A := (Z g h)⁻¹
/-- Definitional equality for `cotranslationInv`. -/
lemma cotranslationInv_def {G : Type u} {A : Type v} [Inv A] (Z : G → G → A) :
    cotranslationInv Z = fun g h ↦ (Z g h)⁻¹ := rfl
/-- Evaluation lemma for `cotranslationInv`. -/
@[simp, grind =] lemma cotranslationInv_apply {G : Type u} {A : Type v} [Inv A]
    (Z : G → G → A) (g h : G) : cotranslationInv Z g h = (Z g h)⁻¹ := rfl
/-- `cotranslationInv` formula for a cotranslation: `cotranslationInv Z g h = Z (h * g) h⁻¹`. -/
theorem IsCotranslation.cotranslationInv_eq {G : Type u} {A : Type v} [Group G] [Group A]
    {Z : G → G → A} (hZ : IsCotranslation Z) (g h : G) :
    cotranslationInv Z g h = Z (h * g) h⁻¹ := hZ.inv_eq g h
end CotranslationInv

section AddCotranslation
variable {G : Type u} {A : Type v} [AddGroup G] [Group A]
/-- Additive-domain variant of `IsCotranslation`: `Z g (k + h) = Z (h + g) k * Z g h`. -/
def IsAddCotranslation (Z : G → G → A) : Prop := ∀ g h k : G, Z g (k + h) = Z (h + g) k * Z g h
/-- Definitional equality for `IsAddCotranslation`. -/
lemma isAddCotranslation_def (Z : G → G → A) :
    IsAddCotranslation Z = (∀ g h k : G, Z g (k + h) = Z (h + g) k * Z g h) := rfl
/-- Characterization of `IsAddCotranslation`. -/
@[simp, grind =] lemma isAddCotranslation_iff (Z : G → G → A) :
    IsAddCotranslation Z ↔ ∀ g h k : G, Z g (k + h) = Z (h + g) k * Z g h := Iff.rfl
/-- Bridge between `IsAddCotranslation` on `G` and `IsCotranslation` on `Multiplicative G`. -/
theorem isCotranslation_comp_toAdd_iff (Z : G → G → A) :
    IsCotranslation (fun g h : Multiplicative G ↦ Z g.toAdd h.toAdd) ↔ IsAddCotranslation Z :=
  ⟨fun hZ g h k ↦ by simpa using hZ (.ofAdd g) (.ofAdd h) (.ofAdd k),
   fun hZ g h k ↦ hZ g.toAdd h.toAdd k.toAdd⟩
/-- Bridge between `IsCotranslation` on `H` and `IsAddCotranslation` on `Additive H`. -/
theorem isAddCotranslation_comp_toMul_iff {H : Type u} [Group H] (Z : H → H → A) :
    IsAddCotranslation (fun g h : Additive H ↦ Z g.toMul h.toMul) ↔ IsCotranslation Z :=
  ⟨fun hZ g h k ↦ by simpa using hZ (.ofMul g) (.ofMul h) (.ofMul k),
   fun hZ g h k ↦ hZ g.toMul h.toMul k.toMul⟩
/-- Additive-domain version of `isCotranslation_const_left`. -/
theorem isAddCotranslation_const_left (γ : Multiplicative G →* A) :
    IsAddCotranslation (fun _ h ↦ γ (Multiplicative.ofAdd h)) := fun _ h k ↦ by
  dsimp only; rw [ofAdd_add]; exact γ.map_mul (.ofAdd k) (.ofAdd h)
/-- An additive-domain cotranslation maps `(g, 0)` to `1`. -/
theorem IsAddCotranslation.apply_zero {Z : G → G → A} (hZ : IsAddCotranslation Z) (g : G) :
    Z g 0 = 1 := by
  simpa using ((isCotranslation_comp_toAdd_iff Z).mpr hZ).apply_one (Multiplicative.ofAdd g)
/-- An additive-domain cotranslation satisfies `(Z g h)⁻¹ = Z (h + g) (-h)`. -/
theorem IsAddCotranslation.inv_eq {Z : G → G → A} (hZ : IsAddCotranslation Z) (g h : G) :
    (Z g h)⁻¹ = Z (h + g) (-h) := by
  simpa using ((isCotranslation_comp_toAdd_iff Z).mpr hZ).inv_eq (.ofAdd g) (.ofAdd h)
/-- Additive-domain version of `IsCotranslation.mul_commuting_hom`. -/
theorem IsAddCotranslation.mul_commuting_hom {Z : G → G → A} (hZ : IsAddCotranslation Z)
    (γ : Multiplicative G →* A)
    (hcomm : ∀ g h k : G, γ (.ofAdd k) * Z g h = Z g h * γ (.ofAdd k)) :
    IsAddCotranslation (fun g h ↦ Z g h * γ (Multiplicative.ofAdd h)) := by
  rw [← isCotranslation_comp_toAdd_iff]
  exact ((isCotranslation_comp_toAdd_iff Z).mpr hZ).mul_commuting_hom γ
    (fun g h k ↦ hcomm g.toAdd h.toAdd k.toAdd)
end AddCotranslation

/-! ### Autonomous Cotranslations -/

section Autonomous
/-- A function `Z : G → G → A` is *autonomous* if it is independent of its first argument. -/
def IsAutonomousCotranslation {G : Type u} {A : Type v} (Z : G → G → A) : Prop :=
  ∀ g h k : G, Z g h = Z k h
/-- Definitional equality for `IsAutonomousCotranslation`. -/
lemma isAutonomousCotranslation_def {G : Type u} {A : Type v} (Z : G → G → A) :
    IsAutonomousCotranslation Z = (∀ g h k : G, Z g h = Z k h) := rfl
/-- A cotranslation is autonomous iff `Z g h = γ h` for some group homomorphism `γ : G →* A`. -/
theorem isAutonomousCotranslation_iff {G : Type u} {A : Type v} [Group G] [Group A]
    {Z : G → G → A} :
    IsCotranslation Z ∧ IsAutonomousCotranslation Z ↔ ∃ γ : G →* A, ∀ g h : G, Z g h = γ h := by
  refine ⟨fun ⟨hZ, hAuto⟩ ↦ ⟨⟨⟨fun h ↦ Z 1 h, hZ.apply_one 1⟩, fun k h ↦ ?_⟩,
      fun g h ↦ hAuto g h 1⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨fun g h k ↦ by rw [hγ g (k * h), hγ (h * g) k, hγ g h, γ.map_mul],
      fun g h k ↦ by rw [hγ g h, hγ k h]⟩⟩
  calc Z 1 (k * h) = Z (h * 1) k * Z 1 h := hZ 1 h k
    _ = Z 1 k * Z 1 h := by rw [hAuto (h * 1) k 1]
/-- Additive-domain characterization of autonomous cotranslations. -/
theorem isAddAutonomousCotranslation_iff {G : Type u} {A : Type v} [AddGroup G] [Group A]
    {Z : G → G → A} : IsAddCotranslation Z ∧ IsAutonomousCotranslation Z ↔
      ∃ γ : Multiplicative G →* A, ∀ g h : G, Z g h = γ (Multiplicative.ofAdd h) := by
  refine ⟨fun ⟨hZ, hAuto⟩ ↦ ?_,
    fun ⟨γ, hγ⟩ ↦ ⟨fun g h k ↦ by rw [hγ g (k + h), hγ (h + g) k, hγ g h, ofAdd_add, γ.map_mul],
      fun g h k ↦ by rw [hγ g h, hγ k h]⟩⟩
  obtain ⟨γ, hγ⟩ := isAutonomousCotranslation_iff.mp
    ⟨(isCotranslation_comp_toAdd_iff Z).mpr hZ, fun g h k ↦ hAuto g.toAdd h.toAdd k.toAdd⟩
  exact ⟨γ, fun g h ↦ by simpa using hγ (.ofAdd g) (.ofAdd h)⟩
end Autonomous

/-! ### Cotranslations on `ℤ` and Difference Equations -/

section IntCotranslation
section Helpers
variable {A : Type v} [Group A]
/-- Explicit cotranslation on `ℤ × ℤ` associated to `A_maps : ℤ → A`. -/
def intAddCotranslationOfMap (A_maps : ℤ → A) (n m : ℤ) : A :=
  if 0 < m then ((List.range m.toNat).map fun j : ℕ ↦ A_maps (n + m - 1 - (j : ℤ))).prod
  else if m = 0 then 1
  else ((List.range (-m).toNat).map fun j : ℕ ↦ (A_maps (n + m + (j : ℤ)))⁻¹).prod
/-- Definitional equality for `intAddCotranslationOfMap`. -/
lemma intAddCotranslationOfMap_def (A_maps : ℤ → A) (n m : ℤ) :
    intAddCotranslationOfMap A_maps n m =
      if 0 < m then ((List.range m.toNat).map fun j : ℕ ↦ A_maps (n + m - 1 - (j : ℤ))).prod
      else if m = 0 then 1
      else ((List.range (-m).toNat).map fun j : ℕ ↦ (A_maps (n + m + (j : ℤ)))⁻¹).prod := rfl
/-- Evaluation of `intAddCotranslationOfMap` at `m = 0`. -/
@[simp, grind =] lemma intAddCotranslationOfMap_zero (A_maps : ℤ → A) (n : ℤ) :
    intAddCotranslationOfMap A_maps n 0 = 1 := by simp [intAddCotranslationOfMap_def]
/-- Evaluation of `intAddCotranslationOfMap` at `m = 1`. -/
@[simp, grind =] lemma intAddCotranslationOfMap_one (A_maps : ℤ → A) (n : ℤ) :
    intAddCotranslationOfMap A_maps n 1 = A_maps n := by simp [intAddCotranslationOfMap_def]
private lemma intAddCotranslationOfMap_of_pos (A_maps : ℤ → A) {n m : ℤ} (hm : 0 < m) :
    intAddCotranslationOfMap A_maps n m = ((List.range m.toNat).map
      fun j : ℕ ↦ A_maps (n + m - 1 - (j : ℤ))).prod := by simp [intAddCotranslationOfMap_def, hm]
private lemma intAddCotranslationOfMap_of_neg (A_maps : ℤ → A) {n m : ℤ} (hm : m < 0) :
    intAddCotranslationOfMap A_maps n m = ((List.range (-m).toNat).map
      fun j : ℕ ↦ (A_maps (n + m + (j : ℤ)))⁻¹).prod := by
  simp [intAddCotranslationOfMap_def, not_lt.mpr hm.le, hm.ne]
/-- Recurrence relation `Z(n, m + 1) = A(n + m) * Z(n, m)` for `intAddCotranslationOfMap`. -/
theorem intAddCotranslationOfMap_add_one (A_maps : ℤ → A) (n m : ℤ) :
    intAddCotranslationOfMap A_maps n (m + 1) =
      A_maps (n + m) * intAddCotranslationOfMap A_maps n m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · by_cases hm1 : m = -1
    · subst hm1; rw [show (-1 : ℤ) + 1 = 0 by omega, intAddCotranslationOfMap_zero,
        intAddCotranslationOfMap_of_neg A_maps (by omega)]; simp
    · rw [intAddCotranslationOfMap_of_neg A_maps hm,
        intAddCotranslationOfMap_of_neg A_maps (by omega : m + 1 < 0),
        show (-m).toNat = (-(m + 1)).toNat + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.prod_cons, List.map_map]
      have htail : (List.map ((fun j : ℕ ↦ (A_maps (n + m + (j : ℤ)))⁻¹) ∘ Nat.succ)
            (List.range (-(m + 1)).toNat)).prod = (List.map (fun j : ℕ ↦
              (A_maps (n + (m + 1) + (j : ℤ)))⁻¹) (List.range (-(m + 1)).toNat)).prod :=
        congrArg List.prod (List.map_congr_left fun j _ ↦ by
          simp [Function.comp_apply, add_assoc, add_left_comm, add_comm])
      rw [htail]; simp
  · simp
  · rw [intAddCotranslationOfMap_of_pos A_maps (by omega : 0 < m + 1),
      intAddCotranslationOfMap_of_pos A_maps hm, show (m + 1).toNat = m.toNat + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    congr 2; · ring_nf
    · refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply, Nat.cast_succ]; ring_nf
/-- Backward step relation `Z(n, m - 1) = (A(n + m - 1))⁻¹ * Z(n, m)`. -/
theorem intAddCotranslationOfMap_sub_one (A_maps : ℤ → A) (n m : ℤ) :
    intAddCotranslationOfMap A_maps n (m - 1) =
      (A_maps (n + m - 1))⁻¹ * intAddCotranslationOfMap A_maps n m := by
  have h := intAddCotranslationOfMap_add_one A_maps n (m - 1)
  rw [sub_add_cancel, show n + (m - 1) = n + m - 1 by omega] at h
  exact eq_inv_mul_of_mul_eq h.symm
/-- `intAddCotranslationOfMap A_maps` is an additive-domain cotranslation. -/
theorem isAddCotranslation_intAddCotranslationOfMap (A_maps : ℤ → A) :
    IsAddCotranslation (intAddCotranslationOfMap A_maps) := fun n m k ↦ by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 + m = k + m + 1 by omega, intAddCotranslationOfMap_add_one, ih,
      intAddCotranslationOfMap_add_one, mul_assoc, show n + (k + m) = m + n + k by omega]
  | pred k ih =>
    rw [show (-↑k - 1 + m : ℤ) = -↑k + m - 1 by omega, intAddCotranslationOfMap_sub_one, ih,
      intAddCotranslationOfMap_sub_one, mul_assoc,
      show n + (-↑k + m) - 1 = m + n + -↑k - 1 by omega]
/-- Uniqueness of an additive-domain `ℤ`-cotranslation determined by `k ↦ Z k 1`. -/
theorem eq_intAddCotranslationOfMap_of_isAddCotranslation {Z : ℤ → ℤ → A}
    (hZ : IsAddCotranslation Z) (n m : ℤ) :
    Z n m = intAddCotranslationOfMap (fun k ↦ Z k 1) n m := by
  induction m using Int.induction_on with
  | zero => simp [hZ.apply_zero n]
  | succ m ih =>
    have hstep : Z n (m + 1) = Z (n + m) 1 * Z n m := by simpa [add_comm] using hZ n m 1
    rw [hstep, ih, intAddCotranslationOfMap_add_one]
  | pred m ih =>
    have hstep : Z n (-↑m) = Z (n + -↑m - 1) 1 * Z n (-↑m - 1) := by
      simpa [add_comm, add_sub_assoc, sub_add_cancel] using hZ n (-↑m - 1) 1
    rw [eq_inv_mul_of_mul_eq hstep.symm, ih, intAddCotranslationOfMap_sub_one]
/-- `x(n + 1) = A(n) • x(n)` holds for all `n` iff `x(n + m) = Z(n, m) • x(n)` for all `n, m`. -/
theorem differenceEq_iff_intAddCotranslation {X : Type*} [MulAction A X] (A_maps : ℤ → A)
    (x : ℤ → X) : (∀ n : ℤ, x (n + 1) = A_maps n • x n) ↔
      (∀ n m : ℤ, x (n + m) = intAddCotranslationOfMap A_maps n m • x n) := by
  refine ⟨fun hstep n m ↦ ?_, fun hsol n ↦ by simpa using hsol n 1⟩
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [← add_assoc, hstep (n + m), ih, intAddCotranslationOfMap_add_one, mul_smul]
  | pred m ih =>
    have h0 : x (n + -↑m) = A_maps (n + -↑m - 1) • x (n + (-↑m - 1)) := by
      simpa [show n + (-↑m - 1) + 1 = n + -↑m by omega,
        show n + (-↑m - 1) = n + -↑m - 1 by omega] using hstep (n + (-↑m - 1))
    rw [show x (n + (-↑m - 1)) = (A_maps (n + -↑m - 1))⁻¹ • x (n + -↑m) by rw [h0, inv_smul_smul],
      ih, intAddCotranslationOfMap_sub_one, mul_smul, show n + -↑m - 1 = n + (-↑m - 1) by omega]
end Helpers

/-- Bijective correspondence between `ℤ`-cotranslations `Z : ℤ → ℤ → A` and maps `ℤ → A`. -/
def intAddCotranslationEquiv (A : Type v) [Group A] :
    {Z : ℤ → ℤ → A // IsAddCotranslation Z} ≃ (ℤ → A) where
  toFun Z n := Z.1 n 1
  invFun A_maps := ⟨intAddCotranslationOfMap A_maps, isAddCotranslation_intAddCotranslationOfMap _⟩
  left_inv Z := Subtype.ext (funext₂ fun n m ↦
    (eq_intAddCotranslationOfMap_of_isAddCotranslation Z.2 n m).symm)
  right_inv A_maps := funext fun n ↦ intAddCotranslationOfMap_one A_maps n
/-- Bijective correspondence between cotranslations on `Multiplicative ℤ` and maps `ℤ → A`. -/
def intCotranslationEquiv (A : Type v) [Group A] :
    {Z : Multiplicative ℤ → Multiplicative ℤ → A // IsCotranslation Z} ≃ (ℤ → A) where
  toFun Z n := Z.1 (.ofAdd n) (.ofAdd 1)
  invFun A_maps := ⟨fun g h ↦ intAddCotranslationOfMap A_maps g.toAdd h.toAdd,
    (isCotranslation_comp_toAdd_iff _).mpr (isAddCotranslation_intAddCotranslationOfMap A_maps)⟩
  left_inv Z := by
    ext g h; exact (eq_intAddCotranslationOfMap_of_isAddCotranslation
      ((isCotranslation_comp_toAdd_iff (fun n m ↦ Z.1 (.ofAdd n) (.ofAdd m))).mp Z.2)
      g.toAdd h.toAdd).symm
  right_inv A_maps := funext fun n ↦ intAddCotranslationOfMap_one A_maps n
section EquivEval
variable {A : Type v} [Group A]
/-- Forward evaluation of `intAddCotranslationEquiv`. -/
@[simp, grind =] lemma intAddCotranslationEquiv_apply
    (Z : {Z : ℤ → ℤ → A // IsAddCotranslation Z}) (n : ℤ) :
    intAddCotranslationEquiv A Z n = Z.1 n 1 := rfl
/-- Inverse evaluation of `intAddCotranslationEquiv`. -/
@[simp, grind =] lemma intAddCotranslationEquiv_symm_apply (A_maps : ℤ → A) (n m : ℤ) :
    ((intAddCotranslationEquiv A).symm A_maps).1 n m = intAddCotranslationOfMap A_maps n m := rfl
/-- Forward evaluation of `intCotranslationEquiv`. -/
@[simp, grind =] lemma intCotranslationEquiv_apply
    (Z : {Z : Multiplicative ℤ → Multiplicative ℤ → A // IsCotranslation Z}) (n : ℤ) :
    intCotranslationEquiv A Z n = Z.1 (.ofAdd n) (.ofAdd 1) := rfl
/-- Inverse evaluation of `intCotranslationEquiv`. -/
@[simp, grind =] lemma intCotranslationEquiv_symm_apply (A_maps : ℤ → A) (g h : Multiplicative ℤ) :
    ((intCotranslationEquiv A).symm A_maps).1 g h =
      intAddCotranslationOfMap A_maps g.toAdd h.toAdd := rfl
end EquivEval
end IntCotranslation

/-! ### Finitely Generated Groups and Relation Preservation -/

section PositiveWords
variable {n : ℕ}
/-- Embed a positive word `w : List (Fin n)` into `FreeGroup (Fin n)`. -/
def freeGroupOfList (w : List (Fin n)) : FreeGroup (Fin n) := (w.map FreeGroup.of).prod
/-- Definitional equality for `freeGroupOfList`. -/
lemma freeGroupOfList_def (w : List (Fin n)) : freeGroupOfList w = (w.map FreeGroup.of).prod := rfl
/-- `freeGroupOfList` maps `[]` to `1`. -/
@[simp, grind =] lemma freeGroupOfList_nil : freeGroupOfList ([] : List (Fin n)) = 1 := rfl
/-- `freeGroupOfList` on `i :: w`. -/
@[simp, grind =] lemma freeGroupOfList_cons (i : Fin n) (w : List (Fin n)) :
    freeGroupOfList (i :: w) = FreeGroup.of i * freeGroupOfList w := rfl
/-- `freeGroupOfList` preserves concatenation. -/
@[simp, grind =] lemma freeGroupOfList_append (w₁ w₂ : List (Fin n)) :
    freeGroupOfList (w₁ ++ w₂) = freeGroupOfList w₁ * freeGroupOfList w₂ := by
  simp [freeGroupOfList_def]
/-- Lifting `ξ : Fin n → G` on `freeGroupOfList w` yields `(w.map ξ).prod`. -/
@[simp, grind =] lemma lift_freeGroupOfList {G : Type u} [Group G] (ξ : Fin n → G)
    (w : List (Fin n)) : FreeGroup.lift ξ (freeGroupOfList w) = (w.map ξ).prod := by
  induction w with | nil => simp | cons i ws ih => simp [ih]
end PositiveWords

/-- Twisted product group `H ⋊_π (K → B)` used to evaluate cocycle words on `FreeGroup`. -/
@[ext] structure CocycleGroup {H : Type u} {K : Type w} [Group H] [Group K]
    (π : H →* K) (B : Type v) where
  /-- Base group element in `H`. -/ fst : H
  /-- Cocycle fiber function `K → B`. -/ snd : K → B

section CocycleInst
variable {H : Type u} {K : Type w} {B : Type v} [Group H] [Group K] [Group B] (π : H →* K)
/-- Group structure on the twisted product `CocycleGroup π B`. -/
instance : Group (CocycleGroup π B) where
  one := ⟨1, fun _ ↦ 1⟩; mul x y := ⟨x.fst * y.fst, fun η ↦ x.snd (π y.fst * η) * y.snd η⟩
  inv x := ⟨x.fst⁻¹, fun η ↦ (x.snd ((π x.fst)⁻¹ * η))⁻¹⟩
  mul_assoc := fun ⟨f₁, s₁⟩ ⟨f₂, s₂⟩ ⟨f₃, s₃⟩ ↦ CocycleGroup.ext (mul_assoc _ _ _)
    (funext fun η ↦ show s₁ (π f₂ * (π f₃ * η)) * s₂ (π f₃ * η) * s₃ η =
      s₁ (π (f₂ * f₃) * η) * (s₂ (π f₃ * η) * s₃ η) by rw [map_mul, mul_assoc, mul_assoc])
  one_mul := fun ⟨_, _⟩ ↦ CocycleGroup.ext (one_mul _) (funext fun _ ↦ one_mul _)
  mul_one := fun ⟨_, s⟩ ↦ CocycleGroup.ext (mul_one _)
    (funext fun η ↦ show s (π 1 * η) * 1 = s η by rw [map_one, one_mul, mul_one])
  inv_mul_cancel := fun ⟨f, s⟩ ↦ CocycleGroup.ext (inv_mul_cancel _)
    (funext fun η ↦ show (s ((π f)⁻¹ * (π f * η)))⁻¹ * s η = 1 by simp)
private lemma cocycleGroup_snd_mul (x y : CocycleGroup π B) (η : K) :
    (x * y).snd η = x.snd (π y.fst * η) * y.snd η := rfl
private lemma cocycleGroup_snd_inv (x : CocycleGroup π B) (η : K) :
    x⁻¹.snd η = (x.snd ((π x.fst)⁻¹ * η))⁻¹ := rfl
end CocycleInst

section Presentations
variable {G : Type u} {A : Type v} [Group G] [Group A] {n : ℕ}
/-- Evaluate a positive word `w : List (Fin n)` along `A_maps` from `η : G`. -/
def posRelEval (ξ : Fin n → G) (A_maps : Fin n → G → A) : List (Fin n) → G → A
  | [], _ => 1 | i :: ws, η => A_maps i ((ws.map ξ).prod * η) * posRelEval ξ A_maps ws η
section PosEval
variable (ξ : Fin n → G) (A_maps : Fin n → G → A)
/-- Evaluation of `posRelEval` on `[]`. -/
@[simp, grind =] lemma posRelEval_nil (η : G) : posRelEval ξ A_maps [] η = 1 := rfl
/-- Evaluation of `posRelEval` on `i :: ws`. -/
@[simp, grind =] lemma posRelEval_cons (i : Fin n) (ws : List (Fin n)) (η : G) :
    posRelEval ξ A_maps (i :: ws) η =
      A_maps i ((ws.map ξ).prod * η) * posRelEval ξ A_maps ws η := rfl
/-- Evaluation of `posRelEval` on `w₁ ++ w₂`. -/
@[simp, grind =] lemma posRelEval_append (w₁ w₂ : List (Fin n)) (η : G) :
    posRelEval ξ A_maps (w₁ ++ w₂) η =
      posRelEval ξ A_maps w₁ ((w₂.map ξ).prod * η) * posRelEval ξ A_maps w₂ η := by
  induction w₁ with | nil => simp | cons i ws ih => simp [ih, mul_assoc]
/-- `posRelEval` agrees with the indexed list product over `k : Fin w.length`. -/
theorem posRelEval_eq_list_ofFn (w : List (Fin n)) (η : G) : posRelEval ξ A_maps w η =
    (List.ofFn fun k : Fin w.length ↦
      A_maps (w.get k) (((w.drop (k.1 + 1)).map ξ).prod * η)).prod := by
  induction w with
  | nil => simp | cons i ws ih => rw [posRelEval_cons, ih, List.ofFn_succ, List.prod_cons]; rfl
end PosEval
/-- Positive-word relation preservation for `A_maps` relative to `R_pos : Set (List (Fin n))`. -/
def PreservesPositiveRelations (ξ : Fin n → G) (R_pos : Set (List (Fin n)))
    (A_maps : Fin n → G → A) : Prop := ∀ w ∈ R_pos, ∀ η : G, posRelEval ξ A_maps w η = 1
/-- Definitional equality for `PreservesPositiveRelations`. -/
lemma preservesPositiveRelations_def (ξ : Fin n → G) (R_pos : Set (List (Fin n)))
    (A_maps : Fin n → G → A) : PreservesPositiveRelations ξ R_pos A_maps =
      (∀ w ∈ R_pos, ∀ η : G, posRelEval ξ A_maps w η = 1) := rfl
/-- Characterization of `PreservesPositiveRelations`. -/
lemma preservesPositiveRelations_iff (ξ : Fin n → G) (R_pos : Set (List (Fin n)))
    (A_maps : Fin n → G → A) : PreservesPositiveRelations ξ R_pos A_maps ↔
      ∀ w ∈ R_pos, ∀ η : G, posRelEval ξ A_maps w η = 1 := Iff.rfl

private lemma cocycleGroup_lift_fst (ξ : Fin n → G) (A_maps : Fin n → G → A)
    (w : FreeGroup (Fin n)) : (FreeGroup.lift (β := CocycleGroup (FreeGroup.lift ξ) A)
      (fun i ↦ ⟨FreeGroup.of i, A_maps i⟩) w).fst = w :=
  congrArg (fun f : FreeGroup (Fin n) →* FreeGroup (Fin n) ↦ f w) (FreeGroup.ext_hom
    ((⟨⟨CocycleGroup.fst, rfl⟩, fun _ _ ↦ rfl⟩ : CocycleGroup (FreeGroup.lift ξ) A →*
      FreeGroup (Fin n)).comp _) (MonoidHom.id (FreeGroup (Fin n))) fun _ ↦ rfl)

/-- Signed-word cocycle evaluation of `w : FreeGroup (Fin n)` along `A_maps` at `η : G`. -/
def cocycleEval (ξ : Fin n → G) (A_maps : Fin n → G → A) (w : FreeGroup (Fin n)) (η : G) : A :=
  (FreeGroup.lift (β := CocycleGroup (FreeGroup.lift ξ) A)
    (fun i ↦ ⟨FreeGroup.of i, A_maps i⟩) w).snd η
section CocycleEval
variable (ξ : Fin n → G) (A_maps : Fin n → G → A)
/-- Evaluation of `cocycleEval` at `1`. -/
@[simp, grind =] lemma cocycleEval_one (η : G) : cocycleEval ξ A_maps 1 η = 1 := rfl
/-- Evaluation of `cocycleEval` on `FreeGroup.of i`. -/
@[simp, grind =] lemma cocycleEval_of (i : Fin n) (η : G) :
    cocycleEval ξ A_maps (FreeGroup.of i) η = A_maps i η := by simp [cocycleEval]
/-- Evaluation of `cocycleEval` on `u * v` in `FreeGroup (Fin n)`. -/
theorem cocycleEval_mul (u v : FreeGroup (Fin n)) (η : G) : cocycleEval ξ A_maps (u * v) η =
    cocycleEval ξ A_maps u (FreeGroup.lift ξ v * η) * cocycleEval ξ A_maps v η := by
  simp only [cocycleEval, map_mul, cocycleGroup_snd_mul, cocycleGroup_lift_fst]
/-- Evaluation of `cocycleEval` on `u⁻¹` in `FreeGroup (Fin n)`. -/
theorem cocycleEval_inv (u : FreeGroup (Fin n)) (η : G) : cocycleEval ξ A_maps u⁻¹ η =
    (cocycleEval ξ A_maps u ((FreeGroup.lift ξ u)⁻¹ * η))⁻¹ := by
  simp only [cocycleEval, map_inv, cocycleGroup_snd_inv, cocycleGroup_lift_fst]
/-- Evaluation of `cocycleEval` on `(FreeGroup.of i)⁻¹`. -/
@[simp, grind =] lemma cocycleEval_inv_of (i : Fin n) (η : G) :
    cocycleEval ξ A_maps (FreeGroup.of i)⁻¹ η = (A_maps i ((ξ i)⁻¹ * η))⁻¹ := by
  rw [cocycleEval_inv, cocycleEval_of, FreeGroup.lift_apply_of]
/-- `cocycleEval` on `freeGroupOfList w` agrees with `posRelEval`. -/
@[simp, grind =] theorem cocycleEval_freeGroupOfList (w : List (Fin n)) (η : G) :
    cocycleEval ξ A_maps (freeGroupOfList w) η = posRelEval ξ A_maps w η := by
  induction w generalizing η with
  | nil => simp
  | cons i ws ih =>
    rw [freeGroupOfList_cons, cocycleEval_mul, cocycleEval_of, lift_freeGroupOfList, ih,
      posRelEval_cons]
end CocycleEval
/-- For a cotranslation `Z`, `cocycleEval` recovers `Z η (FreeGroup.lift ξ w)`. -/
theorem IsCotranslation.cocycleEval_eq (ξ : Fin n → G) {Z : G → G → A}
    (hZ : IsCotranslation Z) (w : FreeGroup (Fin n)) (η : G) :
    cocycleEval ξ (fun i η' ↦ Z η' (ξ i)) w η = Z η (FreeGroup.lift ξ w) := by
  induction w using FreeGroup.induction_on generalizing η with
  | one => simp [hZ.apply_one] | of i => simp | inv_of i _ => simp [hZ.inv_eq]
  | mul x y ihx ihy =>
    rw [cocycleEval_mul, ihx, ihy, map_mul, hZ η (FreeGroup.lift ξ y) (FreeGroup.lift ξ x)]
/-- Signed-word relation preservation for `A_maps` relative to `R : Set (FreeGroup (Fin n))`. -/
def PreservesGroupRelations (ξ : Fin n → G) (R : Set (FreeGroup (Fin n)))
    (A_maps : Fin n → G → A) : Prop := ∀ r ∈ R, ∀ η : G, cocycleEval ξ A_maps r η = 1
/-- Definitional equality for `PreservesGroupRelations`. -/
lemma preservesGroupRelations_def (ξ : Fin n → G) (R : Set (FreeGroup (Fin n)))
    (A_maps : Fin n → G → A) : PreservesGroupRelations ξ R A_maps =
      (∀ r ∈ R, ∀ η : G, cocycleEval ξ A_maps r η = 1) := rfl
/-- Characterization of `PreservesGroupRelations`. -/
lemma preservesGroupRelations_iff (ξ : Fin n → G) (R : Set (FreeGroup (Fin n)))
    (A_maps : Fin n → G → A) : PreservesGroupRelations ξ R A_maps ↔
      ∀ r ∈ R, ∀ η : G, cocycleEval ξ A_maps r η = 1 := Iff.rfl

private def cocycleVanishingSubgroup (ξ : Fin n → G) (A_maps : Fin n → G → A) :
    Subgroup (FreeGroup (Fin n)) where
  carrier := {w | FreeGroup.lift ξ w = 1 ∧ ∀ η : G, cocycleEval ξ A_maps w η = 1}
  one_mem' := ⟨map_one _, fun η ↦ cocycleEval_one ξ A_maps η⟩
  mul_mem' {u v} hu hv := ⟨by rw [map_mul, hu.1, hv.1, mul_one],
    fun η ↦ by rw [cocycleEval_mul, hv.1, one_mul, hu.2 η, hv.2 η, mul_one]⟩
  inv_mem' {u} hu := ⟨by rw [map_inv, hu.1, inv_one],
    fun η ↦ by rw [cocycleEval_inv, hu.1, inv_one, one_mul, hu.2 η, inv_one]⟩

private lemma cocycleEval_eq_of_lift_eq {ξ : Fin n → G} {R : Set (FreeGroup (Fin n))}
    (hker : MonoidHom.ker (FreeGroup.lift ξ) = Subgroup.normalClosure R)
    {A_maps : Fin n → G → A} (hpres : PreservesGroupRelations ξ R A_maps)
    {w₁ w₂ : FreeGroup (Fin n)} (heq : FreeGroup.lift ξ w₁ = FreeGroup.lift ξ w₂) (η : G) :
    cocycleEval ξ A_maps w₁ η = cocycleEval ξ A_maps w₂ η := by
  have hnorm : (cocycleVanishingSubgroup ξ A_maps).Normal := ⟨fun u hu g ↦ ⟨by simp [hu.1],
    fun η' ↦ by rw [cocycleEval_mul, cocycleEval_mul, hu.1, one_mul, hu.2 _, mul_one,
      cocycleEval_inv, map_inv, mul_inv_cancel]⟩⟩
  have hle : Subgroup.normalClosure R ≤ cocycleVanishingSubgroup ξ A_maps :=
    Subgroup.normalClosure_le_normal fun r hr ↦
      ⟨MonoidHom.mem_ker.mp (hker ▸ Subgroup.subset_normalClosure hr), hpres r hr⟩
  have hdiff : w₁ * w₂⁻¹ ∈ MonoidHom.ker (FreeGroup.lift ξ) := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
  have hv := (hle (hker ▸ hdiff)).2 (FreeGroup.lift ξ w₂ * η)
  conv_lhs => rw [show w₁ = (w₁ * w₂⁻¹) * w₂ by rw [mul_assoc, inv_mul_cancel, mul_one]]
  rw [cocycleEval_mul, hv, one_mul]

section EquivGroupRel
variable {ξ : Fin n → G} {R : Set (FreeGroup (Fin n))}
  (hsurj : Function.Surjective (FreeGroup.lift ξ))
  (hker : MonoidHom.ker (FreeGroup.lift ξ) = Subgroup.normalClosure R)
/-- Bijective correspondence between cotranslations `Z : G → G → A` and relation-preserving
families `A_maps : Fin n → G → A` for any presented group `(ξ, R)`. -/
noncomputable def preservesGroupRelationsEquiv : {Z : G → G → A // IsCotranslation Z} ≃
    {A_maps : Fin n → G → A // PreservesGroupRelations ξ R A_maps} where
  toFun Z := ⟨fun i η ↦ Z.1 η (ξ i), fun r hr η ↦ by
    rw [Z.2.cocycleEval_eq ξ r η,
      MonoidHom.mem_ker.mp (hker ▸ Subgroup.subset_normalClosure hr), Z.2.apply_one]⟩
  invFun A_maps := ⟨fun η g ↦ cocycleEval ξ A_maps.1 (Function.surjInv hsurj g) η, fun g h k ↦ by
    dsimp only
    have hprod : FreeGroup.lift ξ (Function.surjInv hsurj (k * h)) =
        FreeGroup.lift ξ (Function.surjInv hsurj k * Function.surjInv hsurj h) := by
      rw [Function.surjInv_eq hsurj (k * h), map_mul, Function.surjInv_eq hsurj k,
        Function.surjInv_eq hsurj h]
    rw [cocycleEval_eq_of_lift_eq hker A_maps.2 hprod g, cocycleEval_mul,
      Function.surjInv_eq hsurj h]⟩
  left_inv Z := Subtype.ext (funext₂ fun η g ↦ by
    dsimp only; rw [Z.2.cocycleEval_eq ξ (Function.surjInv hsurj g) η, Function.surjInv_eq hsurj g])
  right_inv A_maps := Subtype.ext (funext₂ fun i η ↦ by
    have heq : FreeGroup.lift ξ (Function.surjInv hsurj (ξ i)) = FreeGroup.lift ξ (.of i) := by
      rw [Function.surjInv_eq hsurj (ξ i), FreeGroup.lift_apply_of]
    exact (cocycleEval_eq_of_lift_eq hker A_maps.2 heq η).trans (cocycleEval_of ξ A_maps.1 i η))
/-- Forward evaluation of `preservesGroupRelationsEquiv`. -/
@[simp, grind =] lemma preservesGroupRelationsEquiv_apply
    (Z : {Z : G → G → A // IsCotranslation Z}) (i : Fin n) (η : G) :
    (preservesGroupRelationsEquiv (A := A) hsurj hker Z).1 i η = Z.1 η (ξ i) := rfl
/-- Generator evaluation of `(preservesGroupRelationsEquiv hsurj hker).symm`. -/
@[simp] lemma preservesGroupRelationsEquiv_symm_apply_gen
    (A_maps : {A_maps : Fin n → G → A // PreservesGroupRelations ξ R A_maps}) (i : Fin n)
    (η : G) : ((preservesGroupRelationsEquiv (A := A) hsurj hker).symm A_maps).1 η (ξ i) =
      A_maps.1 i η := by
  have heq : FreeGroup.lift ξ (Function.surjInv hsurj (ξ i)) = FreeGroup.lift ξ (.of i) := by
    rw [Function.surjInv_eq hsurj (ξ i), FreeGroup.lift_apply_of]
  exact (cocycleEval_eq_of_lift_eq hker A_maps.2 heq η).trans (cocycleEval_of ξ A_maps.1 i η)

/-- Solution equivalence for Proposition 3.18: a map `x : G → X` satisfies the multivariable
nonautonomous difference equation `x (ξ i * η) = A_maps.1 i η • x η` for all `i, η` iff
`x (g * η) = Z.1 η g • x η` for all `η, g`, where `Z` is the cotranslation associated to
`A_maps`. -/
theorem multivariableDifferenceEq_iff_cotranslation {X : Type*} [MulAction A X]
    (A_maps : {A_maps : Fin n → G → A // PreservesGroupRelations ξ R A_maps}) (x : G → X) :
    (∀ i : Fin n, ∀ η : G, x (ξ i * η) = A_maps.1 i η • x η) ↔
      (∀ η g : G, x (g * η) =
        ((preservesGroupRelationsEquiv (A := A) hsurj hker).symm A_maps).1 η g • x η) := by
  set Z := (preservesGroupRelationsEquiv (A := A) hsurj hker).symm A_maps
  refine ⟨fun hstep η g ↦ ?_, fun hsol i η ↦ ?_⟩
  · have hword : ∀ w : FreeGroup (Fin n), ∀ η' : G,
        x (FreeGroup.lift ξ w * η') = Z.1 η' (FreeGroup.lift ξ w) • x η' := fun w ↦ by
      induction w using FreeGroup.induction_on with
      | one => intro η'; simp [Z.2.apply_one]
      | of i =>
        intro η'
        rw [FreeGroup.lift_apply_of, preservesGroupRelationsEquiv_symm_apply_gen]
        exact hstep i η'
      | inv_of i _ =>
        intro η'
        have hstepi := hstep i ((ξ i)⁻¹ * η')
        rw [← mul_assoc, mul_inv_cancel, one_mul] at hstepi
        have hinv : Z.1 η' (ξ i)⁻¹ = (A_maps.1 i ((ξ i)⁻¹ * η'))⁻¹ := by
          rw [← preservesGroupRelationsEquiv_symm_apply_gen (A := A) hsurj hker A_maps i]
          change Z.1 η' (ξ i)⁻¹ = (Z.1 ((ξ i)⁻¹ * η') (ξ i))⁻¹
          rw [Z.2.inv_eq, mul_inv_cancel_left]
        rw [map_inv, FreeGroup.lift_apply_of, hinv, hstepi, inv_smul_smul]
      | mul u v ihu ihv =>
        intro η'
        rw [map_mul, mul_assoc, ihu (FreeGroup.lift ξ v * η'), ihv η',
          Z.2 η' (FreeGroup.lift ξ v) (FreeGroup.lift ξ u), mul_smul]
    simpa [Function.surjInv_eq hsurj g] using hword (Function.surjInv hsurj g) η
  · simpa [Z, preservesGroupRelationsEquiv_symm_apply_gen] using hsol η (ξ i)
end EquivGroupRel

/-- Specialization of `preservesGroupRelationsEquiv` to `PresentedGroup R`. -/
noncomputable def preservesGroupRelationsPresentedGroupEquiv (R : Set (FreeGroup (Fin n))) :
    {Z : PresentedGroup R → PresentedGroup R → A // IsCotranslation Z} ≃
      {A_maps : Fin n → PresentedGroup R → A //
        PreservesGroupRelations (PresentedGroup.of : Fin n → PresentedGroup R) R A_maps} :=
  preservesGroupRelationsEquiv (by
      rw [FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of) (PresentedGroup.mk R)
        (fun _ ↦ rfl)]; exact PresentedGroup.mk_surjective R)
    (by ext w; rw [MonoidHom.mem_ker, FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
      (PresentedGroup.mk R) (fun _ ↦ rfl), PresentedGroup.mk_eq_one_iff])

/-- Positive-word relation preservation on `R_pos` is equivalent to signed relation preservation on
`freeGroupOfList '' R_pos`. -/
theorem preservesPositiveRelations_iff_preservesGroupRelations (ξ : Fin n → G)
    (R_pos : Set (List (Fin n))) (A_maps : Fin n → G → A) : PreservesPositiveRelations ξ R_pos
      A_maps ↔ PreservesGroupRelations ξ (freeGroupOfList '' R_pos) A_maps :=
  ⟨fun h _ ⟨w, hw, hr⟩ η ↦ hr ▸ (cocycleEval_freeGroupOfList ξ A_maps w η).trans (h w hw η),
   fun h w hw η ↦ (cocycleEval_freeGroupOfList ξ A_maps w η).symm.trans
     (h (freeGroupOfList w) ⟨w, hw, rfl⟩ η)⟩

section EquivPosRel
variable {ξ : Fin n → G} {R_pos : Set (List (Fin n))}
  (hsurj : Function.Surjective (FreeGroup.lift ξ))
  (hker : Subgroup.normalClosure (freeGroupOfList '' R_pos) = MonoidHom.ker (FreeGroup.lift ξ))
/-- Bijective correspondence between cotranslations and positive-word relation-preserving families
when `freeGroupOfList '' R_pos` generates `MonoidHom.ker (FreeGroup.lift ξ)` and `FreeGroup.lift ξ`
is surjective. -/
noncomputable def preservesPositiveRelationsEquiv : {Z : G → G → A // IsCotranslation Z} ≃
    {A_maps : Fin n → G → A // PreservesPositiveRelations ξ R_pos A_maps} :=
  (preservesGroupRelationsEquiv hsurj hker.symm).trans (Equiv.subtypeEquivRight fun A_maps ↦
    (preservesPositiveRelations_iff_preservesGroupRelations ξ R_pos A_maps).symm)
/-- Forward evaluation of `preservesPositiveRelationsEquiv`. -/
@[simp, grind =] lemma preservesPositiveRelationsEquiv_apply
    (Z : {Z : G → G → A // IsCotranslation Z}) (i : Fin n) (η : G) :
    (preservesPositiveRelationsEquiv (A := A) hsurj hker Z).1 i η = Z.1 η (ξ i) := rfl
/-- Generator evaluation of `(preservesPositiveRelationsEquiv hsurj hker).symm`. -/
@[simp] lemma preservesPositiveRelationsEquiv_symm_apply_gen
    (A_maps : {A_maps : Fin n → G → A // PreservesPositiveRelations ξ R_pos A_maps}) (i : Fin n)
    (η : G) : ((preservesPositiveRelationsEquiv (A := A) hsurj hker).symm A_maps).1 η (ξ i) =
      A_maps.1 i η := preservesGroupRelationsEquiv_symm_apply_gen hsurj hker.symm _ i η
end EquivPosRel
end Presentations

/-! ### Positive Witness on `ZMod 2` and Counterexample on `ℤ × ℤ` -/

section Witnesses
private lemma presentedGroup_toGroup_mk {G : Type u} [Group G] {n : ℕ} {ξ : Fin n → G}
    {R : Set (FreeGroup (Fin n))} (hlift : ∀ r ∈ R, FreeGroup.lift ξ r = 1)
    (w : FreeGroup (Fin n)) :
    PresentedGroup.toGroup hlift (PresentedGroup.mk R w) = FreeGroup.lift ξ w :=
  (FreeGroup.lift_unique ((PresentedGroup.toGroup hlift).comp (PresentedGroup.mk R))
    (fun _ ↦ PresentedGroup.toGroup.of hlift)).symm

/-- Generator `1` for `Multiplicative (ZMod 2)`. -/
def zmod2Gen : Fin 1 → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd 1

/-- Positive presentation of `Multiplicative (ZMod 2)` via `R_pos = {[0, 0]}`. -/
theorem zmod2_presentation_surj_and_ker : Function.Surjective (FreeGroup.lift zmod2Gen) ∧
    Subgroup.normalClosure (freeGroupOfList '' ({[0, 0]} : Set (List (Fin 1)))) =
      MonoidHom.ker (FreeGroup.lift zmod2Gen) := by
  refine ⟨fun g ↦ ?_, ?_⟩
  · rcases eq_or_ne g.toAdd 0 with h0 | h0
    · exact ⟨1, Multiplicative.toAdd.injective (by simpa using h0.symm)⟩
    · exact ⟨FreeGroup.of 0, Multiplicative.toAdd.injective (by
        have hlt := g.toAdd.val_lt
        have hne : g.toAdd.val ≠ 0 := fun h ↦ h0 (ZMod.val_injective 2 (by simpa using h))
        have hv : g.toAdd = 1 := ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)
        simp [zmod2Gen, hv])⟩
  · let R : Set (FreeGroup (Fin 1)) := freeGroupOfList '' {[0, 0]}
    have hlift : ∀ r ∈ R, FreeGroup.lift zmod2Gen r = 1 := by
      rintro _ ⟨w', hw', rfl⟩; rw [Set.mem_singleton_iff] at hw'; subst hw'
      rw [lift_freeGroupOfList]; simp [zmod2Gen, ← ofAdd_add]; rfl
    refine le_antisymm (PresentedGroup.closure_rels_subset_ker hlift) fun w hw ↦ ?_
    have hsq : PresentedGroup.of (rels := R) 0 * PresentedGroup.of (rels := R) 0 = 1 := by
      change PresentedGroup.mk R (FreeGroup.of 0) * PresentedGroup.mk R (FreeGroup.of 0) = 1
      rw [← map_mul]; exact PresentedGroup.one_of_mem ⟨[0, 0], rfl, by simp [freeGroupOfList]⟩
    have hcases : ∀ z : FreeGroup (Fin 1),
        PresentedGroup.mk R z = 1 ∨ PresentedGroup.mk R z = PresentedGroup.of 0 := fun z ↦ by
      induction z using FreeGroup.induction_on with
      | one => exact Or.inl rfl | of i => rw [Fin.eq_zero i]; exact Or.inr rfl
      | inv_of i _ => rw [Fin.eq_zero i]; right; rw [map_inv]; exact inv_eq_of_mul_eq_one_right hsq
      | mul _ _ hx hy => rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h', hsq]
    rcases hcases w with h1 | h0
    · exact PresentedGroup.mk_eq_one_iff.mp h1
    · exfalso; have heval := congrArg (PresentedGroup.toGroup hlift) h0
      rw [presentedGroup_toGroup_mk, MonoidHom.mem_ker.mp hw, PresentedGroup.toGroup.of] at heval
      have h01 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd heval; revert h01; decide

/-- Standard basis generators `ξ₀ = (1, 0)` and `ξ₁ = (0, 1)` of `Multiplicative (ℤ × ℤ)`. -/
def intProdGen : Fin 2 → Multiplicative (ℤ × ℤ)
  | ⟨0, _⟩ => Multiplicative.ofAdd (1, 0) | ⟨1, _⟩ => Multiplicative.ofAdd (0, 1)
@[simp] private lemma intProdGen_zero : intProdGen 0 = Multiplicative.ofAdd (1, 0) := rfl
@[simp] private lemma intProdGen_one : intProdGen 1 = Multiplicative.ofAdd (0, 1) := rfl

/-- No nonempty positive word in `intProdGen` evaluates to `1` in `Multiplicative (ℤ × ℤ)`. -/
theorem intProdGen_pos_rel_eq_nil (w : List (Fin 2)) (hw : (w.map intProdGen).prod = 1) :
    w = [] := by
  have hstep : ∀ i : Fin 2, (Multiplicative.toAdd (intProdGen i)).1 +
      (Multiplicative.toAdd (intProdGen i)).2 = 1 := fun ⟨k, hk⟩ ↦ match k, hk with
    | 0, _ => rfl | 1, _ => rfl | _ + 2, h => absurd h (by omega)
  have hsum : ∀ u : List (Fin 2), (Multiplicative.toAdd (u.map intProdGen).prod).1 +
      (Multiplicative.toAdd (u.map intProdGen).prod).2 = (u.length : ℤ) := fun u ↦ by
    induction u with
    | nil => simp
    | cons i us ih =>
      rw [List.map_cons, List.prod_cons, toAdd_mul, Prod.fst_add, Prod.snd_add, List.length_cons]
      have hi := hstep i; simp only [Nat.cast_add, Nat.cast_one]; omega
  have hlen := hsum w; rw [hw] at hlen
  simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, add_zero] at hlen
  exact List.eq_nil_of_length_eq_zero (Int.ofNat.inj hlen.symm)

/-- Any family `A_maps` preserves every set of valid positive relators of `intProdGen`. -/
theorem preservesPositiveRelations_intProdGen_all {A : Type v} [Group A]
    (R_pos : Set (List (Fin 2))) (hR : ∀ w ∈ R_pos, (w.map intProdGen).prod = 1)
    (A_maps : Fin 2 → Multiplicative (ℤ × ℤ) → A) :
    PreservesPositiveRelations intProdGen R_pos A_maps := fun w hw _ ↦ by
  rw [intProdGen_pos_rel_eq_nil w (hR w hw), posRelEval_nil]

/-- Explicit family `A_maps` on `Multiplicative (ℤ × ℤ)` with `A₀(η) = 1` and `A₁(x, y) = x`. -/
def badIntProdMaps : Fin 2 → Multiplicative (ℤ × ℤ) → Multiplicative ℤ
  | ⟨0, _⟩, _ => 1 | ⟨1, _⟩, η => Multiplicative.ofAdd (Multiplicative.toAdd η).1

/-- `badIntProdMaps` preserves all valid positive relators (including `R_pos = ∅`). -/
theorem badIntProdMaps_preservesPositiveRelations :
    PreservesPositiveRelations intProdGen {w : List (Fin 2) | (w.map intProdGen).prod = 1}
      badIntProdMaps ∧
    PreservesPositiveRelations intProdGen (∅ : Set (List (Fin 2))) badIntProdMaps :=
  ⟨preservesPositiveRelations_intProdGen_all _ (fun _ h ↦ h) badIntProdMaps,
    preservesPositiveRelations_intProdGen_all ∅ (fun _ h ↦ h.elim) badIntProdMaps⟩

/-- `badIntProdMaps` does not extend to any cotranslation on `Multiplicative (ℤ × ℤ)`. -/
theorem badIntProdMaps_not_cotranslation :
    ¬ ∃ Z : Multiplicative (ℤ × ℤ) → Multiplicative (ℤ × ℤ) → Multiplicative ℤ,
      IsCotranslation Z ∧ ∀ i η, Z η (intProdGen i) = badIntProdMaps i η := by
  rintro ⟨Z, hZ, hgen⟩
  have h1 := hZ 1 (intProdGen 1) (intProdGen 0); have h2 := hZ 1 (intProdGen 0) (intProdGen 1)
  have hcomm : intProdGen 0 * intProdGen 1 = intProdGen 1 * intProdGen 0 := by simp [← ofAdd_add]
  rw [hcomm, h2, mul_one, mul_one, hgen 0 (intProdGen 1), hgen 1 1, hgen 1 (intProdGen 0),
    hgen 0 1] at h1
  dsimp [badIntProdMaps] at h1; simp only [mul_one] at h1
  have h01 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1; omega

/-- Single commutator relator for `ℤ × ℤ`. -/
def intProdCommRel : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹}
/-- The signed commutator presentation `(intProdGen, intProdCommRel)` presents
`Multiplicative (ℤ × ℤ)` and detects that `badIntProdMaps` fails relation preservation. -/
theorem intProd_commutator_presentation_and_failure :
    Function.Surjective (FreeGroup.lift intProdGen) ∧
      MonoidHom.ker (FreeGroup.lift intProdGen) = Subgroup.normalClosure intProdCommRel ∧
      ¬ PreservesGroupRelations intProdGen intProdCommRel badIntProdMaps := by
  have hlift_rel : ∀ r ∈ intProdCommRel, FreeGroup.lift intProdGen r = 1 := by
    rintro r rfl; simp [← ofAdd_add, ← ofAdd_neg]
  refine ⟨fun g ↦ ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd g).1 *
      FreeGroup.of 1 ^ (Multiplicative.toAdd g).2, by
      simp [map_mul, map_zpow, ← ofAdd_zsmul, ← ofAdd_add]⟩,
    le_antisymm (fun w hw ↦ ?_) (PresentedGroup.closure_rels_subset_ker hlift_rel), fun hpres ↦ ?_⟩
  · let x₀ : PresentedGroup intProdCommRel := PresentedGroup.of 0
    let x₁ : PresentedGroup intProdCommRel := PresentedGroup.of 1
    have hcomm : Commute x₀ x₁ := by
      have hrel1 : x₀ * x₁ * x₀⁻¹ * x₁⁻¹ = 1 := by
        dsimp only [x₀, x₁, PresentedGroup.of]
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
        exact PresentedGroup.one_of_mem (Set.mem_singleton _)
      calc x₀ * x₁ = (x₀ * x₁ * x₀⁻¹ * x₁⁻¹) * (x₁ * x₀) := by simp [mul_assoc]
        _ = x₁ * x₀ := by rw [hrel1, one_mul]
    have hform : ∀ z : FreeGroup (Fin 2), ∃ a b : ℤ,
        PresentedGroup.mk intProdCommRel z = x₀ ^ a * x₁ ^ b := fun z ↦ by
      induction z using FreeGroup.induction_on with
      | one => exact ⟨0, 0, by simp⟩
      | of i => fin_cases i <;> [exact ⟨1, 0, by simp [x₀, PresentedGroup.of]⟩;
          exact ⟨0, 1, by simp [x₁, PresentedGroup.of]⟩]
      | inv_of i _ => fin_cases i <;> [exact ⟨-1, 0, by simp [x₀, PresentedGroup.of]⟩;
          exact ⟨0, -1, by simp [x₁, PresentedGroup.of]⟩]
      | mul _ _ hu hv =>
        obtain ⟨a₁, b₁, hu⟩ := hu; obtain ⟨a₂, b₂, hv⟩ := hv; refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        rw [map_mul, hu, hv, zpow_add, zpow_add, mul_assoc, ← mul_assoc (x₁ ^ b₁),
          ((hcomm.symm.zpow_left b₁).zpow_right a₂).eq]; simp only [mul_assoc]
    obtain ⟨a, b, hab⟩ := hform w
    have hpow : Multiplicative.ofAdd (a, b) = 1 := by
      have hev := congrArg (PresentedGroup.toGroup hlift_rel) hab
      rw [presentedGroup_toGroup_mk, MonoidHom.mem_ker.mp hw, map_mul, map_zpow, map_zpow,
        PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at hev
      simpa [← ofAdd_zsmul, ← ofAdd_add] using hev.symm
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨congrArg (fun z ↦ (Multiplicative.toAdd z).1) hpow,
      congrArg (fun z ↦ (Multiplicative.toAdd z).2) hpow⟩
    rw [zpow_zero, zpow_zero, mul_one] at hab; exact PresentedGroup.mk_eq_one_iff.mp hab
  · have hr := hpres _ (Set.mem_singleton _) 1
    simp only [cocycleEval_mul, cocycleEval_inv, cocycleEval_of, map_inv,
      FreeGroup.lift_apply_of] at hr; simp [badIntProdMaps, intProdGen] at hr
end Witnesses
end Papers.arxiv_2306_17655
