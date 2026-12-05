module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico M. Vitale, "Completion under strong
   homotopy cokernels", arXiv:2310.00279, https://arxiv.org/abs/2310.00279, DOI:
   https://doi.org/10.70930/tac/p06rr0xs. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00279.ReducedInterchange

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Homotopy Cokernels, Presentation in `Arrow A`, and Pushout Construction

This module formalizes the first part of Section 3 of *Completion under strong homotopy cokernels*
(Enrico M. Vitale, `arXiv:2310.00279`) under standard Lean axioms:

- heterogeneous whiskering helpers (`heq_congr_eq`, `heq_whiskerLeft_*`, `heq_whiskerRight_*`,
  `whiskerLeft_iso_cancel`, `whiskerRight_iso_cancel`) and middle-object isomorphism invariance
  (`isStrongHomotopyKernel_of_iso_mid`, `isStrongHomotopyCokernel_of_iso_mid`);
- uniqueness up to unique isomorphism (`existsUnique_homotopyCokernel_iso`), invariance of
  strongness across isomorphic homotopy cokernels
  (`isStrongHomotopyCokernel_of_isHomotopyCokernel`),
  functoriality on commutative squares (`homotopyCokernelMap`, `existsUnique_homotopyCokernelMap`,
  `homotopyCokernelMap_id`, `homotopyCokernelMap_comp`), induced nullhomotopies from diagonal
  fillers (`strongHomotopyCokernelMapNullhomotopy`,
  `existsUnique_strongHomotopyCokernelMapNullhomotopy`), and right-side arrow and nullhomotopy
  cancellation (`homotopyCokernel_hom_ext`, `strongHomotopyCokernel_nullhomotopy_ext`);
- presentation of objects, morphisms, and nullhomotopies in `(Arrow A, Θ_Δ)` via `gammaFunctor`
  and `Θ_Δ`-cokernels (`gammaCokernelLeg`, `gammaCokernelNullhomotopy`,
  `isStrongHomotopyKernel_gamma`, `isStrongHomotopyCokernel_gamma`,
  `eq_homotopyCokernelMap_gamma`, `existsUnique_homotopyCokernelMap_gamma`,
  `eq_strongHomotopyCokernelMapNullhomotopy_gamma`,
  `existsUnique_strongHomotopyCokernelMapNullhomotopy_gamma`);
- existence and explicit pushout description of strong `Θ_Δ`-cokernels in `Arrow A`
  (`arrow_exists_isStrongHomotopyCokernel`, `arrow_isStrongHomotopyCokernel_of_isPushout`).

## Main declarations

- `Papers.arxiv_2310_00279.heq_congr_eq`, `heq_whiskerLeft_congr_eq`,
  `heq_whiskerRight_congr_eq`, `heq_whiskerLeft_id`, `heq_whiskerRight_id`,
  `heq_whiskerLeft_comp`, `heq_whiskerRight_comp`, `heq_whiskerRight_whiskerLeft`,
  `whiskerLeft_iso_cancel`, `whiskerRight_iso_cancel`
- `Papers.arxiv_2310_00279.isStrongHomotopyKernel_congr_eq`,
  `isStrongHomotopyCokernel_congr_eq`, `isStrongHomotopyKernel_of_iso_mid`,
  `isStrongHomotopyCokernel_of_iso_mid`
- `Papers.arxiv_2310_00279.existsUnique_homotopyCokernel_iso`,
  `isStrongHomotopyCokernel_of_isHomotopyCokernel`, `homotopyCokernelMap`,
  `existsUnique_homotopyCokernelMap`, `homotopyCokernelMap_id`, `homotopyCokernelMap_comp`,
  `strongHomotopyCokernelMapNullhomotopy`, `existsUnique_strongHomotopyCokernelMapNullhomotopy`,
  `homotopyCokernel_hom_ext`, `strongHomotopyCokernel_nullhomotopy_ext`
- `Papers.arxiv_2310_00279.gammaCokernelLeg`, `gammaCokernelNullhomotopy`,
  `isStrongHomotopyKernel_gamma`, `isStrongHomotopyCokernel_gamma`,
  `eq_homotopyCokernelMap_gamma`, `eq_strongHomotopyCokernelMapNullhomotopy_gamma`
- `Papers.arxiv_2310_00279.arrow_exists_isStrongHomotopyCokernel`,
  `arrow_isStrongHomotopyCokernel_of_isPushout`

## Source correspondence

Corresponds to `main.tex` (`\label{SecHCok}`, `arXiv:2310.00279`):
- `\label{DefHKer}` -> `CategoryTheory.NullhomotopyStructure.IsHomotopyCokernel`,
  `CategoryTheory.NullhomotopyStructure.IsStrongHomotopyCokernel`
- `\label{RemNofCof}` (1) -> `existsUnique_homotopyCokernel_iso`,
  `isStrongHomotopyCokernel_of_isHomotopyCokernel`
- `\label{RemNofCof}` (2) -> `homotopyCokernelMap`, `existsUnique_homotopyCokernelMap`,
  `homotopyCokernelMap_id`, `homotopyCokernelMap_comp`
- `\label{RemNofCof}` (3) -> `strongHomotopyCokernelMapNullhomotopy`,
  `existsUnique_strongHomotopyCokernelMapNullhomotopy`
- `\label{RemNofCof}` (4) -> `homotopyCokernel_hom_ext`,
  `strongHomotopyCokernel_nullhomotopy_ext`
- `\label{RemCofCompl}` (1)–(3) -> `gammaCokernelLeg`, `gammaCokernelNullhomotopy`,
  `isStrongHomotopyKernel_gamma`, `isStrongHomotopyCokernel_gamma`,
  `eq_homotopyCokernelMap_gamma`, `existsUnique_homotopyCokernelMap_gamma`,
  `eq_strongHomotopyCokernelMapNullhomotopy_gamma`,
  `existsUnique_strongHomotopyCokernelMapNullhomotopy_gamma`
- `\label{PropCofNofArr}` -> `arrow_exists_isStrongHomotopyCokernel`
- `\label{TextCofArr}` -> `arrow_isStrongHomotopyCokernel_of_isPushout`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## Heterogeneous whiskering helpers -/

section HEqHelpers

universe w v u

variable {B : Type u} [Category.{v} B] {Θ : NullhomotopyStructure.{w} B}

lemma heq_congr_eq {X Y : B} {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (φ : Θ.hom g₁) :
    HEq (Θ.congr h φ) φ := by
  subst h
  rfl

lemma heq_whiskerLeft_congr_eq {W X Y : B} {f₁ f₂ : W ⟶ X} {g₁ g₂ : X ⟶ Y}
    {φ₁ : Θ.hom g₁} {φ₂ : Θ.hom g₂} (hf : f₁ = f₂) (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂) :
    HEq (Θ.whiskerLeft f₁ φ₁) (Θ.whiskerLeft f₂ φ₂) := by
  subst hf hg
  cases eq_of_heq hφ
  rfl

lemma heq_whiskerRight_congr_eq {X Y Z : B} {g₁ g₂ : X ⟶ Y} {h₁ h₂ : Y ⟶ Z}
    {φ₁ : Θ.hom g₁} {φ₂ : Θ.hom g₂} (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂) (hh : h₁ = h₂) :
    HEq (Θ.whiskerRight φ₁ h₁) (Θ.whiskerRight φ₂ h₂) := by
  subst hg hh
  cases eq_of_heq hφ
  rfl

lemma heq_whiskerLeft_id {X Y : B} {g : X ⟶ Y} (φ : Θ.hom g) :
    HEq (Θ.whiskerLeft (𝟙 X) φ) φ :=
  (heq_congr_eq (Category.id_comp g) _).symm.trans (by simp)

lemma heq_whiskerRight_id {X Y : B} {g : X ⟶ Y} (φ : Θ.hom g) :
    HEq (Θ.whiskerRight φ (𝟙 Y)) φ :=
  (heq_congr_eq (Category.comp_id g) _).symm.trans (by simp)

lemma heq_whiskerLeft_comp {V W X Y : B} {g : X ⟶ Y} (f' : V ⟶ W) (f : W ⟶ X) (φ : Θ.hom g) :
    HEq (Θ.whiskerLeft (f' ≫ f) φ) (Θ.whiskerLeft f' (Θ.whiskerLeft f φ)) :=
  (heq_congr_eq (Category.assoc f' f g) _).symm.trans (by simp)

lemma heq_whiskerRight_comp {X Y Z V : B} {g : X ⟶ Y} (φ : Θ.hom g) (h : Y ⟶ Z) (h' : Z ⟶ V) :
    HEq (Θ.whiskerRight φ (h ≫ h')) (Θ.whiskerRight (Θ.whiskerRight φ h) h') :=
  (heq_congr_eq (Category.assoc g h h').symm _).symm.trans (by simp)

lemma heq_whiskerRight_whiskerLeft {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ.hom g)
    (h : Y ⟶ Z) :
    HEq (Θ.whiskerRight (Θ.whiskerLeft f φ) h) (Θ.whiskerLeft f (Θ.whiskerRight φ h)) :=
  (heq_congr_eq (Category.assoc f g h) _).symm.trans (by simp)

lemma whiskerLeft_iso_cancel {W X Y : B} {e' : X ⟶ W} {e : W ⟶ X} (h : e' ≫ e = 𝟙 X)
    {g : X ⟶ Y} (φ : Θ.hom g) :
    HEq (Θ.whiskerLeft e' (Θ.whiskerLeft e φ)) φ :=
  (heq_whiskerLeft_comp e' e φ).symm.trans <|
    (heq_whiskerLeft_congr_eq h rfl HEq.rfl).trans (heq_whiskerLeft_id φ)

lemma whiskerRight_iso_cancel {X Y Z : B} {g : X ⟶ Y} (φ : Θ.hom g) {e : Y ⟶ Z} {e' : Z ⟶ Y}
    (h : e ≫ e' = 𝟙 Y) :
    HEq (Θ.whiskerRight (Θ.whiskerRight φ e) e') φ :=
  (heq_whiskerRight_comp φ e e').symm.trans <|
    (heq_whiskerRight_congr_eq rfl HEq.rfl h).trans (heq_whiskerRight_id φ)

end HEqHelpers

/-! ## Homotopy cokernel properties: uniqueness, functoriality, nullhomotopies, cancellation -/

section CokernelAPI

universe w v u

variable {B : Type u} [Category.{v} B] {Θ : NullhomotopyStructure.{w} B}

lemma isStrongHomotopyKernel_congr_eq {N X Y : B} {n₁ n₂ : N ⟶ X} {g₁ g₂ : X ⟶ Y}
    {ν₁ : Θ.hom (n₁ ≫ g₁)} (hs : Θ.IsStrongHomotopyKernel n₁ g₁ ν₁) (hn : n₁ = n₂) (hg : g₁ = g₂)
    {ν₂ : Θ.hom (n₂ ≫ g₂)} (hν : HEq ν₁ ν₂) :
    Θ.IsStrongHomotopyKernel n₂ g₂ ν₂ := by
  subst hn hg
  cases eq_of_heq hν
  exact hs

lemma isStrongHomotopyCokernel_congr_eq {X Y Q : B} {g₁ g₂ : X ⟶ Y} {q₁ q₂ : Y ⟶ Q}
    {θ₁ : Θ.hom (g₁ ≫ q₁)} (hs : Θ.IsStrongHomotopyCokernel g₁ q₁ θ₁) (hg : g₁ = g₂) (hq : q₁ = q₂)
    {θ₂ : Θ.hom (g₂ ≫ q₂)} (hθ : HEq θ₁ θ₂) :
    Θ.IsStrongHomotopyCokernel g₂ q₂ θ₂ := by
  subst hg hq
  cases eq_of_heq hθ
  exact hs

/-- Transport `IsStrongHomotopyKernel` across an isomorphism `e : X ≅ X'` on the middle object. -/
theorem isStrongHomotopyKernel_of_iso_mid {N X X' Y : B} {n : N ⟶ X} {g : X ⟶ Y}
    {ν : Θ.hom (n ≫ g)} (hs : Θ.IsStrongHomotopyKernel n g ν) (e : X ≅ X') :
    Θ.IsStrongHomotopyKernel (n ≫ e.hom) (e.inv ≫ g) (Θ.congr (by simp) ν) := by
  have he : ∀ {W : B} (u : W ⟶ N),
      HEq (Θ.whiskerLeft u (Θ.congr (by simp : n ≫ g = (n ≫ e.hom) ≫ e.inv ≫ g) ν))
        (Θ.whiskerLeft u ν) :=
    fun u ↦ heq_whiskerLeft_congr_eq rfl (by simp) (heq_congr_eq _ _)
  refine ⟨fun W f φ ↦ ?_, fun W f φ hφ ↦ ?_⟩
  · let φ' : Θ.hom ((f ≫ e.inv) ≫ g) := Θ.congr (Category.assoc f e.inv g).symm φ
    refine ⟨hs.1.lift (f ≫ e.inv) φ', ⟨by simp, (he _).trans <|
        (hs.1.heq_whiskerLeft_lift _ _).trans (heq_congr_eq _ _)⟩,
      fun u ⟨hu, hφu⟩ ↦ hs.1.eq_lift ((e.eq_comp_inv).2 (by simpa [Category.assoc] using hu)) <|
        (he u).symm.trans (hφu.trans (heq_congr_eq _ _).symm)⟩
  · let φ' : Θ.hom (f ≫ n) := Θ.congr (by simp [Category.assoc]) (Θ.whiskerRight φ e.inv)
    have hcompat : HEq (Θ.whiskerRight φ' g) (Θ.whiskerLeft f ν) :=
      (heq_whiskerRight_congr_eq (by simp [Category.assoc]) (heq_congr_eq _ _) rfl).trans <|
        (heq_whiskerRight_comp φ e.inv g).symm.trans <| hφ.trans (he f)
    refine ⟨hs.liftHom f φ' hcompat, eq_of_heq ?_, fun ψ hψ ↦ hs.eq_liftHom (eq_of_heq ?_)⟩
    · refine (heq_whiskerRight_comp _ n e.hom).trans <|
        (heq_whiskerRight_congr_eq rfl (heq_of_eq (hs.whiskerRight_liftHom f φ' hcompat)) rfl).trans
        ?_
      exact (heq_whiskerRight_congr_eq (by simp [Category.assoc]) (heq_congr_eq _ _) rfl).trans
        (whiskerRight_iso_cancel φ e.inv_hom_id)
    · refine (heq_whiskerRight_id _).symm.trans <|
        (heq_whiskerRight_congr_eq rfl HEq.rfl e.hom_inv_id.symm).trans ?_
      refine (heq_whiskerRight_comp _ _ _).trans <|
        (heq_whiskerRight_congr_eq (by simp) (heq_whiskerRight_comp ψ n e.hom).symm rfl).trans ?_
      exact (heq_whiskerRight_congr_eq rfl (heq_of_eq hψ) rfl).trans (heq_congr_eq _ _).symm

/-- Transport `IsStrongHomotopyCokernel` across an isomorphism `e : Y ≅ Y'` on the middle object.
-/
theorem isStrongHomotopyCokernel_of_iso_mid {X Y Y' Q : B} {g : X ⟶ Y} {q : Y ⟶ Q}
    {θ : Θ.hom (g ≫ q)} (hs : Θ.IsStrongHomotopyCokernel g q θ) (e : Y ≅ Y') :
    Θ.IsStrongHomotopyCokernel (g ≫ e.hom) (e.inv ≫ q) (Θ.congr (by simp) θ) := by
  have hk := isStrongHomotopyKernel_of_iso_mid
    ((NullhomotopyStructure.isStrongHomotopyKernel_op_iff Θ g q θ).2 hs) e.symm.op
  exact (NullhomotopyStructure.isStrongHomotopyKernel_op_iff Θ (g ≫ e.hom) (e.inv ≫ q) _).1
    (isStrongHomotopyKernel_congr_eq hk rfl rfl
      ((heq_congr_eq (Θ := Θ.op) _ _).trans (heq_congr_eq (Θ := Θ) _ _).symm))

/-- Two `Θ`-homotopy cokernels of the same morphism `g` are connected by a unique compatible
isomorphism. -/
theorem existsUnique_homotopyCokernel_iso {X Y Q₁ Q₂ : B} {g : X ⟶ Y} {q₁ : Y ⟶ Q₁}
    {q₂ : Y ⟶ Q₂} {θ₁ : Θ.hom (g ≫ q₁)} {θ₂ : Θ.hom (g ≫ q₂)}
    (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁) (hc₂ : Θ.IsHomotopyCokernel g q₂ θ₂) :
    ∃! e : Q₁ ≅ Q₂, q₁ ≫ e.hom = q₂ ∧ HEq (Θ.whiskerRight θ₁ e.hom) θ₂ :=
  ⟨hc₁.uniqueIso hc₂, ⟨hc₁.comp_uniqueIso_hom hc₂, hc₁.heq_whiskerRight_uniqueIso_hom hc₂⟩,
    fun _ ⟨heq, heθ⟩ ↦ Iso.ext (hc₁.eq_uniqueIso_hom hc₂ heq heθ)⟩

/-- If an arrow `g` admits two `Θ`-homotopy cokernels and one of them is strong, then the other
is strong as well. -/
theorem isStrongHomotopyCokernel_of_isHomotopyCokernel {X Y Q₁ Q₂ : B} {g : X ⟶ Y}
    {q₁ : Y ⟶ Q₁} {q₂ : Y ⟶ Q₂} {θ₁ : Θ.hom (g ≫ q₁)} {θ₂ : Θ.hom (g ≫ q₂)}
    (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁) (hs₂ : Θ.IsStrongHomotopyCokernel g q₂ θ₂) :
    Θ.IsStrongHomotopyCokernel g q₁ θ₁ :=
  NullhomotopyStructure.IsStrongHomotopyCokernel.of_isHomotopyCokernel hc₁ hs₂

/-- Induced morphism between `Θ`-homotopy cokernels determined by a commutative square
`w : f ≫ b = a ≫ f₀`. -/
noncomputable def homotopyCokernelMap {A A₀ B' B₀ QA QB : B} {a : A ⟶ A₀} {b : B' ⟶ B₀}
    {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb)) : QA ⟶ QB :=
  hcA.desc (f₀ ≫ cb)
    (Θ.congr (by rw [← Category.assoc, w, Category.assoc]) (Θ.whiskerLeft f γb))

@[reassoc (attr := simp)]
lemma comp_homotopyCokernelMap {A A₀ B' B₀ QA QB : B} {a : A ⟶ A₀} {b : B' ⟶ B₀}
    {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb)) :
    ca ≫ homotopyCokernelMap w hcA γb = f₀ ≫ cb :=
  hcA.comp_desc _ _

lemma heq_whiskerRight_homotopyCokernelMap {A A₀ B' B₀ QA QB : B} {a : A ⟶ A₀} {b : B' ⟶ B₀}
    {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb)) :
    HEq (Θ.whiskerRight γa (homotopyCokernelMap w hcA γb)) (Θ.whiskerLeft f γb) :=
  (hcA.heq_whiskerRight_desc _ _).trans (heq_congr_eq _ _)

lemma congr_whiskerRight_homotopyCokernelMap {A A₀ B' B₀ QA QB : B} {a : A ⟶ A₀} {b : B' ⟶ B₀}
    {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb))
    (e : (a ≫ ca) ≫ homotopyCokernelMap w hcA γb = f ≫ b ≫ cb := by
      simp only [Category.assoc, comp_homotopyCokernelMap, ← Category.assoc, w]) :
    Θ.congr e (Θ.whiskerRight γa (homotopyCokernelMap w hcA γb)) = Θ.whiskerLeft f γb :=
  (Θ.congr_eq_iff_heq e).2 (heq_whiskerRight_homotopyCokernelMap w hcA γb)

lemma eq_homotopyCokernelMap {A A₀ B' B₀ QA QB : B} {a : A ⟶ A₀} {b : B' ⟶ B₀}
    {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb)) {u : QA ⟶ QB}
    (hu : ca ≫ u = f₀ ≫ cb) (hγ : HEq (Θ.whiskerRight γa u) (Θ.whiskerLeft f γb)) :
    u = homotopyCokernelMap w hcA γb :=
  hcA.eq_desc hu (hγ.trans (heq_congr_eq _ _).symm)

/-- Existence and uniqueness of the induced morphism between `Θ`-homotopy cokernels on a
commutative square `f ≫ b = a ≫ f₀`. -/
theorem existsUnique_homotopyCokernelMap {A A₀ B' B₀ QA QB : B} {a : A ⟶ A₀} {b : B' ⟶ B₀}
    {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb)) :
    ∃! u : QA ⟶ QB, ca ≫ u = f₀ ≫ cb ∧ HEq (Θ.whiskerRight γa u) (Θ.whiskerLeft f γb) :=
  ⟨homotopyCokernelMap w hcA γb,
    ⟨comp_homotopyCokernelMap w hcA γb, heq_whiskerRight_homotopyCokernelMap w hcA γb⟩,
    fun _ ⟨hu, hγ⟩ ↦ eq_homotopyCokernelMap w hcA γb hu hγ⟩

@[simp]
lemma homotopyCokernelMap_id {A A₀ QA : B} {a : A ⟶ A₀} {ca : A₀ ⟶ QA} {γa : Θ.hom (a ≫ ca)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (w : 𝟙 A ≫ a = a ≫ 𝟙 A₀ := by simp) :
    homotopyCokernelMap w hcA γa = 𝟙 QA :=
  (eq_homotopyCokernelMap w hcA γa (by simp)
    ((heq_whiskerRight_id γa).trans (heq_whiskerLeft_id γa).symm)).symm

/-- Composition law for induced morphisms between `Θ`-homotopy cokernels. -/
lemma homotopyCokernelMap_comp {A A₀ B' B₀ C C₀ QA QB QC : B}
    {a : A ⟶ A₀} {b : B' ⟶ B₀} {c : C ⟶ C₀}
    {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} {g : B' ⟶ C} {g₀ : B₀ ⟶ C₀}
    (wf : f ≫ b = a ≫ f₀) (wg : g ≫ c = b ≫ g₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {cc : C₀ ⟶ QC}
    {γa : Θ.hom (a ≫ ca)} {γb : Θ.hom (b ≫ cb)}
    (hcA : Θ.IsHomotopyCokernel a ca γa) (hcB : Θ.IsHomotopyCokernel b cb γb)
    (γc : Θ.hom (c ≫ cc)) :
    homotopyCokernelMap wf hcA γb ≫ homotopyCokernelMap wg hcB γc =
      homotopyCokernelMap (f := f ≫ g) (f₀ := f₀ ≫ g₀)
        (by rw [Category.assoc, wg, ← Category.assoc, wf, Category.assoc]) hcA γc := by
  refine eq_homotopyCokernelMap
    (by rw [Category.assoc, wg, ← Category.assoc, wf, Category.assoc] :
      (f ≫ g) ≫ c = a ≫ f₀ ≫ g₀)
    hcA γc
    (calc
      ca ≫ (homotopyCokernelMap wf hcA γb ≫ homotopyCokernelMap wg hcB γc)
        = (ca ≫ homotopyCokernelMap wf hcA γb) ≫ homotopyCokernelMap wg hcB γc :=
          (Category.assoc _ _ _).symm
      _ = (f₀ ≫ cb) ≫ homotopyCokernelMap wg hcB γc := by rw [comp_homotopyCokernelMap]
      _ = f₀ ≫ (cb ≫ homotopyCokernelMap wg hcB γc) := Category.assoc _ _ _
      _ = f₀ ≫ (g₀ ≫ cc) := by rw [comp_homotopyCokernelMap]
      _ = (f₀ ≫ g₀) ≫ cc := (Category.assoc _ _ _).symm) ?_
  exact (heq_whiskerRight_comp γa _ _).trans <|
    (heq_whiskerRight_congr_eq
      (by rw [Category.assoc, comp_homotopyCokernelMap, ← Category.assoc, ← wf, Category.assoc])
      (heq_whiskerRight_homotopyCokernelMap wf hcA γb) rfl).trans <|
    (heq_whiskerRight_whiskerLeft f γb _).trans <|
    (heq_whiskerLeft_congr_eq rfl
      (by rw [Category.assoc, comp_homotopyCokernelMap, ← Category.assoc, ← wg, Category.assoc])
      (heq_whiskerRight_homotopyCokernelMap wg hcB γc)).trans
      (heq_whiskerLeft_comp f g γc).symm

/-- Nullhomotopy induced on `homotopyCokernelMap w hsA.1 γb` from a diagonal filler
`d : A₀ ⟶ B'` satisfying `a ≫ d = f` and `d ≫ b = f₀`. -/
noncomputable def strongHomotopyCokernelMapNullhomotopy {A A₀ B' B₀ QA QB : B}
    {a : A ⟶ A₀} {b : B' ⟶ B₀} {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hsA : Θ.IsStrongHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb))
    (d : A₀ ⟶ B') (hd₁ : a ≫ d = f) (hd₂ : d ≫ b = f₀) :
    Θ.hom (homotopyCokernelMap w hsA.1 γb) :=
  hsA.descHom (homotopyCokernelMap w hsA.1 γb)
    (Θ.congr (by rw [← Category.assoc, hd₂, comp_homotopyCokernelMap] :
        d ≫ b ≫ cb = ca ≫ homotopyCokernelMap w hsA.1 γb)
      (Θ.whiskerLeft d γb))
    ((heq_whiskerLeft_congr_eq rfl
        (by rw [← Category.assoc, hd₂, comp_homotopyCokernelMap] :
          ca ≫ homotopyCokernelMap w hsA.1 γb = d ≫ b ≫ cb)
        (heq_congr_eq _ _)).trans <|
      (heq_whiskerLeft_comp a d γb).symm.trans <|
      (heq_whiskerLeft_congr_eq hd₁ rfl HEq.rfl).trans
        (heq_whiskerRight_homotopyCokernelMap w hsA.1 γb).symm)

lemma heq_whiskerLeft_strongHomotopyCokernelMapNullhomotopy {A A₀ B' B₀ QA QB : B}
    {a : A ⟶ A₀} {b : B' ⟶ B₀} {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hsA : Θ.IsStrongHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb))
    (d : A₀ ⟶ B') (hd₁ : a ≫ d = f) (hd₂ : d ≫ b = f₀) :
    HEq (Θ.whiskerLeft ca (strongHomotopyCokernelMapNullhomotopy w hsA γb d hd₁ hd₂))
      (Θ.whiskerLeft d γb) := by
  rw [strongHomotopyCokernelMapNullhomotopy, hsA.whiskerLeft_descHom]
  exact heq_congr_eq _ _

lemma congr_whiskerLeft_strongHomotopyCokernelMapNullhomotopy {A A₀ B' B₀ QA QB : B}
    {a : A ⟶ A₀} {b : B' ⟶ B₀} {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hsA : Θ.IsStrongHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb))
    (d : A₀ ⟶ B') (hd₁ : a ≫ d = f) (hd₂ : d ≫ b = f₀)
    (e : ca ≫ homotopyCokernelMap w hsA.1 γb = d ≫ b ≫ cb := by
      rw [comp_homotopyCokernelMap, ← hd₂, Category.assoc]) :
    Θ.congr e (Θ.whiskerLeft ca (strongHomotopyCokernelMapNullhomotopy w hsA γb d hd₁ hd₂)) =
      Θ.whiskerLeft d γb :=
  (Θ.congr_eq_iff_heq e).2
    (heq_whiskerLeft_strongHomotopyCokernelMapNullhomotopy w hsA γb d hd₁ hd₂)

lemma eq_strongHomotopyCokernelMapNullhomotopy {A A₀ B' B₀ QA QB : B}
    {a : A ⟶ A₀} {b : B' ⟶ B₀} {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hsA : Θ.IsStrongHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb))
    (d : A₀ ⟶ B') (hd₁ : a ≫ d = f) (hd₂ : d ≫ b = f₀)
    {ψ : Θ.hom (homotopyCokernelMap w hsA.1 γb)}
    (hψ : HEq (Θ.whiskerLeft ca ψ) (Θ.whiskerLeft d γb)) :
    ψ = strongHomotopyCokernelMapNullhomotopy w hsA γb d hd₁ hd₂ := by
  rw [strongHomotopyCokernelMapNullhomotopy]
  exact hsA.eq_descHom (eq_of_heq (hψ.trans (heq_congr_eq _ _).symm))

/-- Existence and uniqueness of the induced nullhomotopy on `homotopyCokernelMap w hsA.1 γb`
determined by a diagonal filler `d : A₀ ⟶ B'`. -/
theorem existsUnique_strongHomotopyCokernelMapNullhomotopy {A A₀ B' B₀ QA QB : B}
    {a : A ⟶ A₀} {b : B' ⟶ B₀} {f : A ⟶ B'} {f₀ : A₀ ⟶ B₀} (w : f ≫ b = a ≫ f₀)
    {ca : A₀ ⟶ QA} {cb : B₀ ⟶ QB} {γa : Θ.hom (a ≫ ca)}
    (hsA : Θ.IsStrongHomotopyCokernel a ca γa) (γb : Θ.hom (b ≫ cb))
    (d : A₀ ⟶ B') (hd₁ : a ≫ d = f) (hd₂ : d ≫ b = f₀) :
    ∃! ψ : Θ.hom (homotopyCokernelMap w hsA.1 γb),
      HEq (Θ.whiskerLeft ca ψ) (Θ.whiskerLeft d γb) :=
  ⟨strongHomotopyCokernelMapNullhomotopy w hsA γb d hd₁ hd₂,
    heq_whiskerLeft_strongHomotopyCokernelMapNullhomotopy w hsA γb d hd₁ hd₂,
    fun _ hψ ↦ eq_strongHomotopyCokernelMapNullhomotopy w hsA γb d hd₁ hd₂ hψ⟩

/-- Right-side arrow cancellation out of a `Θ`-homotopy cokernel: if `q ≫ g = q ≫ h` and
`θ ∘ g = θ ∘ h` up to `HEq`, then `g = h`. -/
theorem homotopyCokernel_hom_ext {A B' Q C : B} {f : A ⟶ B'} {q : B' ⟶ Q}
    {θ : Θ.hom (f ≫ q)} (hc : Θ.IsHomotopyCokernel f q θ) {g h : Q ⟶ C}
    (hq : q ≫ g = q ≫ h) (hθ : HEq (Θ.whiskerRight θ g) (Θ.whiskerRight θ h)) :
    g = h :=
  hc.hom_ext hq hθ

/-- Right-side nullhomotopy cancellation out of a strong `Θ`-homotopy cokernel under the reduced
interchange condition. -/
theorem strongHomotopyCokernel_nullhomotopy_ext [IsReducedInterchange Θ] {A B' Q C : B}
    {f : A ⟶ B'} {q : B' ⟶ Q} {θ : Θ.hom (f ≫ q)}
    (hs : Θ.IsStrongHomotopyCokernel f q θ) {g : Q ⟶ C} {φ ψ : Θ.hom g}
    (h : Θ.whiskerLeft q φ = Θ.whiskerLeft q ψ) : φ = ψ := by
  have he : HEq (Θ.whiskerLeft f (Θ.whiskerLeft q φ)) (Θ.whiskerRight θ g) :=
    (heq_whiskerLeft_comp f q φ).symm.trans
      (heq_of_eq (whiskerRight_eq_whiskerLeft Θ θ φ).symm)
  exact (hs.eq_descHom (e := he) rfl).trans (hs.eq_descHom (e := he) h.symm).symm

end CokernelAPI

/-! ## Presentation of `Arrow A` via `gammaFunctor` and `Θ_Δ`-cokernels -/

section GammaPresentation

universe v u

variable (A : Type u) [Category.{v} A] [HasInitial A]

/-- The canonical cokernel morphism `(initial.to X, 𝟙 Y) : (gammaFunctor A).obj Y ⟶ Arrow.mk a`
associated to an arrow `a : X ⟶ Y` in `A`. -/
noncomputable def gammaCokernelLeg {X Y : A} (a : X ⟶ Y) :
    (gammaFunctor A).obj Y ⟶ Arrow.mk a :=
  Arrow.homMk (initial.to X) (𝟙 Y) (by simp)

@[simp]
lemma gammaCokernelLeg_left {X Y : A} (a : X ⟶ Y) :
    (gammaCokernelLeg A a).left = initial.to X := rfl

@[simp]
lemma gammaCokernelLeg_right {X Y : A} (a : X ⟶ Y) :
    (gammaCokernelLeg A a).right = 𝟙 Y := rfl

/-- The canonical nullhomotopy `𝟙 X` on `(gammaFunctor A).map a ≫ gammaCokernelLeg A a`. -/
noncomputable def gammaCokernelNullhomotopy {X Y : A} (a : X ⟶ Y) :
    (Arrow.nullhomotopyStructure A).hom ((gammaFunctor A).map a ≫ gammaCokernelLeg A a) :=
  ⟨𝟙 X, ⟨by simp, by simp⟩⟩

@[simp]
lemma gammaCokernelNullhomotopy_val {X Y : A} (a : X ⟶ Y) :
    (gammaCokernelNullhomotopy A a).1 = 𝟙 X := rfl

private noncomputable def gammaComposableIso {X Y : A} (a : X ⟶ Y) :
    Arrow.mk (initial.to X ≫ a) ≅ (gammaFunctor A).obj Y :=
  Arrow.isoMk (Iso.refl _) (Iso.refl _) (initial.hom_ext _ _)

private lemma gammaComposableIso_hom_right {X Y : A} (a : X ⟶ Y) :
    (gammaComposableIso A a).hom.right = 𝟙 Y := rfl

private lemma gammaComposableIso_inv_right {X Y : A} (a : X ⟶ Y) :
    (gammaComposableIso A a).inv.right = 𝟙 Y := rfl

private lemma gammaComposable_left_eq {X Y : A} (a : X ⟶ Y) :
    Arrow.homMk (f := Arrow.mk (initial.to X))
        (g := Arrow.mk (initial.to X ≫ a)) (𝟙 (⊥_ A)) a (by simp) ≫
      (gammaComposableIso A a).hom = (gammaFunctor A).map a := by
  apply Arrow.hom_ext
  · exact initial.hom_ext _ _
  · simp [gammaComposableIso_hom_right]

private lemma gammaComposable_right_eq {X Y : A} (a : X ⟶ Y) :
    (gammaComposableIso A a).inv ≫
      Arrow.homMk (f := Arrow.mk (initial.to X ≫ a)) (g := Arrow.mk a)
        (initial.to X) (𝟙 Y) (by simp) = gammaCokernelLeg A a := by
  apply Arrow.hom_ext
  · exact initial.hom_ext _ _
  · simp [gammaComposableIso_inv_right]

/-- Every embedded morphism `(gammaFunctor A).map a` is the kernel leg of a strong
`Θ_Δ`-homotopy kernel in `Arrow A`. -/
theorem isStrongHomotopyKernel_gamma {X Y : A} (a : X ⟶ Y) :
    (Arrow.nullhomotopyStructure A).IsStrongHomotopyKernel
      ((gammaFunctor A).map a) (gammaCokernelLeg A a) (gammaCokernelNullhomotopy A a) := by
  have hk := isStrongHomotopyKernel_of_iso_mid
    (Arrow.isStrongHomotopyKernel_composablePair (initial.to X) a) (gammaComposableIso A a)
  exact isStrongHomotopyKernel_congr_eq hk (gammaComposable_left_eq A a)
    (gammaComposable_right_eq A a)
    ((heq_congr_eq _ _).trans <| heq_of_eq <| Subtype.ext rfl)

/-- Every object `Arrow.mk a` is a strong `Θ_Δ`-homotopy cokernel of `(gammaFunctor A).map a` in
`Arrow A`. -/
theorem isStrongHomotopyCokernel_gamma {X Y : A} (a : X ⟶ Y) :
    (Arrow.nullhomotopyStructure A).IsStrongHomotopyCokernel
      ((gammaFunctor A).map a) (gammaCokernelLeg A a) (gammaCokernelNullhomotopy A a) := by
  have hc := isStrongHomotopyCokernel_of_iso_mid
    (Arrow.isStrongHomotopyCokernel_composablePair (initial.to X) a) (gammaComposableIso A a)
  exact isStrongHomotopyCokernel_congr_eq hc (gammaComposable_left_eq A a)
    (gammaComposable_right_eq A a)
    ((heq_congr_eq _ _).trans <| heq_of_eq <| Subtype.ext rfl)

lemma gammaCokernelLeg_naturality {X₁ Y₁ X₂ Y₂ : A} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (sq : Arrow.mk a ⟶ Arrow.mk b) :
    gammaCokernelLeg A a ≫ sq = (gammaFunctor A).map sq.right ≫ gammaCokernelLeg A b :=
  Arrow.hom_ext _ _ (initial.hom_ext _ _) (by simp)

lemma gammaCokernelNullhomotopy_whiskerRight {X₁ Y₁ X₂ Y₂ : A} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (sq : Arrow.mk a ⟶ Arrow.mk b) :
    HEq ((Arrow.nullhomotopyStructure A).whiskerRight (gammaCokernelNullhomotopy A a) sq)
      ((Arrow.nullhomotopyStructure A).whiskerLeft ((gammaFunctor A).map sq.left)
        (gammaCokernelNullhomotopy A b)) :=
  have hw : sq.left ≫ b = a ≫ sq.right := sq.w
  (heq_congr_eq (by
      simp only [Category.assoc, gammaCokernelLeg_naturality, ← Functor.map_comp_assoc, hw])
    _).symm.trans <| heq_of_eq <| Subtype.ext (by simp)

/-- Every morphism `sq : Arrow.mk a ⟶ Arrow.mk b` in `Arrow A` coincides with the induced
homotopy cokernel map between the canonical `Θ_Δ`-cokernels of `Γ a` and `Γ b`. -/
theorem eq_homotopyCokernelMap_gamma {X₁ Y₁ X₂ Y₂ : A} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (sq : Arrow.mk a ⟶ Arrow.mk b) :
    sq = homotopyCokernelMap
      (f := (gammaFunctor A).map sq.left) (f₀ := (gammaFunctor A).map sq.right)
      (by have hw : sq.left ≫ b = a ≫ sq.right := sq.w
          simp only [← Functor.map_comp, hw])
      (isStrongHomotopyCokernel_gamma A a).1
      (gammaCokernelNullhomotopy A b) :=
  eq_homotopyCokernelMap _ (isStrongHomotopyCokernel_gamma A a).1 _
    (gammaCokernelLeg_naturality A sq)
    (gammaCokernelNullhomotopy_whiskerRight A sq)

/-- Every morphism `sq : Arrow.mk a ⟶ Arrow.mk b` is the unique extension to the canonical
`Θ_Δ`-cokernels of `Γ a` and `Γ b` determined by the commutative square `(Γ sq.left, Γ sq.right)`.
-/
theorem existsUnique_homotopyCokernelMap_gamma {X₁ Y₁ X₂ Y₂ : A} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (sq : Arrow.mk a ⟶ Arrow.mk b) :
    ∃! u : Arrow.mk a ⟶ Arrow.mk b,
      gammaCokernelLeg A a ≫ u = (gammaFunctor A).map sq.right ≫ gammaCokernelLeg A b ∧
      HEq ((Arrow.nullhomotopyStructure A).whiskerRight (gammaCokernelNullhomotopy A a) u)
        ((Arrow.nullhomotopyStructure A).whiskerLeft ((gammaFunctor A).map sq.left)
          (gammaCokernelNullhomotopy A b)) :=
  ⟨sq, ⟨gammaCokernelLeg_naturality A sq, gammaCokernelNullhomotopy_whiskerRight A sq⟩,
    fun u ⟨hu, hγ⟩ ↦
      (eq_homotopyCokernelMap
        (by have hw : sq.left ≫ b = a ≫ sq.right := sq.w
            simp only [← Functor.map_comp, hw])
        (isStrongHomotopyCokernel_gamma A a).1 (gammaCokernelNullhomotopy A b) hu hγ).trans
        (eq_homotopyCokernelMap_gamma A sq).symm⟩

lemma gammaCokernel_whiskerLeft_nullhomotopy {X₁ Y₁ X₂ Y₂ : A} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    {sq : Arrow.mk a ⟶ Arrow.mk b} (φ : (Arrow.nullhomotopyStructure A).hom sq) :
    HEq ((Arrow.nullhomotopyStructure A).whiskerLeft (gammaCokernelLeg A a) φ)
      ((Arrow.nullhomotopyStructure A).whiskerLeft ((gammaFunctor A).map φ.1)
        (gammaCokernelNullhomotopy A b)) :=
  have h2 : φ.1 ≫ b = sq.right := φ.2.2
  (heq_congr_eq (by
      apply Arrow.hom_ext
      · exact initial.hom_ext _ _
      · simp [← h2]) _).symm.trans <| heq_of_eq <| Subtype.ext (by simp)

/-- Every nullhomotopy `φ` on `sq : Arrow.mk a ⟶ Arrow.mk b` in `Arrow A` coincides with the
induced nullhomotopy of the diagonal `(gammaFunctor A).map φ.1` between the canonical strong
`Θ_Δ`-cokernels. -/
theorem eq_strongHomotopyCokernelMapNullhomotopy_gamma {X₁ Y₁ X₂ Y₂ : A}
    {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {sq : Arrow.mk a ⟶ Arrow.mk b}
    (φ : (Arrow.nullhomotopyStructure A).hom sq) :
    (Arrow.nullhomotopyStructure A).congr (eq_homotopyCokernelMap_gamma A sq) φ =
      strongHomotopyCokernelMapNullhomotopy
        (f := (gammaFunctor A).map sq.left) (f₀ := (gammaFunctor A).map sq.right)
        (by have hw : sq.left ≫ b = a ≫ sq.right := sq.w
            simp only [← Functor.map_comp, hw])
        (isStrongHomotopyCokernel_gamma A a) (gammaCokernelNullhomotopy A b)
        ((gammaFunctor A).map φ.1)
        (by have h1 : a ≫ φ.1 = sq.left := φ.2.1
            simp only [← Functor.map_comp, h1])
        (by have h2 : φ.1 ≫ b = sq.right := φ.2.2
            simp only [← Functor.map_comp, h2]) :=
  eq_strongHomotopyCokernelMapNullhomotopy _ (isStrongHomotopyCokernel_gamma A a) _ _ _ _ <|
    (heq_whiskerLeft_congr_eq rfl (eq_homotopyCokernelMap_gamma A sq).symm
      (heq_congr_eq _ _)).trans
      (gammaCokernel_whiskerLeft_nullhomotopy A φ)

/-- Every nullhomotopy `φ` on `sq : Arrow.mk a ⟶ Arrow.mk b` is the unique nullhomotopy on `sq`
extending `(gammaFunctor A).map φ.1` along `gammaCokernelLeg A a`. -/
theorem existsUnique_strongHomotopyCokernelMapNullhomotopy_gamma {X₁ Y₁ X₂ Y₂ : A}
    {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {sq : Arrow.mk a ⟶ Arrow.mk b}
    (φ : (Arrow.nullhomotopyStructure A).hom sq) :
    ∃! ψ : (Arrow.nullhomotopyStructure A).hom sq,
      HEq ((Arrow.nullhomotopyStructure A).whiskerLeft (gammaCokernelLeg A a) ψ)
        ((Arrow.nullhomotopyStructure A).whiskerLeft ((gammaFunctor A).map φ.1)
          (gammaCokernelNullhomotopy A b)) := by
  refine ⟨φ, gammaCokernel_whiskerLeft_nullhomotopy A φ, fun ψ hψ ↦ ?_⟩
  have h1 := eq_strongHomotopyCokernelMapNullhomotopy_gamma A φ
  have h2 : (Arrow.nullhomotopyStructure A).congr (eq_homotopyCokernelMap_gamma A sq) ψ =
      strongHomotopyCokernelMapNullhomotopy
        (f := (gammaFunctor A).map sq.left) (f₀ := (gammaFunctor A).map sq.right)
        (by have hw : sq.left ≫ b = a ≫ sq.right := sq.w
            simp only [← Functor.map_comp, hw])
        (isStrongHomotopyCokernel_gamma A a) (gammaCokernelNullhomotopy A b)
        ((gammaFunctor A).map φ.1)
        (by have h1' : a ≫ φ.1 = sq.left := φ.2.1
            simp only [← Functor.map_comp, h1'])
        (by have h2' : φ.1 ≫ b = sq.right := φ.2.2
            simp only [← Functor.map_comp, h2']) :=
    eq_strongHomotopyCokernelMapNullhomotopy _ (isStrongHomotopyCokernel_gamma A a) _ _ _ _ <|
      (heq_whiskerLeft_congr_eq rfl (eq_homotopyCokernelMap_gamma A sq).symm
        (heq_congr_eq _ _)).trans hψ
  exact ((Arrow.nullhomotopyStructure A).congr_inj (eq_homotopyCokernelMap_gamma A sq)).1
    (h2.trans h1.symm)

end GammaPresentation

/-! ## Existence and explicit pushout construction of strong `Θ_Δ`-cokernels in `Arrow A` -/

section ArrowCokernels

universe v u

variable {A : Type u} [Category.{v} A]

/-- Explicit strong `Θ_Δ`-homotopy cokernel of a morphism `sq : x ⟶ y` in `Arrow A` constructed
from a pushout `Q` of `x.hom` and `sq.left` in `A`. -/
theorem arrow_isStrongHomotopyCokernel_of_isPushout {x y : Arrow A} (sq : x ⟶ y) {Q : A}
    {sq' : x.right ⟶ Q} {x' : y.left ⟶ Q} (hp : IsPushout x.hom sq.left sq' x') :
    (Arrow.nullhomotopyStructure A).IsStrongHomotopyCokernel sq
      (Arrow.homMk (f := y) (g := Arrow.mk (hp.desc sq.right y.hom sq.w.symm)) x' (𝟙 y.right)
        (by simp [hp.inr_desc]))
      ⟨sq', ⟨by simp [hp.w], by simp⟩⟩ :=
  Arrow.isStrongHomotopyCokernel_of_isPushout sq hp

/-- If a category `A` has pushouts, then `Arrow A` has strong `Θ_Δ`-homotopy cokernels. -/
theorem arrow_exists_isStrongHomotopyCokernel [HasPushouts A] {x y : Arrow A} (sq : x ⟶ y) :
    ∃ (Q : Arrow A) (q : y ⟶ Q) (θ : (Arrow.nullhomotopyStructure A).hom (sq ≫ q)),
      (Arrow.nullhomotopyStructure A).IsStrongHomotopyCokernel sq q θ :=
  Arrow.exists_isStrongHomotopyCokernel sq

end ArrowCokernels

end Papers.arxiv_2310_00279
