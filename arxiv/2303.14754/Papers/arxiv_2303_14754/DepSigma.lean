module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Categories with dependent
   arrows", arXiv:2303.14754 (v1), https://arxiv.org/abs/2303.14754. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2303_14754/README.md.
-/

public import Papers.arxiv_2303_14754.DepCategory

/-!
# Categories with Dependent Arrows and Sigma-Objects

Formalization of the core theory of Section 5 of Iosif Petrakis,
"Categories with dependent arrows" (`arXiv:2303.14754v1`): `(dep, Σ)`-categories
(`DepSigmaCategory`), the canonical `(dep, Σ)`-category structure induced by the universal second
projection on any `(fam, Σ)`-category, naturality of `pr₂` along global
elements (`(\ref{eq: prelement})`), and the fiber-lift decomposition and transport characterization
of equality for global elements over a terminal object, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14754.DepSigmaCategory`: `(dep, Σ)`-category structure extending
  `DepCategory` and `FamSigmaCategory` with `pr₂` and `pr₂_comp`, plus `comp_comp_pr₁_eq`,
  `pr₂_comp_eq`, and `dApp_congr_heq`.
- `Papers.arxiv_2303_14754.FamSigmaCategory.pr₂Canonical`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.toDepSigmaCategory`: canonical second-projection
  dependent object of a `(fam, Σ)`-category and its induced `(dep, Σ)`-category structure.
- `Papers.arxiv_2303_14754.DepSigmaCategory.pr₂_comp_globalElement`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.pr₂_comp_globalElement_eq`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.pr₂_comp_globalElementTerminal`: pullback naturality
  of `pr₂` along a global element `i : T ⟶ a` over a terminal object `T` (`(\ref{eq: prelement})`).
- `Papers.arxiv_2303_14754.DepSigmaCategory.fiberLift`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.globalElement_eq_iff_transportArrow`, and their
  `[Limits.HasTerminal C]` specializations (`fiberLiftTerminal`,
  `globalElement_eq_iff_transportArrowTerminal`): fiber lifts and equality characterization for
  global elements `z : T ⟶ ∑_a λ`.

## Source correspondence

- `\label{def: dscat}` (`arXiv:2303.14754v1`, Section 5): `DepSigmaCategory`,
  `DepSigmaCategory.comp_comp_pr₁_eq`, `DepSigmaCategory.pr₂_comp_eq`.
- `\label{thm: typeisdsi}` (`arXiv:2303.14754v1`, Section 5):
  `FamSigmaCategory.pr₂Canonical`, `FamSigmaCategory.pr₂Canonical_comp_sigmaMap`,
  `FamSigmaCategory.pr₂Canonical_comp_pr₁`, `FamSigmaCategory.pr₂Canonical_comp_eq`,
  `FamSigmaCategory.pr₂Canonical_comp_heq`, `FamSigmaCategory.toDepSigmaCategory`.
- `(\ref{eq: prelement})` and `\label{prp: elsigma}` (`(\ref{eq: pr0})`–`(\ref{eq: pr4})`,
  `arXiv:2303.14754v1`, Section 5): `DepSigmaCategory.pr₂_comp_globalElement`,
  `DepSigmaCategory.pr₂_comp_globalElement_eq`, `DepSigmaCategory.fiberLift`,
  `DepSigmaCategory.fiberLift_comp_pr₁`, `DepSigmaCategory.fiberLift_comp_terminal_from`,
  `DepSigmaCategory.fiberLift_comp_sigmaMap`, `DepSigmaCategory.dApp_pr₂_eq_dApp_pr₂_fiberLift`,
  `DepSigmaCategory.globalElement_eq_of_fiberLift_eq`,
  `DepSigmaCategory.fiberLift_eq_of_globalElement_eq`,
  `DepSigmaCategory.globalElement_eq_iff_transportArrow`,
  `DepSigmaCategory.dApp_pr₂_congr_of_fiberLift`, `DepSigmaCategory.dApp_pr₂_congr`, and their
  `[Limits.HasTerminal C]` specializations at `⊤_ C`.

## Formalization Notes

None in this module (dependent-arrow equalities across equal family-arrows in
`(\ref{eq: prelement})`, `(\ref{eq: pr2})`, and `(\ref{eq: pr4})` use `HEq` and `dHomTransport`).
-/

public section

namespace Papers.arxiv_2303_14754

open CategoryTheory

universe w w' v u

/-! ### 1. Categories with Dependent Arrows and Sigma-Objects -/

/-- A `(dep, Σ)`-category structure on a category `C` combines a `DepCategory` structure and a
`FamSigmaCategory` structure sharing the same underlying `FamCategory`, together with a
second-projection dependent arrow `pr₂ a l : dHom (comp l (pr₁ a l))` satisfying
`pr₂ b (comp l f) ≍ dApp (pr₂ a l) (sigmaMap l f)`. -/
structure DepSigmaCategory (C : Type u) [Category.{v} C] : Type (max u v (w + 1) (w' + 1))
    extends DepCategory.{w, w'} C, FamSigmaCategory.{w} C where
  /-- The second-projection dependent arrow `pr₂^{a, λ} ∈ dHom(∑_a λ, λ ∘ pr₁^{a, λ})`. -/
  pr₂ : ∀ (a : C) (l : fHom a), dHom (comp l (pr₁ a l))
  /-- Pullback naturality of `pr₂`: `pr₂^{b, λ ∘ f} ≍ pr₂^{a, λ}(Σ_λ f)`. -/
  pr₂_comp : ∀ {a b : C} (l : fHom a) (f : b ⟶ a),
    pr₂ b (comp l f) ≍ dApp (pr₂ a l) (sigmaMap l f)

/-- Reinterpret a `(dep, Σ)`-category structure on `C` as a `(fam, Σ)`-category structure. -/
add_decl_doc DepSigmaCategory.toFamSigmaCategory

namespace DepSigmaCategory

section Basic

variable {C : Type u} [Category.{v} C]

/-- Compatibility of family-arrow indices in `pr₂_comp`:
`(λ ∘ f) ∘ pr₁^{b, λ ∘ f} = (λ ∘ pr₁^{a, λ}) ∘ Σ_λ f`. -/
lemma comp_comp_pr₁_eq (DS : DepSigmaCategory.{w, w'} C) {a b : C}
    (l : DS.fHom a) (f : b ⟶ a) :
    DS.comp (DS.comp l f) (DS.pr₁ b (DS.comp l f)) =
      DS.comp (DS.comp l (DS.pr₁ a l)) (DS.sigmaMap l f) := by
  calc
    DS.comp (DS.comp l f) (DS.pr₁ b (DS.comp l f))
      = DS.comp l (DS.pr₁ b (DS.comp l f) ≫ f) := (DS.comp_assoc l f _).symm
    _ = DS.comp l (DS.sigmaMap l f ≫ DS.pr₁ a l) := by rw [DS.sigmaMap_comp_pr₁]
    _ = DS.comp (DS.comp l (DS.pr₁ a l)) (DS.sigmaMap l f) := DS.comp_assoc l _ _

/-- Transported form of `pr₂_comp`:
`dHomTransport (comp_comp_pr₁_eq l f) (pr₂ b (comp l f)) = dApp (pr₂ a l) (sigmaMap l f)`. -/
@[simp]
lemma pr₂_comp_eq (DS : DepSigmaCategory.{w, w'} C) {a b : C}
    (l : DS.fHom a) (f : b ⟶ a) :
    DS.dHomTransport (DS.comp_comp_pr₁_eq l f) (DS.pr₂ b (DS.comp l f)) =
      DS.dApp (DS.pr₂ a l) (DS.sigmaMap l f) :=
  DS.dHomTransport_eq_of_heq (DS.comp_comp_pr₁_eq l f) (DS.pr₂_comp l f)

/-- Congruence of `dApp` with respect to `HEq` over equal family-arrows and equal morphisms. -/
lemma dApp_congr_heq (DS : DepSigmaCategory.{w, w'} C) {a b : C} {l₁ l₂ : DS.fHom a}
    (hl : l₁ = l₂) {Φ₁ : DS.dHom l₁} {Φ₂ : DS.dHom l₂} (hΦ : Φ₁ ≍ Φ₂)
    {g₁ g₂ : b ⟶ a} (hg : g₁ = g₂) :
    DS.dApp Φ₁ g₁ ≍ DS.dApp Φ₂ g₂ := by
  subst hl
  subst hg
  cases hΦ
  rfl

end Basic

end DepSigmaCategory

/-! ### 2. Canonical `(dep, Σ)`-Structure on `(fam, Σ)`-Categories -/

namespace FamSigmaCategory

section DepSigma

variable {C : Type u} [Category.{v} C]

private lemma dependentObj_eqRec_hom {FS : FamSigmaCategory.{w} C} {a : C} {l₁ l₂ : FS.fHom a}
    (h : l₁ = l₂) (φ : FS.DependentObj l₁) :
    (h ▸ φ).hom = φ.hom ≫ eqToHom (congrArg (FS.sigmaObj a) h) := by
  subst h
  simp

private lemma dependentObj_eqRec_heq {FS : FamSigmaCategory.{w} C} {a : C} {l₁ l₂ : FS.fHom a}
    (h : l₁ = l₂) (φ : FS.DependentObj l₁) : h ▸ φ ≍ φ := by
  subst h
  rfl

private lemma sigmaMap_congr_eqToHom (FS : FamSigmaCategory.{w} C) {a c : C}
    (l : FS.fHom a) {g₁ g₂ : c ⟶ a} (h : g₁ = g₂) :
    eqToHom (congrArg (fun g ↦ FS.sigmaObj c (FS.comp l g)) h) ≫ FS.sigmaMap l g₂ =
      FS.sigmaMap l g₁ := by
  subst h
  simp

private lemma eqToHom_comp_sigmaMap_comp (FS : FamSigmaCategory.{w} C) {a b c : C}
    (l : FS.fHom a) (f : b ⟶ a) (g : c ⟶ b) :
    eqToHom (congrArg (FS.sigmaObj c) (FS.comp_assoc l f g).symm) ≫ FS.sigmaMap l (g ≫ f) =
      FS.sigmaMap (FS.comp l f) g ≫ FS.sigmaMap l f := by
  rw [FS.sigmaMap_comp l f g, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Compatibility of family-arrow indices for `pr₂Canonical`:
`(λ ∘ f) ∘ pr₁^{b, λ ∘ f} = (λ ∘ pr₁^{a, λ}) ∘ Σ_λ f`. -/
lemma comp_comp_pr₁_eq (FS : FamSigmaCategory.{w} C) {a b : C}
    (l : FS.fHom a) (f : b ⟶ a) :
    FS.comp (FS.comp l f) (FS.pr₁ b (FS.comp l f)) =
      FS.comp (FS.comp l (FS.pr₁ a l)) (FS.sigmaMap l f) := by
  calc
    FS.comp (FS.comp l f) (FS.pr₁ b (FS.comp l f))
      = FS.comp l (FS.pr₁ b (FS.comp l f) ≫ f) := (FS.comp_assoc l f _).symm
    _ = FS.comp l (FS.sigmaMap l f ≫ FS.pr₁ a l) := by rw [FS.sigmaMap_comp_pr₁]
    _ = FS.comp (FS.comp l (FS.pr₁ a l)) (FS.sigmaMap l f) := FS.comp_assoc l _ _

/-- The canonical second-projection dependent object
`pr₂^{a, λ} : ∑_a λ ⟶ ∑_{∑_a λ} (λ ∘ pr₁^{a, λ})` of a `(fam, Σ)`-category `FS`, uniquely
induced by `FS.isPullback l (FS.pr₁ a l)`. -/
@[expose]
noncomputable def pr₂Canonical (FS : FamSigmaCategory.{w} C) (a : C) (l : FS.fHom a) :
    FS.DependentObj (FS.comp l (FS.pr₁ a l)) where
  hom := (FS.isPullback l (FS.pr₁ a l)).lift (𝟙 (FS.sigmaObj a l)) (𝟙 (FS.sigmaObj a l))
    (by simp)
  comp_pr₁ := (FS.isPullback l (FS.pr₁ a l)).lift_snd _ _ _

/-- Upper triangle defining `pr₂Canonical`: `pr₂^{a, λ} ≫ Σ_λ pr₁^{a, λ} = 𝟙 (∑_a λ)`. -/
@[reassoc (attr := simp)]
lemma pr₂Canonical_comp_sigmaMap (FS : FamSigmaCategory.{w} C) (a : C) (l : FS.fHom a) :
    (FS.pr₂Canonical a l).hom ≫ FS.sigmaMap l (FS.pr₁ a l) = 𝟙 (FS.sigmaObj a l) :=
  (FS.isPullback l (FS.pr₁ a l)).lift_fst _ _ _

/-- Left triangle defining `pr₂Canonical`:
`pr₂^{a, λ} ≫ pr₁^{∑_a λ, λ ∘ pr₁^{a, λ}} = 𝟙 (∑_a λ)`. -/
@[reassoc]
lemma pr₂Canonical_comp_pr₁ (FS : FamSigmaCategory.{w} C) (a : C) (l : FS.fHom a) :
    (FS.pr₂Canonical a l).hom ≫ FS.pr₁ (FS.sigmaObj a l) (FS.comp l (FS.pr₁ a l)) =
      𝟙 (FS.sigmaObj a l) :=
  (FS.pr₂Canonical a l).comp_pr₁

/-- Transported form of pullback naturality for `pr₂Canonical`: `pr₂^{b, λ ∘ f}` transported
along `FS.comp_comp_pr₁_eq l f` equals `(pr₂^{a, λ})(Σ_λ f)`. -/
lemma pr₂Canonical_comp_eq (FS : FamSigmaCategory.{w} C) {a b : C}
    (l : FS.fHom a) (f : b ⟶ a) :
    FS.comp_comp_pr₁_eq l f ▸ FS.pr₂Canonical b (FS.comp l f) =
      (FS.pr₂Canonical a l).app (FS.sigmaMap l f) := by
  apply DependentObj.ext
  rw [dependentObj_eqRec_hom]
  apply (FS.isPullback (FS.comp l (FS.pr₁ a l)) (FS.sigmaMap l f)).hom_ext
  · rw [DependentObj.app_comp_sigmaMap]
    apply (FS.isPullback l (FS.pr₁ a l)).hom_ext
    · let X := FS.sigmaObj b (FS.comp l f)
      have hpaste :
          eqToHom (congrArg (FS.sigmaObj X) (FS.comp_comp_pr₁_eq l f)) ≫
              FS.sigmaMap (FS.comp l (FS.pr₁ a l)) (FS.sigmaMap l f) ≫
                FS.sigmaMap l (FS.pr₁ a l) =
            FS.sigmaMap (FS.comp l f) (FS.pr₁ b (FS.comp l f)) ≫ FS.sigmaMap l f := by
        calc
          eqToHom (congrArg (FS.sigmaObj X) (FS.comp_comp_pr₁_eq l f)) ≫
              FS.sigmaMap (FS.comp l (FS.pr₁ a l)) (FS.sigmaMap l f) ≫
                FS.sigmaMap l (FS.pr₁ a l)
            = eqToHom (congrArg (FS.sigmaObj X) ((FS.comp_comp_pr₁_eq l f).trans
                (FS.comp_assoc l (FS.pr₁ a l) (FS.sigmaMap l f)).symm)) ≫
              FS.sigmaMap l (FS.sigmaMap l f ≫ FS.pr₁ a l) := by
              rw [← FS.eqToHom_comp_sigmaMap_comp, eqToHom_trans_assoc]
          _ = eqToHom (congrArg (FS.sigmaObj X)
                (FS.comp_assoc l f (FS.pr₁ b (FS.comp l f))).symm) ≫
              FS.sigmaMap l (FS.pr₁ b (FS.comp l f) ≫ f) := by
              rw [← FS.sigmaMap_congr_eqToHom l (FS.sigmaMap_comp_pr₁ l f), eqToHom_trans_assoc]
          _ = FS.sigmaMap (FS.comp l f) (FS.pr₁ b (FS.comp l f)) ≫ FS.sigmaMap l f :=
              FS.eqToHom_comp_sigmaMap_comp l f (FS.pr₁ b (FS.comp l f))
      simp only [Category.assoc]
      rw [hpaste, pr₂Canonical_comp_sigmaMap_assoc, pr₂Canonical_comp_sigmaMap, Category.comp_id]
    · simp only [Category.assoc, FS.sigmaMap_comp_pr₁]
      rw [FS.eqToHom_comp_pr₁_assoc (FS.comp_comp_pr₁_eq l f), pr₂Canonical_comp_pr₁_assoc,
        pr₂Canonical_comp_pr₁, Category.comp_id]
  · rw [Category.assoc, FS.eqToHom_comp_pr₁ (FS.comp_comp_pr₁_eq l f),
      pr₂Canonical_comp_pr₁, DependentObj.app_comp_pr₁]

/-- Heterogeneous form of pullback naturality for `pr₂Canonical`:
`pr₂^{b, λ ∘ f} ≍ (pr₂^{a, λ})(Σ_λ f)`. -/
lemma pr₂Canonical_comp_heq (FS : FamSigmaCategory.{w} C) {a b : C}
    (l : FS.fHom a) (f : b ⟶ a) :
    FS.pr₂Canonical b (FS.comp l f) ≍ (FS.pr₂Canonical a l).app (FS.sigmaMap l f) :=
  (dependentObj_eqRec_heq (FS.comp_comp_pr₁_eq l f) (FS.pr₂Canonical b (FS.comp l f))).symm.trans
    (heq_of_eq (FS.pr₂Canonical_comp_eq l f))

/-- Every `(fam, Σ)`-category `FS` carries a canonical `(dep, Σ)`-category structure with
`toDepCategory := FS.toDepCategory` and `pr₂ := FS.pr₂Canonical`. -/
@[expose, simps toDepCategory sigmaObj pr₁ sigmaMap pr₂]
noncomputable def toDepSigmaCategory (FS : FamSigmaCategory.{w} C) :
    DepSigmaCategory.{w, v} C where
  toDepCategory := FS.toDepCategory
  sigmaObj := FS.sigmaObj
  pr₁ := FS.pr₁
  sigmaMap := FS.sigmaMap
  isPullback := FS.isPullback
  sigmaMap_id := FS.sigmaMap_id
  sigmaMap_comp := FS.sigmaMap_comp
  pr₂ := FS.pr₂Canonical
  pr₂_comp := FS.pr₂Canonical_comp_heq

/-- Underlying `(fam, Σ)`-structure of `FS.toDepSigmaCategory`. -/
@[simp]
lemma toDepSigmaCategory_toFamSigmaCategory (FS : FamSigmaCategory.{w} C) :
    FS.toDepSigmaCategory.toFamSigmaCategory = FS :=
  rfl

end DepSigma

end FamSigmaCategory

/-! ### 3. Global Elements in `(dep, Σ)`-Categories -/

namespace DepSigmaCategory

section GlobalElements

variable {C : Type u} [Category.{v} C]

/-- Pullback naturality of `pr₂` along a global element `i : T ⟶ a` over a terminal object `T`
(`(\ref{eq: prelement})`): `pr₂^{a, λ}(Σ_λ i) ≍ pr₂^{T, λ ∘ i}`. -/
lemma pr₂_comp_globalElement (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (i : T ⟶ a) :
    DS.dApp (DS.pr₂ a l) (DS.sigmaMap l i) ≍ DS.pr₂ T (DS.comp l i) := by
  have hpr₁ := DS.pr₁_comp_eq_terminal_from_of_isTerminal hT l i
  exact (DS.pr₂_comp l i).symm

/-- Transported form of `pr₂_comp_globalElement`:
`dHomTransport (comp_comp_pr₁_eq l i).symm (dApp (pr₂ a l) (sigmaMap l i)) = pr₂ T (comp l i)`. -/
lemma pr₂_comp_globalElement_eq (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (i : T ⟶ a) :
    DS.dHomTransport (DS.comp_comp_pr₁_eq l i).symm
        (DS.dApp (DS.pr₂ a l) (DS.sigmaMap l i)) =
      DS.pr₂ T (DS.comp l i) :=
  DS.dHomTransport_eq_of_heq (DS.comp_comp_pr₁_eq l i).symm
    (DS.pr₂_comp_globalElement hT l i)

/-- Fiber lift `u : T ⟶ ∑_T (λ ∘ (z ≫ pr₁^{a, λ}))` of a global element `z : T ⟶ ∑_a λ`
over a terminal object `T`. -/
@[expose]
noncomputable def fiberLift (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (z : T ⟶ DS.sigmaObj a l) :
    T ⟶ DS.sigmaObj T (DS.comp l (z ≫ DS.pr₁ a l)) :=
  (DS.isPullback l (z ≫ DS.pr₁ a l)).lift z (hT.from T) (by simp)

/-- Section identity of `fiberLift` over a terminal object `T`:
`u ≫ pr₁^{T, λ ∘ (z ≫ pr₁^{a, λ})} = 𝟙 T`. -/
@[reassoc (attr := simp)]
lemma fiberLift_comp_pr₁ (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (z : T ⟶ DS.sigmaObj a l) :
    DS.fiberLift hT l z ≫ DS.pr₁ T (DS.comp l (z ≫ DS.pr₁ a l)) = 𝟙 T := by
  rw [fiberLift, (DS.isPullback l (z ≫ DS.pr₁ a l)).lift_snd, hT.from_self]

/-- Terminal-arrow form of the section identity for `fiberLift`:
`u ≫ hT.from (∑_T (λ ∘ (z ≫ pr₁^{a, λ}))) = 𝟙 T`. -/
@[reassoc]
lemma fiberLift_comp_terminal_from (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (z : T ⟶ DS.sigmaObj a l) :
    DS.fiberLift hT l z ≫ hT.from (DS.sigmaObj T (DS.comp l (z ≫ DS.pr₁ a l))) = 𝟙 T := by
  rw [← DS.pr₁_comp_eq_terminal_from_of_isTerminal hT, DS.fiberLift_comp_pr₁]

/-- Pullback triangle identity for `fiberLift` over a terminal object `T`:
`u ≫ Σ_λ (z ≫ pr₁^{a, λ}) = z`. -/
@[reassoc (attr := simp)]
lemma fiberLift_comp_sigmaMap (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (z : T ⟶ DS.sigmaObj a l) :
    DS.fiberLift hT l z ≫ DS.sigmaMap l (z ≫ DS.pr₁ a l) = z :=
  (DS.isPullback l (z ≫ DS.pr₁ a l)).lift_fst _ _ _

/-- Heterogeneous compatibility of `pr₂` with `fiberLift` over a terminal object `T`:
`pr₂^{a, λ}(z) ≍ pr₂^{T, λ ∘ (z ≫ pr₁^{a, λ})}(u)`. -/
lemma dApp_pr₂_eq_dApp_pr₂_fiberLift (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (z : T ⟶ DS.sigmaObj a l) :
    DS.dApp (DS.pr₂ a l) z ≍
      DS.dApp (DS.pr₂ T (DS.comp l (z ≫ DS.pr₁ a l))) (DS.fiberLift hT l z) := by
  have hcomp :
      DS.comp (DS.comp l (DS.pr₁ a l)) (DS.sigmaMap l (z ≫ DS.pr₁ a l)) =
        DS.comp (DS.comp l (z ≫ DS.pr₁ a l)) (DS.pr₁ T (DS.comp l (z ≫ DS.pr₁ a l))) :=
    (DS.comp_comp_pr₁_eq l (z ≫ DS.pr₁ a l)).symm
  have h₁ :
      DS.dApp (DS.pr₂ a l) z ≍
        DS.dApp (DS.pr₂ a l) (DS.fiberLift hT l z ≫ DS.sigmaMap l (z ≫ DS.pr₁ a l)) := by
    rw [DS.fiberLift_comp_sigmaMap hT l z]
  have h₂ := DS.dApp_comp (DS.pr₂ a l) (DS.sigmaMap l (z ≫ DS.pr₁ a l)) (DS.fiberLift hT l z)
  have h₃ :
      DS.dApp (DS.dApp (DS.pr₂ a l) (DS.sigmaMap l (z ≫ DS.pr₁ a l))) (DS.fiberLift hT l z) ≍
        DS.dApp (DS.pr₂ T (DS.comp l (z ≫ DS.pr₁ a l))) (DS.fiberLift hT l z) :=
    DS.dApp_congr_heq hcomp (DS.pr₂_comp l (z ≫ DS.pr₁ a l)).symm rfl
  exact h₁.trans (h₂.trans h₃)

/-- Equality of global elements `z = w` from equality of base projections
`z ≫ pr₁^{a, λ} = w ≫ pr₁^{a, λ}` and transport compatibility `u' = u ≫ λ_{ij}` of fiber lifts. -/
lemma globalElement_eq_of_fiberLift_eq (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) {z w : T ⟶ DS.sigmaObj a l}
    (h : z ≫ DS.pr₁ a l = w ≫ DS.pr₁ a l)
    (hu : DS.fiberLift hT l w = DS.fiberLift hT l z ≫ DS.transportArrow hT l h) :
    z = w := by
  calc
    z = DS.fiberLift hT l z ≫ DS.sigmaMap l (z ≫ DS.pr₁ a l) :=
          (DS.fiberLift_comp_sigmaMap hT l z).symm
    _ = DS.fiberLift hT l z ≫ DS.transportArrow hT l h ≫ DS.sigmaMap l (w ≫ DS.pr₁ a l) := by
          rw [DS.transportArrow_comp_sigmaMap]
    _ = DS.fiberLift hT l w ≫ DS.sigmaMap l (w ≫ DS.pr₁ a l) := by
          rw [← Category.assoc, ← hu]
    _ = w := DS.fiberLift_comp_sigmaMap hT l w

/-- Transport compatibility `u' = u ≫ λ_{ij}` of fiber lifts induced by equality of global
elements `z = w`, using monicity of `Σ_λ (w ≫ pr₁^{a, λ})`. -/
lemma fiberLift_eq_of_globalElement_eq (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) {z w : T ⟶ DS.sigmaObj a l}
    (hzw : z = w) :
    DS.fiberLift hT l w =
      DS.fiberLift hT l z ≫ DS.transportArrow hT l (congrArg (· ≫ DS.pr₁ a l) hzw) := by
  have hmono : Mono (DS.sigmaMap l (w ≫ DS.pr₁ a l)) :=
    DS.mono_sigmaMap_of_isTerminal hT l (w ≫ DS.pr₁ a l)
  rw [← cancel_mono (DS.sigmaMap l (w ≫ DS.pr₁ a l)), Category.assoc,
    DS.transportArrow_comp_sigmaMap, DS.fiberLift_comp_sigmaMap, DS.fiberLift_comp_sigmaMap,
    hzw]

/-- Characterization of equality of global elements `z, w : T ⟶ ∑_a λ` over a terminal object `T`:
`z = w` if and only if `z ≫ pr₁^{a, λ} = w ≫ pr₁^{a, λ}` and `u' = u ≫ λ_{ij}`. -/
theorem globalElement_eq_iff_transportArrow (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) (z w : T ⟶ DS.sigmaObj a l) :
    z = w ↔ ∃ h : z ≫ DS.pr₁ a l = w ≫ DS.pr₁ a l,
      DS.fiberLift hT l w = DS.fiberLift hT l z ≫ DS.transportArrow hT l h :=
  ⟨fun hzw ↦ ⟨congrArg (· ≫ DS.pr₁ a l) hzw, DS.fiberLift_eq_of_globalElement_eq hT l hzw⟩,
    fun ⟨h, hu⟩ ↦ DS.globalElement_eq_of_fiberLift_eq hT l h hu⟩

/-- Heterogeneous congruence `pr₂^{a, λ}(z) ≍ pr₂^{a, λ}(w)` derived directly from equal base
projections `z ≫ pr₁^{a, λ} = w ≫ pr₁^{a, λ}` and transport-compatible fiber lifts
`u' = u ≫ λ_{ij}`. -/
lemma dApp_pr₂_congr_of_fiberLift (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (hT : Limits.IsTerminal T) (l : DS.fHom a) {z w : T ⟶ DS.sigmaObj a l}
    (h : z ≫ DS.pr₁ a l = w ≫ DS.pr₁ a l)
    (hu : DS.fiberLift hT l w = DS.fiberLift hT l z ≫ DS.transportArrow hT l h) :
    DS.dApp (DS.pr₂ a l) z ≍ DS.dApp (DS.pr₂ a l) w := by
  let i := z ≫ DS.pr₁ a l
  let j := w ≫ DS.pr₁ a l
  let u := DS.fiberLift hT l z
  let u' := DS.fiberLift hT l w
  let tr := DS.transportArrow hT l h
  have hu' : u' = u ≫ tr := hu
  have s₁ : DS.dApp (DS.pr₂ a l) w ≍ DS.dApp (DS.pr₂ T (DS.comp l j)) u' :=
    DS.dApp_pr₂_eq_dApp_pr₂_fiberLift hT l w
  have s₂ : DS.dApp (DS.pr₂ T (DS.comp l j)) u' ≍
      DS.dApp (DS.pr₂ T (DS.comp l j)) (u ≫ tr) := by
    rw [hu']
  have s₃ : DS.dApp (DS.pr₂ T (DS.comp l j)) (u ≫ tr) ≍
      DS.dApp (DS.dApp (DS.pr₂ T (DS.comp l j)) tr) u :=
    DS.dApp_comp (DS.pr₂ T (DS.comp l j)) tr u
  have s₄ : DS.dApp (DS.dApp (DS.pr₂ T (DS.comp l j)) tr) u ≍
      DS.dApp (DS.dApp (DS.dApp (DS.pr₂ a l) (DS.sigmaMap l j)) tr) u :=
    DS.dApp_congr_heq
      (congrArg (fun m ↦ DS.comp m tr) (DS.comp_comp_pr₁_eq l j))
      (DS.dApp_congr_heq (DS.comp_comp_pr₁_eq l j) (DS.pr₂_comp l j) rfl) rfl
  have s₅ : DS.dApp (DS.dApp (DS.dApp (DS.pr₂ a l) (DS.sigmaMap l j)) tr) u ≍
      DS.dApp (DS.dApp (DS.pr₂ a l) (tr ≫ DS.sigmaMap l j)) u :=
    DS.dApp_congr_heq (DS.comp_assoc (DS.comp l (DS.pr₁ a l)) (DS.sigmaMap l j) tr).symm
      (DS.dApp_comp (DS.pr₂ a l) (DS.sigmaMap l j) tr).symm rfl
  have s₆ : DS.dApp (DS.dApp (DS.pr₂ a l) (tr ≫ DS.sigmaMap l j)) u ≍
      DS.dApp (DS.dApp (DS.pr₂ a l) (DS.sigmaMap l i)) u :=
    DS.dApp_congr_heq
      (congrArg (DS.comp (DS.comp l (DS.pr₁ a l))) (DS.transportArrow_comp_sigmaMap hT l h))
      (DS.dApp_congr_heq rfl HEq.rfl (DS.transportArrow_comp_sigmaMap hT l h)) rfl
  have s₇ : DS.dApp (DS.dApp (DS.pr₂ a l) (DS.sigmaMap l i)) u ≍
      DS.dApp (DS.pr₂ T (DS.comp l i)) u :=
    DS.dApp_congr_heq (DS.comp_comp_pr₁_eq l i).symm (DS.pr₂_comp l i).symm rfl
  have s₈ : DS.dApp (DS.pr₂ T (DS.comp l i)) u ≍ DS.dApp (DS.pr₂ a l) z :=
    (DS.dApp_pr₂_eq_dApp_pr₂_fiberLift hT l z).symm
  exact (s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₇.trans s₈))))))).symm

/-- Heterogeneous congruence of `pr₂` on equal global elements: `z = w` implies
`pr₂^{a, λ}(z) ≍ pr₂^{a, λ}(w)`. -/
lemma dApp_pr₂_congr (DS : DepSigmaCategory.{w, w'} C) {T a : C}
    (l : DS.fHom a) {z w : T ⟶ DS.sigmaObj a l} (hzw : z = w) :
    DS.dApp (DS.pr₂ a l) z ≍ DS.dApp (DS.pr₂ a l) w := by
  subst hzw
  rfl

section HasTerminal

variable [Limits.HasTerminal C]

/-- Specialization of `pr₂_comp_globalElement` to the chosen terminal object `⊤_ C`. -/
lemma pr₂_comp_globalElementTerminal (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (i : ⊤_ C ⟶ a) :
    DS.dApp (DS.pr₂ a l) (DS.sigmaMap l i) ≍ DS.pr₂ (⊤_ C) (DS.comp l i) :=
  DS.pr₂_comp_globalElement Limits.terminalIsTerminal l i

/-- Specialization of `pr₂_comp_globalElement_eq` to the chosen terminal object `⊤_ C`. -/
lemma pr₂_comp_globalElementTerminal_eq (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (i : ⊤_ C ⟶ a) :
    DS.dHomTransport (DS.comp_comp_pr₁_eq l i).symm
        (DS.dApp (DS.pr₂ a l) (DS.sigmaMap l i)) =
      DS.pr₂ (⊤_ C) (DS.comp l i) :=
  DS.pr₂_comp_globalElement_eq Limits.terminalIsTerminal l i

/-- Specialization of `fiberLift` to the chosen terminal object `⊤_ C`. -/
@[expose]
noncomputable def fiberLiftTerminal (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (z : ⊤_ C ⟶ DS.sigmaObj a l) :
    ⊤_ C ⟶ DS.sigmaObj (⊤_ C) (DS.comp l (z ≫ DS.pr₁ a l)) :=
  DS.fiberLift Limits.terminalIsTerminal l z

/-- Definitional unfolding of `fiberLiftTerminal`. -/
lemma fiberLiftTerminal_def (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (z : ⊤_ C ⟶ DS.sigmaObj a l) :
    DS.fiberLiftTerminal l z = DS.fiberLift Limits.terminalIsTerminal l z := rfl

/-- Specialization of `fiberLift_comp_pr₁` to `⊤_ C`. -/
@[reassoc]
lemma fiberLiftTerminal_comp_pr₁ (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (z : ⊤_ C ⟶ DS.sigmaObj a l) :
    DS.fiberLiftTerminal l z ≫ DS.pr₁ (⊤_ C) (DS.comp l (z ≫ DS.pr₁ a l)) = 𝟙 (⊤_ C) :=
  DS.fiberLift_comp_pr₁ Limits.terminalIsTerminal l z

/-- Specialization of `fiberLift_comp_terminal_from` to `⊤_ C`. -/
@[reassoc]
lemma fiberLiftTerminal_comp_terminal_from (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (z : ⊤_ C ⟶ DS.sigmaObj a l) :
    DS.fiberLiftTerminal l z ≫
        Limits.terminal.from (DS.sigmaObj (⊤_ C) (DS.comp l (z ≫ DS.pr₁ a l))) =
      𝟙 (⊤_ C) :=
  DS.fiberLift_comp_terminal_from Limits.terminalIsTerminal l z

/-- Specialization of `fiberLift_comp_sigmaMap` to `⊤_ C`. -/
@[reassoc (attr := simp)]
lemma fiberLiftTerminal_comp_sigmaMap (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (z : ⊤_ C ⟶ DS.sigmaObj a l) :
    DS.fiberLiftTerminal l z ≫ DS.sigmaMap l (z ≫ DS.pr₁ a l) = z :=
  DS.fiberLift_comp_sigmaMap Limits.terminalIsTerminal l z

/-- Specialization of `dApp_pr₂_eq_dApp_pr₂_fiberLift` to `⊤_ C`. -/
lemma dApp_pr₂_eq_dApp_pr₂_fiberLiftTerminal (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (z : ⊤_ C ⟶ DS.sigmaObj a l) :
    DS.dApp (DS.pr₂ a l) z ≍
      DS.dApp (DS.pr₂ (⊤_ C) (DS.comp l (z ≫ DS.pr₁ a l))) (DS.fiberLiftTerminal l z) :=
  DS.dApp_pr₂_eq_dApp_pr₂_fiberLift Limits.terminalIsTerminal l z

/-- Specialization of `globalElement_eq_of_fiberLift_eq` to `⊤_ C`. -/
lemma globalElement_eq_of_fiberLiftTerminal_eq (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) {z w : ⊤_ C ⟶ DS.sigmaObj a l}
    (h : z ≫ DS.pr₁ a l = w ≫ DS.pr₁ a l)
    (hu : DS.fiberLiftTerminal l w = DS.fiberLiftTerminal l z ≫ DS.transportArrowTerminal l h) :
    z = w :=
  DS.globalElement_eq_of_fiberLift_eq Limits.terminalIsTerminal l h hu

/-- Specialization of `fiberLift_eq_of_globalElement_eq` to `⊤_ C`. -/
lemma fiberLiftTerminal_eq_of_globalElement_eq (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) {z w : ⊤_ C ⟶ DS.sigmaObj a l} (hzw : z = w) :
    DS.fiberLiftTerminal l w =
      DS.fiberLiftTerminal l z ≫
        DS.transportArrowTerminal l (congrArg (· ≫ DS.pr₁ a l) hzw) :=
  DS.fiberLift_eq_of_globalElement_eq Limits.terminalIsTerminal l hzw

/-- Specialization of `globalElement_eq_iff_transportArrow` to `⊤_ C`. -/
theorem globalElement_eq_iff_transportArrowTerminal (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) (z w : ⊤_ C ⟶ DS.sigmaObj a l) :
    z = w ↔ ∃ h : z ≫ DS.pr₁ a l = w ≫ DS.pr₁ a l,
      DS.fiberLiftTerminal l w = DS.fiberLiftTerminal l z ≫ DS.transportArrowTerminal l h :=
  DS.globalElement_eq_iff_transportArrow Limits.terminalIsTerminal l z w

/-- Specialization of `dApp_pr₂_congr_of_fiberLift` to `⊤_ C`. -/
lemma dApp_pr₂_congr_of_fiberLiftTerminal (DS : DepSigmaCategory.{w, w'} C) {a : C}
    (l : DS.fHom a) {z w : ⊤_ C ⟶ DS.sigmaObj a l}
    (h : z ≫ DS.pr₁ a l = w ≫ DS.pr₁ a l)
    (hu : DS.fiberLiftTerminal l w = DS.fiberLiftTerminal l z ≫ DS.transportArrowTerminal l h) :
    DS.dApp (DS.pr₂ a l) z ≍ DS.dApp (DS.pr₂ a l) w :=
  DS.dApp_pr₂_congr_of_fiberLift Limits.terminalIsTerminal l h hu

end HasTerminal

end GlobalElements

end DepSigmaCategory

end Papers.arxiv_2303_14754
