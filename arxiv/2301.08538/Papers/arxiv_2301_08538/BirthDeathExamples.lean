module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eero Hyry, Markus Klemetti, "Finite
   presentation of finitely determined modules", arXiv:2301.08538 (v1),
   https://arxiv.org/abs/2301.08538v1, DOI: https://doi.org/10.1080/00927872.2023.2234034.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2301_08538.AdmissibleSublattice
public import Papers.arxiv_2301_08538.FinitelyDetermined
public import Papers.arxiv_2301_08538.InfinitaryExtension
public import Papers.arxiv_2301_08538.OrderBounds
public import Papers.arxiv_2301_08538.Preliminaries
public import Papers.arxiv_2301_08538.StronglyBounded
import Mathlib.Tactic.FinCases

/-!
# Births, Deaths, Multiparameter Examples, and Intended-Domain Non-Vacuity

This module formalizes element-level and colimit-level births and deaths together with the two
concrete two-parameter examples in Section 4 ("Finitely determined modules", lines 722–777) of Hyry
and Klemetti, *Finite presentation of finitely determined modules* (`arXiv:2301.08538`), and proves
a joint intended-domain non-vacuity theorem over $\mathbb{Z}^2$ and $\overline{\mathbb{Z}}^2$ in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08538.IsElementBornAt`, `Papers.arxiv_2301_08538.IsElementDiesAt`:
  Element-level birth/death predicates and boundary stabilization lemmas on $\mathbb{Z}^2$.
* `Papers.arxiv_2301_08538.colimitIicSubposetMap`,
  `Papers.arxiv_2301_08538.isIso_colimitIicSubposetMap_of_mem`: Non-strict lower subposet colimit
  map and proof that it is an isomorphism whenever $c \in S$.
* `Papers.arxiv_2301_08538.strictLowerHom`, `Papers.arxiv_2301_08538.strictLowerSubposetHom`,
  `Papers.arxiv_2301_08538.IsBirthPoint`, `Papers.arxiv_2301_08538.IsDeathPoint`,
  `Papers.arxiv_2301_08538.IsBirthPointRel`, `Papers.arxiv_2301_08538.IsDeathPointRel`:
  Strict-lower colimit homomorphisms and colimit-level birth/death predicates.
* `Papers.arxiv_2301_08538.lowerQuadrantMod`, `Papers.arxiv_2301_08538.extLowerQuadrantMod`,
  `Papers.arxiv_2301_08538.coinduceLowerQuadrantModIso`,
  `Papers.arxiv_2301_08538.exact_lowerQuadrantPresentation`,
  `Papers.arxiv_2301_08538.isBirthPoint_coinduce_lowerQuadrantMod_iff`,
  `Papers.arxiv_2301_08538.isDeathPoint_coinduce_lowerQuadrantMod_iff`: Lower-quadrant module on
  $\mathbb{Z}^2$, coinduced extension, explicit presentation, and birth/death classification.
* `Papers.arxiv_2301_08538.halfPlaneMod`, `Papers.arxiv_2301_08538.extHalfPlaneMod`,
  `Papers.arxiv_2301_08538.isFinitelyGeneratedMod_coinduce_halfPlaneMod`,
  `Papers.arxiv_2301_08538.not_isFinitelyPresentedMod_coinduce_halfPlaneMod`,
  `Papers.arxiv_2301_08538.isDeathPoint_coinduce_halfPlaneMod_iff`: Antidiagonal half-plane
  module over a field $k$, separating finite generation from finite presentation.
* `Papers.arxiv_2301_08538.joint_intended_domain_nonvacuity`: Concrete intended-domain witness
  over $\mathbb{Z}$ simultaneously instantiating all main hypotheses and equivalences.

## Source correspondence

* Section 4, lines 722–725 & Remark 4.9 (`\label{syntymat_kuolemat}`, lines 726–732):
  `IsElementBornAt`, `IsElementDiesAt`, `colimitIicSubposetMap`, `strictLowerHom`,
  `strictLowerSubposetHom`, `IsBirthPoint`, `IsDeathPoint`, `IsBirthPointRel`, `IsDeathPointRel`.
* Section 4, Example 4.10 (`\label{tarkea esim}`, lines 736–765): `lowerQuadrantMod` through
  `not_isFinitelyPresentedMod_lowerQuadrantMod`.
* Section 4, Example 4.11 (`\label{generated_presented}`, lines 767–776): `halfPlaneMod` through
  `finitelyGenerated_not_finitelyPresented_coinduce_halfPlaneMod`.

## Formalization Notes

* Section 4, Remark 4.9 (`\label{syntymat_kuolemat}`, line 729 in `arXiv:2301.08538v1`): the
  displayed colimit map $\lambda_{\overline{M}, c}$ is indexed over $d \le c,\, d \in
  \overline{[a + u, b]}$ instead of the strict inequality $d < c$ from Definition 3.6 of Hyry and
  Klemetti (2022), p. 15. Whenever $c \in S$, $c$ is terminal in $\{d \in S \mid d \le c\}$, so the
  non-strict map is an isomorphism (`isIso_colimitIicSubposetMap_of_mem`); in Example 4.10 over any
  nontrivial commutative ring $R$, at $c = (-\infty, -\infty) \in \overline{[(1, 1), (1, 1)]}$ it
  is an epimorphism (`epi_colimitIicSubposetMap_lowerQuadrantMod_bot`), whereas line 764 states
  that $(-\infty, -\infty)$ is a birth. Indexing over $d < c$ (`strictLowerHom`,
  `strictLowerSubposetHom`) yields the exact births and deaths stated in Examples 4.10 and 4.11.
-/

public section

namespace Papers.arxiv_2301_08538

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### Element-level and colimit-level births and deaths -/

section BirthsAndDeaths

section GeneralPoset

variable {R : Type u} [CommRing R] {C : Type v} [PartialOrder C]

/-- An element $x \in N(c)$ is born at $c \in \mathcal{C}$ if $x$ does not lie in the image of
$N(c' \le c)$ for any $c' < c$. -/
def IsElementBornAt (N : C ⥤ ModuleCat.{max v u} R) (c : C) (x : N.obj c) : Prop :=
  ∀ ⦃c' : C⦄ (h : c' < c), x ∉ Set.range (N.map (homOfLE h.le))

theorem isElementBornAt_def (N : C ⥤ ModuleCat.{max v u} R) (c : C) (x : N.obj c) :
    IsElementBornAt N c x ↔ ∀ ⦃c' : C⦄ (h : c' < c), x ∉ Set.range (N.map (homOfLE h.le)) := Iff.rfl

@[simp, grind =] theorem isElementBornAt_iff (N : C ⥤ ModuleCat.{max v u} R) (c : C) (x : N.obj c) :
    IsElementBornAt N c x ↔ ∀ ⦃c' : C⦄ (h : c' < c), x ∉ Set.range (N.map (homOfLE h.le)) := Iff.rfl

/-- Natural isomorphism invariance of `IsElementBornAt`. -/
theorem IsElementBornAt.of_iso {N₁ N₂ : C ⥤ ModuleCat.{max v u} R} (e : N₁ ≅ N₂) {c : C}
    {x : N₁.obj c} (hx : IsElementBornAt N₁ c x) : IsElementBornAt N₂ c (e.hom.app c x) := by
  intro c' hlt ⟨y, hy⟩
  apply hx hlt ⟨e.inv.app c' y, (e.app c).toLinearEquiv.injective ?_⟩
  change (N₁.map (homOfLE hlt.le) ≫ e.hom.app c) (e.inv.app c' y) = e.hom.app c x
  rw [e.hom.naturality, ← hy]
  change (e.inv.app c' ≫ e.hom.app c' ≫ N₂.map (homOfLE hlt.le)) y = _
  rw [Iso.inv_hom_id_app_assoc]

theorem isElementBornAt_iff_of_iso {N₁ N₂ : C ⥤ ModuleCat.{max v u} R} (e : N₁ ≅ N₂) (c : C)
    (x : N₁.obj c) : IsElementBornAt N₁ c x ↔ IsElementBornAt N₂ c (e.hom.app c x) :=
  ⟨IsElementBornAt.of_iso e, fun h ↦ by
    have h' := h.of_iso e.symm
    rwa [show e.symm.hom.app c (e.hom.app c x) = x from
      ConcreteCategory.congr_hom (e.hom_inv_id_app c) x] at h'⟩

/-- An element $x \in N(c)$ dies at $c'' \in \mathcal{C}$ if $c \le c''$, $N(c \le c'')(x) = 0$,
and $N(c \le c')(x) \ne 0$ for all $c'$ with $c \le c' < c''$. -/
def IsElementDiesAt (N : C ⥤ ModuleCat.{max v u} R) (c c'' : C) (x : N.obj c) : Prop :=
  ∃ h : c ≤ c'', N.map (homOfLE h) x = 0 ∧
    ∀ ⦃c' : C⦄ (h₁ : c ≤ c'), c' < c'' → N.map (homOfLE h₁) x ≠ 0

theorem isElementDiesAt_def (N : C ⥤ ModuleCat.{max v u} R) (c c'' : C) (x : N.obj c) :
    IsElementDiesAt N c c'' x ↔ ∃ h : c ≤ c'', N.map (homOfLE h) x = 0 ∧
      ∀ ⦃c' : C⦄ (h₁ : c ≤ c'), c' < c'' → N.map (homOfLE h₁) x ≠ 0 := Iff.rfl

@[simp, grind =] theorem isElementDiesAt_iff (N : C ⥤ ModuleCat.{max v u} R) (c c'' : C)
    (x : N.obj c) : IsElementDiesAt N c c'' x ↔ ∃ h : c ≤ c'', N.map (homOfLE h) x = 0 ∧
      ∀ ⦃c' : C⦄ (h₁ : c ≤ c'), c' < c'' → N.map (homOfLE h₁) x ≠ 0 := Iff.rfl

/-- Natural isomorphism invariance of `IsElementDiesAt`. -/
theorem IsElementDiesAt.of_iso {N₁ N₂ : C ⥤ ModuleCat.{max v u} R} (e : N₁ ≅ N₂) {c c'' : C}
    {x : N₁.obj c} (hx : IsElementDiesAt N₁ c c'' x) :
    IsElementDiesAt N₂ c c'' (e.hom.app c x) := by
  rcases hx with ⟨h, h0, hne⟩
  refine ⟨h, ?_, fun c' h₁ hlt hEq0 ↦ hne h₁ hlt ((e.app c').toLinearEquiv.injective ?_)⟩
  · have hnat := ConcreteCategory.congr_hom (e.hom.naturality (homOfLE h)) x
    simp only [ModuleCat.comp_apply] at hnat; rw [← hnat, h0, map_zero]
  · have hnat := ConcreteCategory.congr_hom (e.hom.naturality (homOfLE h₁)) x
    simp only [ModuleCat.comp_apply] at hnat; exact hnat.trans (hEq0.trans (map_zero _).symm)

theorem isElementDiesAt_iff_of_iso {N₁ N₂ : C ⥤ ModuleCat.{max v u} R} (e : N₁ ≅ N₂) (c c'' : C)
    (x : N₁.obj c) : IsElementDiesAt N₁ c c'' x ↔ IsElementDiesAt N₂ c c'' (e.hom.app c x) :=
  ⟨IsElementDiesAt.of_iso e, fun h ↦ by
    have h' := h.of_iso e.symm
    rwa [show e.symm.hom.app c (e.hom.app c x) = x from
      ConcreteCategory.congr_hom (e.hom_inv_id_app c) x] at h'⟩

/-- Canonical morphism $\mathrm{colim}_{d \le c,\, d \in S} N(d) \to N(c)$ indexed over non-strict
inequalities $d \le c$ in $S$. -/
noncomputable def colimitIicSubposetMap (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    colimit (subposetIicIncl S c ⋙ subposetIncl S ⋙ N) ⟶ N.obj c :=
  colimit.desc (subposetIicIncl S c ⋙ subposetIncl S ⋙ N)
    { pt := N.obj c
      ι := { app := fun d ↦ N.map (homOfLE d.2.2)
             naturality := fun _ _ _ ↦ by
               dsimp; rw [Category.comp_id, ← Functor.map_comp]
               exact congrArg N.map (Subsingleton.elim _ _) } }

@[reassoc (attr := simp)] theorem ι_colimitIicSubposetMap (S : Set C)
    (N : C ⥤ ModuleCat.{max v u} R) (c : C) (d : {t : C // t ∈ S ∧ t ≤ c}) :
    colimit.ι (subposetIicIncl S c ⋙ subposetIncl S ⋙ N) d ≫ colimitIicSubposetMap S N c =
      N.map (homOfLE d.2.2) := colimit.ι_desc _ d

/-- Whenever $c \in S$, $c$ is terminal in $\{d \in \mathcal{C} \mid d \in S \wedge d \le c\}$, so
the non-strict colimit homomorphism $\mathrm{colim}_{d \le c,\, d \in S} N(d) \to N(c)$ is always
an isomorphism (hence both an epimorphism and a monomorphism). -/
theorem isIso_colimitIicSubposetMap_of_mem {S : Set C} {c : C} (hc : c ∈ S)
    (N : C ⥤ ModuleCat.{max v u} R) : IsIso (colimitIicSubposetMap S N c) := by
  let F := subposetIicIncl S c ⋙ subposetIncl S ⋙ N
  let t₀ : {t : C // t ∈ S ∧ t ≤ c} := ⟨c, hc, le_rfl⟩
  let hTerm := Limits.IsTerminal.ofUniqueHom (X := t₀) (fun d ↦ homOfLE d.2.2)
    (fun _ _ ↦ Subsingleton.elim _ _)
  have : IsIso (colimit.ι F t₀) := (colimit.isColimit F).isIso_ι_app_of_isTerminal t₀ hTerm
  exact IsIso.of_isIso_fac_left (f := colimit.ι F t₀) (g := colimitIicSubposetMap S N c) (by
    rw [ι_colimitIicSubposetMap, Subsingleton.elim (homOfLE le_rfl) (𝟙 c),
      CategoryTheory.Functor.map_id])

theorem epi_colimitIicSubposetMap_of_mem {S : Set C} {c : C} (hc : c ∈ S)
    (N : C ⥤ ModuleCat.{max v u} R) : Epi (colimitIicSubposetMap S N c) := by
  have := isIso_colimitIicSubposetMap_of_mem hc N; infer_instance

theorem mono_colimitIicSubposetMap_of_mem {S : Set C} {c : C} (hc : c ∈ S)
    (N : C ⥤ ModuleCat.{max v u} R) : Mono (colimitIicSubposetMap S N c) := by
  have := isIso_colimitIicSubposetMap_of_mem hc N; infer_instance

/-- Forgetful monotone functor $\{d \in \mathcal{C} \mid d < c\} \to \mathcal{C}$. -/
@[expose, reducible] def strictLowerProj (c : C) : {d : C // d < c} ⥤ C :=
  Monotone.functor (f := (Subtype.val : {d : C // d < c} → C)) fun _ _ h ↦ h

@[simp, grind =] theorem strictLowerProj_obj (c : C) (d : {d : C // d < c}) :
    (strictLowerProj c).obj d = d.1 := rfl

@[simp, grind =] theorem strictLowerProj_map (c : C) {d₁ d₂ : {d : C // d < c}} (f : d₁ ⟶ d₂) :
    (strictLowerProj c).map f = homOfLE f.le := rfl

/-- Strict-lower colimit map $\lambda_{N, c} \colon \mathrm{colim}_{d < c} N(d) \to N(c)$. -/
noncomputable def strictLowerHom (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    colimit (strictLowerProj c ⋙ N) ⟶ N.obj c :=
  colimit.desc (strictLowerProj c ⋙ N)
    { pt := N.obj c
      ι := { app := fun d ↦ N.map (homOfLE d.2.le)
             naturality := fun _ _ _ ↦ by
               dsimp; rw [Category.comp_id, ← Functor.map_comp]
               exact congrArg N.map (Subsingleton.elim _ _) } }

@[reassoc (attr := simp)] theorem ι_strictLowerHom (N : C ⥤ ModuleCat.{max v u} R) (c : C)
    (d : {d : C // d < c}) :
    colimit.ι (strictLowerProj c ⋙ N) d ≫ strictLowerHom N c = N.map (homOfLE d.2.le) :=
  colimit.ι_desc _ d

/-- Forgetful monotone functor $\{d \in \mathcal{C} \mid d \in S \wedge d < c\} \to \mathcal{C}$. -/
@[expose, reducible] def strictLowerSubposetProj (S : Set C) (c : C) :
    {d : C // d ∈ S ∧ d < c} ⥤ C :=
  Monotone.functor (f := (Subtype.val : {d : C // d ∈ S ∧ d < c} → C)) fun _ _ h ↦ h

@[simp, grind =] theorem strictLowerSubposetProj_obj (S : Set C) (c : C)
    (d : {d : C // d ∈ S ∧ d < c}) : (strictLowerSubposetProj S c).obj d = d.1 := rfl

@[simp, grind =] theorem strictLowerSubposetProj_map (S : Set C) (c : C)
    {d₁ d₂ : {d : C // d ∈ S ∧ d < c}} (f : d₁ ⟶ d₂) :
    (strictLowerSubposetProj S c).map f = homOfLE f.le := rfl

/-- Relative strict-lower colimit homomorphism $\lambda_{N, S, c}$. -/
noncomputable def strictLowerSubposetHom (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    colimit (strictLowerSubposetProj S c ⋙ N) ⟶ N.obj c :=
  colimit.desc (strictLowerSubposetProj S c ⋙ N)
    { pt := N.obj c
      ι := { app := fun d ↦ N.map (homOfLE d.2.2.le)
             naturality := fun _ _ _ ↦ by
               dsimp; rw [Category.comp_id, ← Functor.map_comp]
               exact congrArg N.map (Subsingleton.elim _ _) } }

@[reassoc (attr := simp)] theorem ι_strictLowerSubposetHom (S : Set C)
    (N : C ⥤ ModuleCat.{max v u} R) (c : C) (d : {d : C // d ∈ S ∧ d < c}) :
    colimit.ι (strictLowerSubposetProj S c ⋙ N) d ≫ strictLowerSubposetHom S N c =
      N.map (homOfLE d.2.2.le) := colimit.ι_desc _ d

/-- A point $c \in \mathcal{C}$ is a birth of $N$ if $\lambda_{N, c}$ is not an epimorphism. -/
def IsBirthPoint (N : C ⥤ ModuleCat.{max v u} R) (c : C) : Prop := ¬ Epi (strictLowerHom N c)
theorem isBirthPoint_def (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsBirthPoint N c ↔ ¬ Epi (strictLowerHom N c) := Iff.rfl
@[simp, grind =] theorem isBirthPoint_iff (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsBirthPoint N c ↔ ¬ Epi (strictLowerHom N c) := Iff.rfl

/-- A point $c \in \mathcal{C}$ is a death of $N$ if $\lambda_{N, c}$ is not a monomorphism. -/
def IsDeathPoint (N : C ⥤ ModuleCat.{max v u} R) (c : C) : Prop := ¬ Mono (strictLowerHom N c)
theorem isDeathPoint_def (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsDeathPoint N c ↔ ¬ Mono (strictLowerHom N c) := Iff.rfl
@[simp, grind =] theorem isDeathPoint_iff (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsDeathPoint N c ↔ ¬ Mono (strictLowerHom N c) := Iff.rfl

/-- Relative birth predicate over a subposet $S \subseteq \mathcal{C}$. -/
def IsBirthPointRel (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) : Prop :=
  ¬ Epi (strictLowerSubposetHom S N c)
theorem isBirthPointRel_def (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsBirthPointRel S N c ↔ ¬ Epi (strictLowerSubposetHom S N c) := Iff.rfl
@[simp, grind =] theorem isBirthPointRel_iff (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsBirthPointRel S N c ↔ ¬ Epi (strictLowerSubposetHom S N c) := Iff.rfl

/-- Relative death predicate over a subposet $S \subseteq \mathcal{C}$. -/
def IsDeathPointRel (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) : Prop :=
  ¬ Mono (strictLowerSubposetHom S N c)
theorem isDeathPointRel_def (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsDeathPointRel S N c ↔ ¬ Mono (strictLowerSubposetHom S N c) := Iff.rfl
@[simp, grind =] theorem isDeathPointRel_iff (S : Set C) (N : C ⥤ ModuleCat.{max v u} R) (c : C) :
    IsDeathPointRel S N c ↔ ¬ Mono (strictLowerSubposetHom S N c) := Iff.rfl

private theorem epi_iff_of_iso_square {X₁ Y₁ X₂ Y₂ : ModuleCat.{max v u} R}
    (i : X₁ ≅ X₂) (e : Y₁ ≅ Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : i.hom ≫ g = f ≫ e.hom) :
    Epi f ↔ Epi g := by
  have hg : g = i.inv ≫ f ≫ e.hom := by rw [← h, Iso.inv_hom_id_assoc]
  have hf : f = i.hom ≫ g ≫ e.inv := by
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨fun _ ↦ by rw [hg]; have := epi_comp f e.hom; exact epi_comp i.inv _,
    fun _ ↦ by rw [hf]; have := epi_comp g e.inv; exact epi_comp i.hom _⟩

private theorem mono_iff_of_iso_square {X₁ Y₁ X₂ Y₂ : ModuleCat.{max v u} R}
    (i : X₁ ≅ X₂) (e : Y₁ ≅ Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : i.hom ≫ g = f ≫ e.hom) :
    Mono f ↔ Mono g := by
  have hg : g = i.inv ≫ f ≫ e.hom := by rw [← h, Iso.inv_hom_id_assoc]
  have hf : f = i.hom ≫ g ≫ e.inv := by
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨fun _ ↦ by rw [hg]; have := mono_comp f e.hom; exact mono_comp i.inv _,
    fun _ ↦ by rw [hf]; have := mono_comp g e.inv; exact mono_comp i.hom _⟩

private theorem isoOfNatIso_hom_strictLowerHom {N₁ N₂ : C ⥤ ModuleCat.{max v u} R}
    (e : N₁ ≅ N₂) (c : C) :
    (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (strictLowerProj c) e)).hom ≫
      strictLowerHom N₂ c = strictLowerHom N₁ c ≫ e.hom.app c :=
  colimit.hom_ext fun d ↦ by
    rw [HasColimit.ι_isoOfNatIso_hom_assoc, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      ι_strictLowerHom, ι_strictLowerHom_assoc]
    exact (e.hom.naturality (homOfLE d.2.le)).symm

private theorem isoOfNatIso_hom_strictLowerSubposetHom (S : Set C)
    {N₁ N₂ : C ⥤ ModuleCat.{max v u} R} (e : N₁ ≅ N₂) (c : C) :
    (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (strictLowerSubposetProj S c) e)).hom ≫
      strictLowerSubposetHom S N₂ c = strictLowerSubposetHom S N₁ c ≫ e.hom.app c :=
  colimit.hom_ext fun d ↦ by
    rw [HasColimit.ι_isoOfNatIso_hom_assoc, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      ι_strictLowerSubposetHom, ι_strictLowerSubposetHom_assoc]
    exact (e.hom.naturality (homOfLE d.2.2.le)).symm

/-- Natural isomorphism invariance of `IsBirthPoint`. -/
theorem isBirthPoint_iff_of_iso {N₁ N₂ : C ⥤ ModuleCat.{max v u} R} (e : N₁ ≅ N₂) (c : C) :
    IsBirthPoint N₁ c ↔ IsBirthPoint N₂ c :=
  not_congr (epi_iff_of_iso_square _ (e.app c) (isoOfNatIso_hom_strictLowerHom e c))

/-- Natural isomorphism invariance of `IsDeathPoint`. -/
theorem isDeathPoint_iff_of_iso {N₁ N₂ : C ⥤ ModuleCat.{max v u} R} (e : N₁ ≅ N₂) (c : C) :
    IsDeathPoint N₁ c ↔ IsDeathPoint N₂ c :=
  not_congr (mono_iff_of_iso_square _ (e.app c) (isoOfNatIso_hom_strictLowerHom e c))

/-- Natural isomorphism invariance of `IsBirthPointRel`. -/
theorem isBirthPointRel_iff_of_iso (S : Set C) {N₁ N₂ : C ⥤ ModuleCat.{max v u} R}
    (e : N₁ ≅ N₂) (c : C) : IsBirthPointRel S N₁ c ↔ IsBirthPointRel S N₂ c :=
  not_congr (epi_iff_of_iso_square _ (e.app c) (isoOfNatIso_hom_strictLowerSubposetHom S e c))

/-- Natural isomorphism invariance of `IsDeathPointRel`. -/
theorem isDeathPointRel_iff_of_iso (S : Set C) {N₁ N₂ : C ⥤ ModuleCat.{max v u} R}
    (e : N₁ ≅ N₂) (c : C) : IsDeathPointRel S N₁ c ↔ IsDeathPointRel S N₂ c :=
  not_congr (mono_iff_of_iso_square _ (e.app c) (isoOfNatIso_hom_strictLowerSubposetHom S e c))

/-- No zero fiber can be a birth point. -/
theorem not_isBirthPoint_of_isZero {N : C ⥤ ModuleCat.{max v u} R} {c : C}
    (hZero : Limits.IsZero (N.obj c)) : ¬ IsBirthPoint N c :=
  not_not.mpr ⟨fun g₁ g₂ _ ↦ hZero.eq_of_src g₁ g₂⟩

end GeneralPoset

/-! ### Boundary stabilization of element births and deaths on $\mathbb{Z}^2$ -/

section BoundaryStabilization

variable {R : Type u} [CommRing R]

private theorem not_isElementBornAt_of_coord_eq_lower {n : ℕ} {a b c : IntGrid n} (hab : a ≤ b)
    {M : IntGrid n ⥤ ModuleCat.{u} R} (hEnc : IsEncodedBy (convexProjFunctor a b hab) M)
    (i : Fin n) (hci : c i = a i) (x : M.obj c) : ¬ IsElementBornAt M c x := by
  intro hBorn
  let c' : IntGrid n := Function.update c i (a i - 1)
  have hlt : c' < c := by
    refine lt_of_le_of_ne (fun j ↦ ?_) (fun hEq ↦ ?_)
    · by_cases hji : j = i
      · subst hji; simp [c', hci]
      · simp [c', hji]
    · have hi := congr_fun hEq i; simp only [c', Function.update_self, hci] at hi; omega
  have hπEq : (convexProjFunctor a b hab).obj c' = (convexProjFunctor a b hab).obj c := by
    ext j; change convexProjVal a b c' j = convexProjVal a b c j
    rw [convexProjVal_apply, convexProjVal_apply]
    by_cases hji : j = i
    · subst hji; simp only [c', Function.update_self, hci]
      have hab_j : a j ≤ b j := hab j
      rw [min_eq_left (by omega), min_eq_left hab_j, max_eq_left (by omega), max_self]
    · simp [c', hji]
  rcases (isEncodedBy_iff (convexProjFunctor a b hab) M).mp hEnc with ⟨Q, ⟨e⟩⟩
  have hMapEq : (convexProjFunctor a b hab).map (homOfLE hlt.le) = eqToHom hπEq :=
    Subsingleton.elim _ _
  have : IsIso (((resMod R (convexProjFunctor a b hab)).obj Q).map (homOfLE hlt.le)) := by
    rw [resMod_obj_map, hMapEq]; infer_instance
  have : IsIso (M.map (homOfLE hlt.le)) := by
    rw [show M.map (homOfLE hlt.le) = e.inv.app c' ≫
      ((resMod R (convexProjFunctor a b hab)).obj Q).map (homOfLE hlt.le) ≫ e.hom.app c by
      rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]]
    infer_instance
  exact hBorn hlt ⟨inv (M.map (homOfLE hlt.le)) x,
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (M.map (homOfLE hlt.le))) x⟩

/-- If $M$ is encoded by $\pi \colon \mathbb{Z}^2 \to [a, b]$, then no element of $M((a_0, y))$ is
born at $(a_0, y)$ in $\mathbb{Z}^2$. -/
theorem not_isElementBornAt_leftEdge_of_isEncodedBy_convexProj {a b : IntGrid 2} (hab : a ≤ b)
    {M : IntGrid 2 ⥤ ModuleCat.{u} R} (hEnc : IsEncodedBy (convexProjFunctor a b hab) M)
    (y : ℤ) (x : M.obj ![a 0, y]) : ¬ IsElementBornAt M ![a 0, y] x :=
  not_isElementBornAt_of_coord_eq_lower (c := ![a 0, y]) hab hEnc 0 rfl x

/-- If $M$ is encoded by $\pi \colon \mathbb{Z}^2 \to [a, b]$, then no element of $M((x, a_1))$ is
born at $(x, a_1)$ in $\mathbb{Z}^2$. -/
theorem not_isElementBornAt_bottomEdge_of_isEncodedBy_convexProj {a b : IntGrid 2} (hab : a ≤ b)
    {M : IntGrid 2 ⥤ ModuleCat.{u} R} (hEnc : IsEncodedBy (convexProjFunctor a b hab) M)
    (x : ℤ) (z : M.obj ![x, a 1]) : ¬ IsElementBornAt M ![x, a 1] z :=
  not_isElementBornAt_of_coord_eq_lower (c := ![x, a 1]) hab hEnc 1 rfl z

theorem leftEdge_ext_le (a₀ y : ℤ) :
    (![⊥, (y : WithBot ℤ)] : ExtIntGrid 2) ≤ intToExtGrid 2 ![a₀, y] :=
  fun i ↦ by fin_cases i <;> simp

theorem vert_int_le (a₀ y : ℤ) : (![a₀, y] : IntGrid 2) ≤ ![a₀, y + 1] := fun i ↦ by
  fin_cases i
  · exact le_rfl
  · change y ≤ y + 1; omega

/-- When $M$ is encoded by $\pi \colon \mathbb{Z}^2 \to [a, b]$, the horizontal morphism
$\overline{M}((-\infty, y) \le (a_0, y))$ in $\overline{\mathbb{Z}}^2$ is an isomorphism for every
$y \in \mathbb{Z}$. -/
theorem isIso_coinduce_map_leftEdge_of_isEncodedBy_convexProj {a b : IntGrid 2} (hab : a ≤ b)
    {M : IntGrid 2 ⥤ ModuleCat.{u} R} (hEnc : IsEncodedBy (convexProjFunctor a b hab) M) (y : ℤ) :
    IsIso (((coinduceExt R 2).obj M).map (homOfLE (leftEdge_ext_le (a 0) y))) := by
  have hDet := (isEncodedBy_convexProj_iff_isSDetermined_extBox hab M).mp hEnc
  refine ((isSDetermined_iff _ _).mp hDet).2 (leftEdge_ext_le (a 0) y) ?_
  ext s; simp only [Set.mem_inter_iff, Set.mem_Iic]
  refine ⟨fun ⟨hs, hsc⟩ ↦ ⟨hs, hsc.trans (leftEdge_ext_le (a 0) y)⟩,
    fun ⟨hs, hsd⟩ ↦ ⟨hs, fun i ↦ ?_⟩⟩
  fin_cases i
  · rcases mem_extBox_iff.mp hs 0 with ⟨hlo, _⟩ | hbot
    · have ha : a 0 + 1 ≤ a 0 := WithBot.coe_le_coe.mp (hlo.trans (by simpa using hsd 0)); omega
    · simp [hbot]
  · simpa using hsd 1

/-- If $M$ is encoded by $\pi \colon \mathbb{Z}^2 \to [a, b]$ and a nonzero element
$x \in M((a_0, y))$ maps to $0$ in $M((a_0, y + 1))$, then $x$ lifts across
$\overline{M}((-\infty, y)) \xrightarrow{\sim} M((a_0, y))$ to an element
$x_0 \in \overline{M}((-\infty, y))$ that dies at $(-\infty, y + 1)$ rather than at
$(a_0, y + 1)$. -/
theorem elementDiesAt_infinitary_leftEdge_of_dies_on_box_edge {a b : IntGrid 2} (hab : a ≤ b)
    {M : IntGrid 2 ⥤ ModuleCat.{u} R} (hEnc : IsEncodedBy (convexProjFunctor a b hab) M)
    (y : ℤ) {x : M.obj ![a 0, y]} (hx : x ≠ 0)
    (hMapZero : M.map (homOfLE (vert_int_le (a 0) y)) x = 0) :
    ∃ x₀ : ((coinduceExt R 2).obj M).obj ![⊥, (y : WithBot ℤ)],
      (coinduceExtObjIntIso M ![a 0, y]).hom
        (((coinduceExt R 2).obj M).map (homOfLE (leftEdge_ext_le (a 0) y)) x₀) = x ∧
      IsElementDiesAt ((coinduceExt R 2).obj M) ![⊥, (y : WithBot ℤ)]
        ![⊥, ((y + 1 : ℤ) : WithBot ℤ)] x₀ ∧
      ¬ IsElementDiesAt ((coinduceExt R 2).obj M) ![⊥, (y : WithBot ℤ)]
        (intToExtGrid 2 ![a 0, y + 1]) x₀ := by
  have hVertBot : (![⊥, (y : WithBot ℤ)] : ExtIntGrid 2) ≤ ![⊥, ((y + 1 : ℤ) : WithBot ℤ)] :=
    fun i ↦ by
      fin_cases i
      · exact le_rfl
      · exact WithBot.coe_le_coe.mpr (by omega)
  have := isIso_coinduce_map_leftEdge_of_isEncodedBy_convexProj hab hEnc y
  have := isIso_coinduce_map_leftEdge_of_isEncodedBy_convexProj hab hEnc (y + 1)
  let φ₀ := ((coinduceExt R 2).obj M).map (homOfLE (leftEdge_ext_le (a 0) y)) ≫
    (coinduceExtObjIntIso M ![a 0, y]).hom
  let φ₁ := ((coinduceExt R 2).obj M).map (homOfLE (leftEdge_ext_le (a 0) (y + 1))) ≫
    (coinduceExtObjIntIso M ![a 0, y + 1]).hom
  have : IsIso φ₀ := inferInstance
  have : IsIso φ₁ := inferInstance
  let x₀ := inv φ₀ x
  have hx₀_map : φ₀ x₀ = x := ConcreteCategory.congr_hom (IsIso.inv_hom_id φ₀) x
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hx (by rw [← hx₀_map, h0, map_zero])
  have hVertZero : (((coinduceExt R 2).obj M).map (homOfLE hVertBot)) x₀ = 0 := by
    apply (asIso φ₁).toLinearEquiv.injective; rw [map_zero]
    have hPath : ((coinduceExt R 2).obj M).map (homOfLE hVertBot) ≫
        ((coinduceExt R 2).obj M).map (homOfLE (leftEdge_ext_le (a 0) (y + 1))) =
        ((coinduceExt R 2).obj M).map (homOfLE (leftEdge_ext_le (a 0) y)) ≫
        ((coinduceExt R 2).obj M).map (homOfLE (intToExtGrid_le_of_le (vert_int_le (a 0) y))) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg ((coinduceExt R 2).obj M).map (Subsingleton.elim _ _)
    change (((coinduceExt R 2).obj M).map (homOfLE hVertBot) ≫
      ((coinduceExt R 2).obj M).map (homOfLE (leftEdge_ext_le (a 0) (y + 1))) ≫
      (coinduceExtObjIntIso M ![a 0, y + 1]).hom) x₀ = 0
    rw [reassoc_of% hPath, coinduceExtObjIntIso_hom_naturality_of_le]
    change M.map (homOfLE (vert_int_le (a 0) y)) (φ₀ x₀) = 0; rw [hx₀_map, hMapZero]
  refine ⟨x₀, hx₀_map, ⟨hVertBot, hVertZero, fun c' h₁ hlt ↦ ?_⟩, fun ⟨_, _, hMin⟩ ↦ hMin hVertBot
    (lt_of_le_of_ne (leftEdge_ext_le (a 0) (y + 1))
      fun hEq ↦ WithBot.bot_ne_coe (congr_fun hEq 0)) hVertZero⟩
  have hc0 : c' 0 = ⊥ := le_bot_iff.mp (by simpa using hlt.le 0)
  have hlo : (y : WithBot ℤ) ≤ c' 1 := by simpa using h₁ 1
  have hhi : c' 1 ≤ ((y + 1 : ℤ) : WithBot ℤ) := by simpa using hlt.le 1
  have hc'Eq : c' = ![⊥, (y : WithBot ℤ)] := by
    cases hc1 : c' 1 with
    | bot => rw [hc1] at hlo; exact False.elim ((WithBot.bot_lt_coe y).not_ge hlo)
    | coe z =>
      rw [hc1] at hlo hhi
      have hz₁ : y ≤ z := WithBot.coe_le_coe.mp hlo
      have hz₂ : z ≤ y + 1 := WithBot.coe_le_coe.mp hhi
      have hz_ne : z ≠ y + 1 := fun hEqZ ↦ hlt.ne <| funext fun j ↦ by
        fin_cases j <;> simp [hc0, hc1, hEqZ]
      have hzEq : z = y := by omega
      ext j; fin_cases j <;> simp [hc0, hc1, hzEq]
  subst hc'Eq; rw [Subsingleton.elim (homOfLE h₁) (𝟙 _), CategoryTheory.Functor.map_id]
  exact hx₀_ne

end BoundaryStabilization

end BirthsAndDeaths

/-! ### Private downward-closed indicator module infrastructure -/

section LowerSetIndicator

private theorem not_isZero_moduleCat_self (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Limits.IsZero (ModuleCat.of R R) :=
  fun h ↦ not_subsingleton (ModuleCat.of R R) (ModuleCat.isZero_iff_subsingleton.mp h)

private theorem epi_comp_iso_inv {D : Type*} [Category D] {X Y Z : D} {f : X ⟶ Y}
    (hf : Epi f) (e : Z ≅ Y) : Epi (f ≫ e.inv) :=
  ⟨fun a b h ↦ by
    have h₁ : f ≫ e.inv ≫ a = f ≫ e.inv ≫ b := by simpa using h
    simpa using e.hom ≫= hf.left_cancellation _ _ h₁⟩

private noncomputable def lowerSetObjVal {P : Type} (R : Type u) [CommRing R] (U : Set P) (c : P) :
    ModuleCat.{u} R :=
  @dite (ModuleCat.{u} R) (c ∈ U) (Classical.dec (c ∈ U))
    (fun _ ↦ ModuleCat.of R R) (fun _ ↦ ModuleCat.of R (ULift.{u} PUnit))

private theorem lowerSetObjVal_of_mem {P : Type} (R : Type u) [CommRing R] {U : Set P} {c : P}
    (hc : c ∈ U) : lowerSetObjVal R U c = ModuleCat.of R R :=
  @dite_eq_left (c ∈ U) (Classical.dec (c ∈ U)) hc _ _ _

private theorem lowerSetObjVal_of_notMem {P : Type} (R : Type u) [CommRing R] {U : Set P} {c : P}
    (hc : c ∉ U) : lowerSetObjVal R U c = ModuleCat.of R (ULift.{u} PUnit) :=
  @dite_eq_right (c ∈ U) (Classical.dec (c ∈ U)) hc _ _ _

private theorem isZero_lowerSetObjVal_of_notMem {P : Type} (R : Type u) [CommRing R] {U : Set P}
    {c : P} (hc : c ∉ U) : Limits.IsZero (lowerSetObjVal R U c) := by
  rw [lowerSetObjVal_of_notMem R hc]; exact ModuleCat.isZero_of_subsingleton _

@[reducible]
private noncomputable def lowerSetMod {P : Type} [PartialOrder P] (R : Type u) [CommRing R]
    (U : Set P) (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U) : P ⥤ ModuleCat.{u} R where
  obj c := lowerSetObjVal R U c
  map {c₁ c₂} f :=
    @dite (lowerSetObjVal R U c₁ ⟶ lowerSetObjVal R U c₂) (c₂ ∈ U) (Classical.dec (c₂ ∈ U))
      (fun hc₂ ↦ eqToHom (lowerSetObjVal_of_mem R (hU f.le hc₂)) ≫
        eqToHom (lowerSetObjVal_of_mem R hc₂).symm) (fun _ ↦ 0)
  map_id c := by
    by_cases hc : c ∈ U
    · rw [@dite_eq_left (c ∈ U) (Classical.dec (c ∈ U)) hc, eqToHom_trans, eqToHom_refl]
    · exact (isZero_lowerSetObjVal_of_notMem R hc).eq_of_src _ _
  map_comp {c₁ c₂ c₃} f g := by
    by_cases hc₃ : c₃ ∈ U
    · have hc₂ : c₂ ∈ U := hU g.le hc₃
      rw [@dite_eq_left (c₃ ∈ U) (Classical.dec (c₃ ∈ U)) hc₃,
        @dite_eq_left (c₂ ∈ U) (Classical.dec (c₂ ∈ U)) hc₂,
        @dite_eq_left (c₃ ∈ U) (Classical.dec (c₃ ∈ U)) hc₃]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · exact (isZero_lowerSetObjVal_of_notMem R hc₃).eq_of_tgt _ _

private theorem lowerSetMod_map_of_mem {P : Type} [PartialOrder P] (R : Type u) [CommRing R]
    {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U) {c₁ c₂ : P} (f : c₁ ⟶ c₂)
    (hc₂ : c₂ ∈ U) : (lowerSetMod R U hU).map f =
      eqToHom (lowerSetObjVal_of_mem R (hU f.le hc₂)) ≫
        eqToHom (lowerSetObjVal_of_mem R hc₂).symm :=
  @dite_eq_left (c₂ ∈ U) (Classical.dec (c₂ ∈ U)) hc₂ _ _ _

private theorem isPointwiseFinitelyPresented_lowerSetMod {P : Type} [PartialOrder P] (R : Type u)
    [CommRing R] {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U) :
    IsPointwiseFinitelyPresented (lowerSetMod R U hU) := by
  rw [isPointwiseFinitelyPresented_iff]; intro c
  change Module.FinitePresentation R (lowerSetObjVal R U c)
  by_cases hc : c ∈ U
  · rw [lowerSetObjVal_of_mem R hc]; change Module.FinitePresentation R R; infer_instance
  · rw [lowerSetObjVal_of_notMem R hc]
    exact Module.finitePresentation_of_surjective (0 : (Fin 0 → R) →ₗ[R] ULift.{u} PUnit)
      (fun x ↦ ⟨0, Subsingleton.elim _ x⟩) (by rw [LinearMap.ker_zero]; exact Module.Finite.fg_top)

private noncomputable def resLowerSetModIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (R : Type u) [CommRing R] (φ : P ⥤ Q)
    {UP : Set P} (hUP : ∀ ⦃x y : P⦄, x ≤ y → y ∈ UP → x ∈ UP)
    {UQ : Set Q} (hUQ : ∀ ⦃x y : Q⦄, x ≤ y → y ∈ UQ → x ∈ UQ)
    (hiff : ∀ p : P, φ.obj p ∈ UQ ↔ p ∈ UP) :
    (resMod R φ).obj (lowerSetMod R UQ hUQ) ≅ lowerSetMod R UP hUP :=
  NatIso.ofComponents
    (fun p ↦ @dite _ (p ∈ UP) (Classical.dec (p ∈ UP))
      (fun hp ↦ eqToIso ((lowerSetObjVal_of_mem R ((hiff p).mpr hp)).trans
        (lowerSetObjVal_of_mem R hp).symm))
      (fun hp ↦ eqToIso ((lowerSetObjVal_of_notMem R (mt (hiff p).mp hp)).trans
        (lowerSetObjVal_of_notMem R hp).symm)))
    (fun {p₁ p₂} f ↦ by
      by_cases hp₂ : p₂ ∈ UP
      · have hp₁ : p₁ ∈ UP := hUP f.le hp₂
        change (lowerSetMod R UQ hUQ).map (φ.map f) ≫ _ = _ ≫ (lowerSetMod R UP hUP).map f
        rw [lowerSetMod_map_of_mem R hUQ (φ.map f) ((hiff p₂).mpr hp₂),
          lowerSetMod_map_of_mem R hUP f hp₂, @dite_eq_left (p₂ ∈ UP) _ hp₂,
          @dite_eq_left (p₁ ∈ UP) _ hp₁]
        dsimp only [eqToIso.hom]; simp only [eqToHom_trans]
      · exact (isZero_lowerSetObjVal_of_notMem R hp₂).eq_of_tgt _ _)

private noncomputable def coinduceLowerSetModIso {n : ℕ} (R : Type u) [CommRing R]
    {UInt : Set (IntGrid n)} (hUInt : ∀ ⦃x y : IntGrid n⦄, x ≤ y → y ∈ UInt → x ∈ UInt)
    {UExt : Set (ExtIntGrid n)} (hUExt : ∀ ⦃x y : ExtIntGrid n⦄, x ≤ y → y ∈ UExt → x ∈ UExt)
    (hAgree : ∀ d : IntGrid n, intToExtGrid n d ∈ UExt ↔ d ∈ UInt)
    (hWitness : ∀ c : ExtIntGrid n, c ∈ UExt → ∃ d : IntGrid n, c ≤ intToExtGrid n d ∧ d ∈ UInt) :
    (coinduceExt R n).obj (lowerSetMod R UInt hUInt) ≅ lowerSetMod R UExt hUExt := by
  let M := lowerSetMod R UInt hUInt
  let N := lowerSetMod R UExt hUExt
  let eRes := resLowerSetModIso R (intGridIncl n) hUInt hUExt hAgree
  let φ : N ⟶ (coinduceExt R n).obj M := (resCoinduceAdjunction R n).homEquiv N M eRes.hom
  have hφ_π : ∀ (c : ExtIntGrid n) (d : intGridIci c),
      φ.app c ≫ (coinduceExtObjIsoLimit M c).hom ≫ limit.π (intGridIciProj c ⋙ M) d =
        N.map (homOfLE d.2) ≫ eRes.hom.app d.1 := fun c d ↦ by
    rw [coinduceExtObjIsoLimit_hom_π_eq_coinduceExtObjIntIso]
    change (((resCoinduceAdjunction R n).unit.app N).app c ≫
        ((coinduceExt R n).map eRes.hom).app c) ≫
        ((coinduceExt R n).obj M).map (homOfLE d.2) ≫ (coinduceExtObjIntIso M d.1).hom = _
    have hnat₁ := (((coinduceExt R n).map eRes.hom).naturality (homOfLE d.2)).symm
    have hnat₂ := (((resCoinduceAdjunction R n).unit.app N).naturality (homOfLE d.2)).symm
    dsimp only [Functor.comp_obj, Functor.id_obj] at hnat₂
    rw [Category.assoc, reassoc_of% hnat₁, coinduceExt_map_app_coinduceExtObjIntIso_hom,
      reassoc_of% hnat₂, coinduceExtObjIntIso_def, Iso.app_hom,
      unit_app_app_resIntGridCoinduceIso_hom_app_assoc]
  have : ∀ c : ExtIntGrid n, IsIso (φ.app c) := fun c ↦ by
    let F := intGridIciProj c ⋙ M
    by_cases hc : c ∈ UExt
    · obtain ⟨d₀, hcd₀, hd₀⟩ := hWitness c hc
      let j₀ : intGridIci c := ⟨d₀, hcd₀⟩
      let eLeg₀ : N.obj c ≅ F.obj j₀ := eqToIso ((lowerSetObjVal_of_mem R hc).trans
        (lowerSetObjVal_of_mem R hd₀).symm)
      have hLegEq : ∀ (d : intGridIci c) (hd : d.1 ∈ UInt),
          N.map (homOfLE d.2) ≫ eRes.hom.app d.1 =
            eqToHom (lowerSetObjVal_of_mem R hc) ≫ eqToHom (lowerSetObjVal_of_mem R hd).symm :=
        fun d hd ↦ by
          change (lowerSetMod R UExt hUExt).map (homOfLE d.2) ≫ eRes.hom.app d.1 = _
          rw [lowerSetMod_map_of_mem R hUExt (homOfLE d.2) ((hAgree d.1).mpr hd)]
          dsimp only [eRes, resLowerSetModIso, NatIso.ofComponents_hom_app]
          rw [@dite_eq_left (d.1 ∈ UInt) _ hd]; dsimp only [eqToIso.hom]; simp only [eqToHom_trans]
      let invMap : limit F ⟶ N.obj c := limit.π F j₀ ≫ eLeg₀.inv
      have hcomp₁ : φ.app c ≫ ((coinduceExtObjIsoLimit M c).hom ≫ invMap) = 𝟙 (N.obj c) := by
        dsimp only [invMap, eLeg₀, eqToIso.inv]
        have h₁ := hφ_π c j₀
        change φ.app c ≫ (coinduceExtObjIsoLimit M c).hom ≫ limit.π F j₀ = _ at h₁
        rw [reassoc_of% h₁, reassoc_of% (hLegEq j₀ hd₀)]; simp only [eqToHom_trans, eqToHom_refl]
      have hcomp₂ : ((coinduceExtObjIsoLimit M c).hom ≫ invMap) ≫ φ.app c =
          𝟙 (((coinduceExt R n).obj M).obj c) := by
        apply (cancel_mono (coinduceExtObjIsoLimit M c).hom).mp; rw [Category.id_comp]
        refine limit.hom_ext fun d ↦ ?_
        rw [Category.assoc, Category.assoc, hφ_π c d]
        by_cases hd : d.1 ∈ UInt
        · let jm : intGridIci c := ⟨fun i ↦ min (d₀ i) (d.1 i), inf_mem_intGridIci hcd₀ d.2⟩
          have hjm_d₀ : jm.1 ≤ d₀ := fun i ↦ min_le_left (d₀ i) (d.1 i)
          have hjm_d : jm.1 ≤ d.1 := fun i ↦ min_le_right (d₀ i) (d.1 i)
          rw [hLegEq d hd]; dsimp only [invMap, eLeg₀, eqToIso.inv]
          rw [← limit.w F (homOfLE hjm_d₀ : jm ⟶ j₀), ← limit.w F (homOfLE hjm_d : jm ⟶ d)]
          change ((coinduceExtObjIsoLimit M c).hom ≫
              (limit.π F jm ≫ (lowerSetMod R UInt hUInt).map (homOfLE hjm_d₀)) ≫
              eqToHom ((lowerSetObjVal_of_mem R hc).trans
                (lowerSetObjVal_of_mem R hd₀).symm).symm) ≫
            (eqToHom (lowerSetObjVal_of_mem R hc) ≫ eqToHom (lowerSetObjVal_of_mem R hd).symm) =
            (coinduceExtObjIsoLimit M c).hom ≫
              limit.π F jm ≫ (lowerSetMod R UInt hUInt).map (homOfLE hjm_d)
          rw [lowerSetMod_map_of_mem R hUInt (homOfLE hjm_d₀) hd₀,
            lowerSetMod_map_of_mem R hUInt (homOfLE hjm_d) hd]
          simp only [Category.assoc, eqToHom_trans]
        · exact (isZero_lowerSetObjVal_of_notMem R hd).eq_of_tgt _ _
      exact ⟨(coinduceExtObjIsoLimit M c).hom ≫ invMap, hcomp₁, hcomp₂⟩
    · have hZ₁ : Limits.IsZero (N.obj c) := isZero_lowerSetObjVal_of_notMem R hc
      have hZLim : Limits.IsZero (limit F) := by
        rw [Limits.IsZero.iff_id_eq_zero]; refine limit.hom_ext fun d ↦ ?_
        exact (isZero_lowerSetObjVal_of_notMem R
          (fun hd ↦ hc (hUExt d.2 ((hAgree d.1).mpr hd)))).eq_of_tgt _ _
      exact ⟨0, hZ₁.eq_of_src _ _, (hZLim.of_iso (coinduceExtObjIsoLimit M c)).eq_of_src _ _⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact (asIso φ).symm

private noncomputable def lowerSetGenHom {P : Type} [PartialOrder P] (R : Type u) [CommRing R]
    {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U) {b₀ : P} (hb₀ : b₀ ∈ U) :
    freeMorMod R b₀ ⟶ lowerSetMod R U hU :=
  freeMorDesc ((eqToIso (lowerSetObjVal_of_mem R hb₀)).inv (1 : ModuleCat.of R R))

private theorem epi_lowerSetGenHom {P : Type} [PartialOrder P] (R : Type u) [CommRing R]
    {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U) {b₀ : P} (hb₀ : b₀ ∈ U)
    (hle : ∀ c ∈ U, b₀ ≤ c) : Epi (lowerSetGenHom R hU hb₀) := by
  rw [NatTrans.epi_iff_epi_app]; intro c
  by_cases hc : c ∈ U
  · rw [ModuleCat.epi_iff_surjective]; intro y
    let r : R := (eqToIso (lowerSetObjVal_of_mem R hc)).hom y
    refine ⟨Finsupp.single (homOfLE (hle c hc)) r, ?_⟩
    rw [lowerSetGenHom, freeMorDesc_app_single]
    have hMap : (lowerSetMod R U hU).map (homOfLE (hle c hc))
        ((eqToIso (lowerSetObjVal_of_mem R hb₀)).inv (1 : ModuleCat.of R R)) =
        (eqToIso (lowerSetObjVal_of_mem R hc)).inv (1 : ModuleCat.of R R) := by
      change (eqToHom (lowerSetObjVal_of_mem R hb₀).symm ≫
        (lowerSetMod R U hU).map (homOfLE (hle c hc))) (1 : ModuleCat.of R R) = _
      rw [lowerSetMod_map_of_mem R hU (homOfLE (hle c hc)) hc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]; rfl
    rw [hMap, ← map_smul, show r • (1 : ModuleCat.of R R) = r from
      (smul_eq_mul r (1 : R)).trans (mul_one r)]
    exact ConcreteCategory.congr_hom (Iso.hom_inv_id (eqToIso (lowerSetObjVal_of_mem R hc))) y
  · exact ⟨fun g₁ g₂ _ ↦ (isZero_lowerSetObjVal_of_notMem R hc).eq_of_src g₁ g₂⟩

private theorem isZero_strictLowerColimit_bot {P : Type} [PartialOrder P] [OrderBot P]
    {R : Type u} [CommRing R] (N : P ⥤ ModuleCat.{u} R) :
    Limits.IsZero (colimit (strictLowerProj (⊥ : P) ⋙ N)) := by
  have : IsEmpty {d : P // d < (⊥ : P)} := ⟨fun d ↦ not_lt_bot d.2⟩
  exact (Limits.IsZero.iff_id_eq_zero _).mpr (colimit.hom_ext fun d ↦ isEmptyElim d)

@[reducible] private noncomputable def strictLowerColimitCoconeR {P : Type} [PartialOrder P]
    (R : Type u) [CommRing R] {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U)
    {c : P} (hLtMem : ∀ ⦃d : P⦄, d < c → d ∈ U) :
    Cocone (strictLowerProj c ⋙ lowerSetMod R U hU) where
  pt := ModuleCat.of R R
  ι := { app := fun d ↦ eqToHom (lowerSetObjVal_of_mem R (hLtMem d.2))
         naturality := fun d₁ d₂ f ↦ by
           change (lowerSetMod R U hU).map (homOfLE (Subtype.mk_le_mk.mp f.le)) ≫
             eqToHom (lowerSetObjVal_of_mem R (hLtMem d₂.2)) =
             eqToHom (lowerSetObjVal_of_mem R (hLtMem d₁.2)) ≫ 𝟙 (ModuleCat.of R R)
           rw [Category.comp_id, lowerSetMod_map_of_mem R hU
             (homOfLE (Subtype.mk_le_mk.mp f.le)) (hLtMem d₂.2),
             Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }

private noncomputable def isColimitStrictLowerColimitCoconeR {P : Type} [PartialOrder P]
    [OrderBot P] (R : Type u) [CommRing R] {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U)
    {c : P} (hcNe : c ≠ ⊥) (hLtMem : ∀ ⦃d : P⦄, d < c → d ∈ U) :
    IsColimit (strictLowerColimitCoconeR R hU hLtMem) :=
  let j₀ : {d : P // d < c} := ⟨⊥, bot_lt_iff_ne_bot.mpr hcNe⟩
  { desc := fun s ↦ eqToHom (lowerSetObjVal_of_mem R (hLtMem j₀.2)).symm ≫ s.ι.app j₀
    fac := fun s d ↦ by
      have hw := s.w (homOfLE (bot_le : j₀.1 ≤ d.1) : j₀ ⟶ d)
      dsimp [strictLowerColimitCoconeR]; rw [← hw]
      change eqToHom _ ≫ (eqToHom _ ≫
        (lowerSetMod R U hU).map (homOfLE (bot_le : j₀.1 ≤ d.1)) ≫ s.ι.app d) = _
      rw [lowerSetMod_map_of_mem R hU (homOfLE (bot_le : j₀.1 ≤ d.1)) (hLtMem d.2)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    uniq := fun s m hm ↦ by
      have hm₀ := hm j₀; dsimp [strictLowerColimitCoconeR] at hm₀
      rw [← hm₀, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }

private theorem isIso_strictLowerHom_lowerSetMod_of_mem_of_ne_bot {P : Type} [PartialOrder P]
    [OrderBot P] (R : Type u) [CommRing R] {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U)
    {c : P} (hc : c ∈ U) (hcNe : c ≠ ⊥) : IsIso (strictLowerHom (lowerSetMod R U hU) c) := by
  let N := lowerSetMod R U hU
  let hcColim := isColimitStrictLowerColimitCoconeR R hU hcNe fun _ hd ↦ hU hd.le hc
  let isoColim := (colimit.isColimit (strictLowerProj c ⋙ N)).coconePointUniqueUpToIso hcColim
  let j₀ : {d : P // d < c} := ⟨⊥, bot_lt_iff_ne_bot.mpr hcNe⟩
  have : IsIso (N.map (homOfLE j₀.2.le)) := by
    change IsIso ((lowerSetMod R U hU).map (homOfLE j₀.2.le))
    rw [lowerSetMod_map_of_mem R hU (homOfLE j₀.2.le) hc]; infer_instance
  have hιEq : colimit.ι (strictLowerProj c ⋙ N) j₀ ≫ isoColim.hom =
      eqToHom (lowerSetObjVal_of_mem R (hU bot_le hc)) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hcColim j₀
  have : IsIso (colimit.ι (strictLowerProj c ⋙ N) j₀) := by
    have : IsIso (colimit.ι (strictLowerProj c ⋙ N) j₀ ≫ isoColim.hom) := by
      rw [hιEq]; infer_instance
    exact IsIso.of_isIso_comp_right (colimit.ι (strictLowerProj c ⋙ N) j₀) isoColim.hom
  exact IsIso.of_isIso_fac_left (ι_strictLowerHom N c j₀)

private theorem isBirthPoint_lowerSetMod_iff {P : Type} [PartialOrder P] [OrderBot P] (R : Type u)
    [CommRing R] [Nontrivial R] {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U)
    (hUne : U.Nonempty) (c : P) : IsBirthPoint (lowerSetMod R U hU) c ↔ c = ⊥ := by
  rcases hUne with ⟨u₀, hu₀⟩
  have hbot : (⊥ : P) ∈ U := hU bot_le hu₀
  let N := lowerSetMod R U hU
  refine ⟨fun hBirth ↦ ?_, ?_⟩
  · by_contra hcNe; by_cases hc : c ∈ U
    · have := isIso_strictLowerHom_lowerSetMod_of_mem_of_ne_bot R hU hc hcNe
      exact hBirth inferInstance
    · exact not_isBirthPoint_of_isZero (isZero_lowerSetObjVal_of_notMem R hc) hBirth
  · rintro rfl; rw [isBirthPoint_iff]; intro hEpi
    have hIdZero : 𝟙 (N.obj ⊥) = 0 := by
      rw [← cancel_epi (strictLowerHom N ⊥)]
      exact (isZero_strictLowerColimit_bot N).eq_of_src _ _
    exact not_isZero_moduleCat_self R (((Limits.IsZero.iff_id_eq_zero _).mpr hIdZero).of_iso
      (eqToIso (lowerSetObjVal_of_mem R hbot)).symm)

private theorem isDeathPoint_lowerSetMod_iff {P : Type} [PartialOrder P] [OrderBot P] (R : Type u)
    [CommRing R] [Nontrivial R] {U : Set P} (hU : ∀ ⦃x y : P⦄, x ≤ y → y ∈ U → x ∈ U)
    (hUne : U.Nonempty) (c : P) :
    IsDeathPoint (lowerSetMod R U hU) c ↔ c ∉ U ∧ ∀ ⦃d : P⦄, d < c → d ∈ U := by
  rcases hUne with ⟨u₀, hu₀⟩
  have hbot : (⊥ : P) ∈ U := hU bot_le hu₀
  let N := lowerSetMod R U hU
  constructor
  · intro hDeath; by_cases hc : c ∈ U
    · exfalso; by_cases hcBot : c = ⊥
      · subst hcBot; exact hDeath ⟨fun g₁ g₂ _ ↦ (isZero_strictLowerColimit_bot N).eq_of_tgt g₁ g₂⟩
      · have := isIso_strictLowerHom_lowerSetMod_of_mem_of_ne_bot R hU hc hcBot
        exact hDeath inferInstance
    · refine ⟨hc, fun d hdc ↦ ?_⟩; by_contra hdNot
      let F := strictLowerProj c ⋙ N
      let w : {x : P // x < c} := ⟨d, hdc⟩
      let b₀ : {x : P // x < c} := ⟨⊥, bot_le.trans_lt hdc⟩
      have hZw : Limits.IsZero (F.obj w) := isZero_lowerSetObjVal_of_notMem R hdNot
      have hιBot : colimit.ι F b₀ = 0 := by
        rw [← colimit.w F (homOfLE (bot_le : b₀.1 ≤ w.1) : b₀ ⟶ w)]
        exact (hZw.eq_of_tgt (F.map (homOfLE (bot_le : b₀.1 ≤ w.1) : b₀ ⟶ w)) 0).symm ▸ zero_comp
      have hZColim : Limits.IsZero (colimit F) := by
        rw [Limits.IsZero.iff_id_eq_zero]; refine colimit.hom_ext fun x ↦ ?_
        rw [Category.comp_id, comp_zero]; by_cases hx : x.1 ∈ U
        · have : IsIso (F.map (homOfLE (bot_le : b₀.1 ≤ x.1) : b₀ ⟶ x)) := by
            change IsIso ((lowerSetMod R U hU).map (homOfLE (bot_le : b₀.1 ≤ x.1)))
            rw [lowerSetMod_map_of_mem R hU (homOfLE (bot_le : b₀.1 ≤ x.1)) hx]; infer_instance
          apply (cancel_epi (F.map (homOfLE (bot_le : b₀.1 ≤ x.1) : b₀ ⟶ x))).mp
          rw [comp_zero, colimit.w F (homOfLE (bot_le : b₀.1 ≤ x.1) : b₀ ⟶ x), hιBot]
        · exact (isZero_lowerSetObjVal_of_notMem R hx).eq_of_src _ _
      exact hDeath ⟨fun g₁ g₂ _ ↦ hZColim.eq_of_tgt g₁ g₂⟩
  · rintro ⟨hcNot, hLtMem⟩; rw [isDeathPoint_iff]; intro hMono
    have hcNe : c ≠ ⊥ := fun hEq ↦ hcNot (hEq ▸ hbot)
    let hcColim := isColimitStrictLowerColimitCoconeR R hU hcNe hLtMem
    let isoColim := (colimit.isColimit (strictLowerProj c ⋙ N)).coconePointUniqueUpToIso hcColim
    have hZColim : Limits.IsZero (colimit (strictLowerProj c ⋙ N)) :=
      (Limits.IsZero.iff_id_eq_zero _).mpr ((cancel_mono (strictLowerHom N c)).mp
        ((isZero_lowerSetObjVal_of_notMem R hcNot).eq_of_tgt _ _))
    exact not_isZero_moduleCat_self R (hZColim.of_iso isoColim.symm)

end LowerSetIndicator

/-! ### Lower-quadrant module on $\mathbb{Z}^2$ and explicit presentation of $\overline{M}$ -/

section LowerQuadrantExample

private theorem lowerQuadrantInt_lower :
    ∀ ⦃x y : IntGrid 2⦄, x ≤ y → y ∈ Set.Iic (0 : IntGrid 2) → x ∈ Set.Iic (0 : IntGrid 2) :=
  fun _ _ hxy hy ↦ hxy.trans hy

private theorem lowerQuadrantExt_lower :
    ∀ ⦃x y : ExtIntGrid 2⦄,
      x ≤ y → y ∈ Set.Iic (intToExtGrid 2 0) → x ∈ Set.Iic (intToExtGrid 2 0) :=
  fun _ _ hxy hy ↦ hxy.trans hy

/-- The lower-quadrant $R\mathbb{Z}^2$-module sending $c \in \mathbb{Z}^2$ to $R$ if $c \le (0, 0)$
and to $0$ (`ULift PUnit`) otherwise, with identity morphisms on $c_1 \le c_2 \le (0, 0)$ and zero
morphisms otherwise. -/
noncomputable def lowerQuadrantMod (R : Type u) [CommRing R] : IntGrid 2 ⥤ ModuleCat.{u} R :=
  lowerSetMod R (Set.Iic (0 : IntGrid 2)) lowerQuadrantInt_lower

theorem lowerQuadrantMod_obj_of_le (R : Type u) [CommRing R] {c : IntGrid 2} (hc : c ≤ 0) :
    (lowerQuadrantMod R).obj c = ModuleCat.of R R := lowerSetObjVal_of_mem R hc

theorem lowerQuadrantMod_obj_of_not_le (R : Type u) [CommRing R] {c : IntGrid 2} (hc : ¬ c ≤ 0) :
    (lowerQuadrantMod R).obj c = ModuleCat.of R (ULift.{u} PUnit) := lowerSetObjVal_of_notMem R hc

theorem isZero_lowerQuadrantMod_obj_of_not_le (R : Type u) [CommRing R] {c : IntGrid 2}
    (hc : ¬ c ≤ 0) : Limits.IsZero ((lowerQuadrantMod R).obj c) :=
  isZero_lowerSetObjVal_of_notMem R hc

theorem lowerQuadrantMod_map_of_le (R : Type u) [CommRing R] {c₁ c₂ : IntGrid 2} (f : c₁ ⟶ c₂)
    (hc₂ : c₂ ≤ 0) : (lowerQuadrantMod R).map f =
      eqToHom (lowerQuadrantMod_obj_of_le R (f.le.trans hc₂)) ≫
        eqToHom (lowerQuadrantMod_obj_of_le R hc₂).symm :=
  lowerSetMod_map_of_mem R lowerQuadrantInt_lower f hc₂

/-- Explicit extended lower-quadrant $R\overline{\mathbb{Z}}^2$-module sending
$c \in \overline{\mathbb{Z}}^2$ to $R$ if $c \le (0, 0)$ and to $0$ otherwise. -/
noncomputable def extLowerQuadrantMod (R : Type u) [CommRing R] : ExtIntGrid 2 ⥤ ModuleCat.{u} R :=
  lowerSetMod R (Set.Iic (intToExtGrid 2 0)) lowerQuadrantExt_lower

theorem extLowerQuadrantMod_obj_of_le (R : Type u) [CommRing R] {c : ExtIntGrid 2}
    (hc : c ≤ intToExtGrid 2 0) : (extLowerQuadrantMod R).obj c = ModuleCat.of R R :=
  lowerSetObjVal_of_mem R hc

theorem extLowerQuadrantMod_map_of_le (R : Type u) [CommRing R] {c₁ c₂ : ExtIntGrid 2}
    (f : c₁ ⟶ c₂) (hc₂ : c₂ ≤ intToExtGrid 2 0) : (extLowerQuadrantMod R).map f =
      eqToHom (extLowerQuadrantMod_obj_of_le R (f.le.trans hc₂)) ≫
        eqToHom (extLowerQuadrantMod_obj_of_le R hc₂).symm :=
  lowerSetMod_map_of_mem R lowerQuadrantExt_lower f hc₂

theorem isZero_extLowerQuadrantMod_obj_of_not_le (R : Type u) [CommRing R] {c : ExtIntGrid 2}
    (hc : ¬ c ≤ intToExtGrid 2 0) : Limits.IsZero ((extLowerQuadrantMod R).obj c) :=
  isZero_lowerSetObjVal_of_notMem R hc

/-- Natural isomorphism identifying $\overline{\mathrm{lowerQuadrantMod}\, R}$ with
`extLowerQuadrantMod R`. -/
noncomputable def coinduceLowerQuadrantModIso (R : Type u) [CommRing R] :
    (coinduceExt R 2).obj (lowerQuadrantMod R) ≅ extLowerQuadrantMod R :=
  coinduceLowerSetModIso R lowerQuadrantInt_lower lowerQuadrantExt_lower
    (fun _ ↦ intToExtGrid_le_iff) (fun _ hc ↦ ⟨0, hc, Set.mem_Iic.mpr le_rfl⟩)

/-- For every $n \in \mathbb{N}$, $0 \le (1, \ldots, 1)$ in $\mathbb{Z}^n$. -/
theorem zero_le_unitVec (n : ℕ) : (0 : IntGrid n) ≤ unitVec n :=
  fun _ ↦ by change (0 : ℤ) ≤ 1; omega

/-- `lowerQuadrantMod R` is pointwise finitely presented over any commutative ring $R$. -/
theorem isPointwiseFinitelyPresented_lowerQuadrantMod (R : Type u) [CommRing R] :
    IsPointwiseFinitelyPresented (lowerQuadrantMod R) :=
  isPointwiseFinitelyPresented_lowerSetMod R lowerQuadrantInt_lower

/-- `lowerQuadrantMod R` is encoded by $\pi \colon \mathbb{Z}^2 \to [(0, 0), (1, 1)]$. -/
theorem isEncodedBy_convexProj_lowerQuadrantMod (R : Type u) [CommRing R] :
    IsEncodedBy (convexProjFunctor 0 (unitVec 2) (zero_le_unitVec 2)) (lowerQuadrantMod R) := by
  let π := convexProjFunctor 0 (unitVec 2) (zero_le_unitVec 2)
  let UBox : Set ↥(Set.Icc (0 : IntGrid 2) (unitVec 2)) := {t | t.1 ≤ 0}
  have hUBox : ∀ ⦃x y : ↥(Set.Icc (0 : IntGrid 2) (unitVec 2))⦄,
      x ≤ y → y ∈ UBox → x ∈ UBox := fun _ _ hxy hy ↦ (Subtype.mk_le_mk.mp hxy).trans hy
  have hiff : ∀ c : IntGrid 2, π.obj c ∈ UBox ↔ c ∈ Set.Iic (0 : IntGrid 2) := fun c ↦
    ⟨fun h i ↦ by
      have hi : convexProjVal 0 (unitVec 2) c i ≤ (0 : IntGrid 2) i := h i
      simp only [convexProjVal_apply, Pi.zero_apply, unitVec_apply] at hi ⊢; omega,
     fun h i ↦ by
      have hi : c i ≤ (0 : IntGrid 2) i := h i
      change convexProjVal 0 (unitVec 2) c i ≤ (0 : IntGrid 2) i
      simp only [convexProjVal_apply, Pi.zero_apply, unitVec_apply] at hi ⊢; omega⟩
  exact ⟨lowerSetMod R UBox hUBox, ⟨resLowerSetModIso R π lowerQuadrantInt_lower hUBox hiff⟩⟩

/-- `lowerQuadrantMod R` is finitely determined over any commutative ring $R$. -/
theorem isFinitelyDetermined_lowerQuadrantMod (R : Type u) [CommRing R] :
    IsFinitelyDetermined (lowerQuadrantMod R) :=
  ⟨isPointwiseFinitelyPresented_lowerQuadrantMod R, 0, unitVec 2, zero_le_unitVec 2,
    isEncodedBy_convexProj_lowerQuadrantMod R⟩

/-- The coinduced lower-quadrant module is $\overline{[(1, 1), (1, 1)]}$-determined. -/
theorem isSDetermined_coinduce_lowerQuadrantMod (R : Type u) [CommRing R] :
    IsSDetermined (extBox (unitVec 2) (unitVec 2))
      ((coinduceExt R 2).obj (lowerQuadrantMod R)) := by
  have h := (isEncodedBy_convexProj_iff_isSDetermined_extBox (zero_le_unitVec 2)
    (lowerQuadrantMod R)).mp (isEncodedBy_convexProj_lowerQuadrantMod R)
  rwa [zero_add] at h

/-- Explicit 4-element description of $\overline{[(1, 1), (1, 1)]} \subseteq
\overline{\mathbb{Z}}^2$. -/
theorem extBox_unitVec_two_eq :
    extBox (unitVec 2) (unitVec 2) = {![⊥, ⊥], ![1, ⊥], ![⊥, 1], ![1, 1]} := by
  ext c; rw [mem_extBox_iff, Fin.forall_fin_two]
  simp only [unitVec_apply, WithBot.coe_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : ∀ x : WithBot ℤ, ((1 : WithBot ℤ) ≤ x ∧ x ≤ 1) ↔ x = 1 :=
    fun _ ↦ ⟨fun ⟨hlo, hhi⟩ ↦ le_antisymm hhi hlo, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  rw [h1 (c 0), h1 (c 1)]
  have hc : c = ![c 0, c 1] := funext fun i ↦ by fin_cases i <;> rfl
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  rintro ⟨h0 | h0, h1' | h1'⟩
  · exact Or.inr (Or.inr (Or.inr (by rw [hc, h0, h1'])))
  · exact Or.inr (Or.inl (by rw [hc, h0, h1']))
  · exact Or.inr (Or.inr (Or.inl (by rw [hc, h0, h1'])))
  · exact Or.inl (by rw [hc, h0, h1'])

private theorem bot_extIntGrid_two_eq : (⊥ : ExtIntGrid 2) = ![⊥, ⊥] :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- For $c \le (0, 0)$, $\overline{\mathrm{lowerQuadrantMod}\, R}(c) \cong R$. -/
noncomputable def coinduceLowerQuadrantModObjIsoOfLEZero (R : Type u) [CommRing R]
    {c : ExtIntGrid 2} (hc : c ≤ intToExtGrid 2 0) :
    ((coinduceExt R 2).obj (lowerQuadrantMod R)).obj c ≅ ModuleCat.of R R :=
  (coinduceLowerQuadrantModIso R).app c ≪≫ eqToIso (extLowerQuadrantMod_obj_of_le R hc)

/-- At $(-\infty, -\infty)$, the coinduced lower-quadrant module evaluates to $R$. -/
noncomputable def coinduceLowerQuadrantModBotIso (R : Type u) [CommRing R] :
    ((coinduceExt R 2).obj (lowerQuadrantMod R)).obj ![⊥, ⊥] ≅ ModuleCat.of R R :=
  coinduceLowerQuadrantModObjIsoOfLEZero R (fun i ↦ by fin_cases i <;> exact bot_le)

/-- For $c \not\le (0, 0)$, $\overline{\mathrm{lowerQuadrantMod}\, R}(c)$ is zero. -/
theorem isZero_coinduce_lowerQuadrantMod_of_not_le_zero (R : Type u) [CommRing R]
    {c : ExtIntGrid 2} (hc : ¬ c ≤ intToExtGrid 2 0) :
    Limits.IsZero (((coinduceExt R 2).obj (lowerQuadrantMod R)).obj c) :=
  (isZero_extLowerQuadrantMod_obj_of_not_le R hc).of_iso ((coinduceLowerQuadrantModIso R).app c)

private theorem not_one_bot_le_zero : ¬ (![1, ⊥] : ExtIntGrid 2) ≤ intToExtGrid 2 0 := fun h ↦
  absurd (WithBot.coe_le_coe.mp (by simpa using h 0 : ((1 : ℤ) : WithBot ℤ) ≤ 0)) (by omega)

private theorem not_bot_one_le_zero : ¬ (![⊥, 1] : ExtIntGrid 2) ≤ intToExtGrid 2 0 := fun h ↦
  absurd (WithBot.coe_le_coe.mp (by simpa using h 1 : ((1 : ℤ) : WithBot ℤ) ≤ 0)) (by omega)

/-- Zero-fiber evaluations at $(-\infty, 1)$, $(1, -\infty)$, and $(1, 1)$. -/
theorem isZero_coinduce_lowerQuadrantMod_box_others (R : Type u) [CommRing R] :
    Limits.IsZero (((coinduceExt R 2).obj (lowerQuadrantMod R)).obj ![⊥, 1]) ∧
      Limits.IsZero (((coinduceExt R 2).obj (lowerQuadrantMod R)).obj ![1, ⊥]) ∧
      Limits.IsZero (((coinduceExt R 2).obj (lowerQuadrantMod R)).obj ![1, 1]) :=
  ⟨isZero_coinduce_lowerQuadrantMod_of_not_le_zero R not_bot_one_le_zero,
    isZero_coinduce_lowerQuadrantMod_of_not_le_zero R not_one_bot_le_zero,
    isZero_coinduce_lowerQuadrantMod_of_not_le_zero R fun h ↦
      absurd (WithBot.coe_le_coe.mp (by simpa using h 0 : ((1 : ℤ) : WithBot ℤ) ≤ 0)) (by omega)⟩

/-- The coinduced lower-quadrant module is finitely presented over any commutative ring $R$. -/
theorem isFinitelyPresentedMod_coinduce_lowerQuadrantMod (R : Type u) [CommRing R] :
    IsFinitelyPresentedMod ((coinduceExt R 2).obj (lowerQuadrantMod R)) :=
  (isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt_unconditional
    (lowerQuadrantMod R)).mp (isFinitelyDetermined_lowerQuadrantMod R)

private theorem bot_vec_le (c : ExtIntGrid 2) : (![⊥, ⊥] : ExtIntGrid 2) ≤ c :=
  fun i ↦ by fin_cases i <;> exact bot_le

/-- Relation morphism for presenting $\overline{\mathrm{lowerQuadrantMod}\, R}$. -/
noncomputable def lowerQuadrantRelHom (R : Type u) [CommRing R] :
    (freeMorMod R (![1, ⊥] : ExtIntGrid 2) ⊞ freeMorMod R (![⊥, 1] : ExtIntGrid 2)) ⟶
      freeMorMod R (![⊥, ⊥] : ExtIntGrid 2) :=
  biprod.desc
    (freeMorDesc ((freeMorMod R (![⊥, ⊥] : ExtIntGrid 2)).map (homOfLE (bot_vec_le ![1, ⊥]))
      (freeMorGen R (![⊥, ⊥] : ExtIntGrid 2))))
    (freeMorDesc ((freeMorMod R (![⊥, ⊥] : ExtIntGrid 2)).map (homOfLE (bot_vec_le ![⊥, 1]))
      (freeMorGen R (![⊥, ⊥] : ExtIntGrid 2))))

private noncomputable def extLowerQuadrantGenHom (R : Type u) [CommRing R] :
    freeMorMod R (![⊥, ⊥] : ExtIntGrid 2) ⟶ extLowerQuadrantMod R :=
  lowerSetGenHom R lowerQuadrantExt_lower (bot_vec_le (intToExtGrid 2 0))

/-- Generator morphism for presenting $\overline{\mathrm{lowerQuadrantMod}\, R}$. -/
noncomputable def lowerQuadrantGenHom (R : Type u) [CommRing R] :
    freeMorMod R (![⊥, ⊥] : ExtIntGrid 2) ⟶ (coinduceExt R 2).obj (lowerQuadrantMod R) :=
  extLowerQuadrantGenHom R ≫ (coinduceLowerQuadrantModIso R).inv

private instance instEpiExtLowerQuadrantGenHom (R : Type u) [CommRing R] :
    Epi (extLowerQuadrantGenHom R) :=
  epi_lowerSetGenHom R lowerQuadrantExt_lower (bot_vec_le (intToExtGrid 2 0)) fun c _ ↦ bot_vec_le c

/-- `lowerQuadrantGenHom R` is an epimorphism. -/
instance instEpiLowerQuadrantGenHom (R : Type u) [CommRing R] : Epi (lowerQuadrantGenHom R) :=
  epi_comp_iso_inv (inferInstance : Epi (extLowerQuadrantGenHom R)) (coinduceLowerQuadrantModIso R)

private theorem lowerQuadrantRelHom_comp_extGenHom (R : Type u) [CommRing R] :
    lowerQuadrantRelHom R ≫ extLowerQuadrantGenHom R = 0 := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [lowerQuadrantRelHom, biprod.inl_desc_assoc, comp_zero]
    have : Subsingleton ((extLowerQuadrantMod R).obj ![1, ⊥]) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_extLowerQuadrantMod_obj_of_not_le R not_one_bot_le_zero)
    exact freeMorMod_hom_ext (Subsingleton.elim _ _)
  · rw [lowerQuadrantRelHom, biprod.inr_desc_assoc, comp_zero]
    have : Subsingleton ((extLowerQuadrantMod R).obj ![⊥, 1]) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_extLowerQuadrantMod_obj_of_not_le R not_bot_one_le_zero)
    exact freeMorMod_hom_ext (Subsingleton.elim _ _)

/-- The explicit presentation morphisms compose to zero. -/
theorem lowerQuadrantRelHom_comp_genHom (R : Type u) [CommRing R] :
    lowerQuadrantRelHom R ≫ lowerQuadrantGenHom R = 0 := by
  rw [lowerQuadrantGenHom, ← Category.assoc, lowerQuadrantRelHom_comp_extGenHom, zero_comp]

private theorem not_le_extIntGrid_zero_cases {c : ExtIntGrid 2} (hc : ¬ c ≤ intToExtGrid 2 0) :
    (![1, ⊥] : ExtIntGrid 2) ≤ c ∨ (![⊥, 1] : ExtIntGrid 2) ≤ c := by
  change ¬ ∀ i : Fin 2, c i ≤ intToExtGrid 2 0 i at hc
  rw [Fin.forall_fin_two] at hc; push Not at hc
  by_cases h0 : intToExtGrid 2 0 0 < c 0
  · left; intro i; fin_cases i
    · cases hx : c 0 with
      | bot => rw [hx] at h0; exact False.elim (not_lt_bot h0)
      | coe z =>
        rw [hx] at h0; have hz : 0 < z := WithBot.coe_lt_coe.mp (by simpa using h0)
        simp only [Fin.zero_eta, Matrix.cons_val_zero, hx, ← WithBot.coe_one]
        exact WithBot.coe_le_coe.mpr (by omega)
    · exact bot_le
  · have h1 : intToExtGrid 2 0 1 < c 1 := hc (le_of_not_gt h0)
    right; intro i; fin_cases i
    · exact bot_le
    · cases hy : c 1 with
      | bot => rw [hy] at h1; exact False.elim (not_lt_bot h1)
      | coe z =>
        rw [hy] at h1; have hz : 0 < z := WithBot.coe_lt_coe.mp (by simpa using h1)
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hy, ← WithBot.coe_one]
        exact WithBot.coe_le_coe.mpr (by omega)

/-- Exactness of the explicit finite presentation
$$R[\mathrm{Mor}_{\overline{\mathbb{Z}}^2}((1, -\infty), -)] \oplus
  R[\mathrm{Mor}_{\overline{\mathbb{Z}}^2}((-\infty, 1), -)] \longrightarrow
  R[\mathrm{Mor}_{\overline{\mathbb{Z}}^2}((-\infty, -\infty), -)] \longrightarrow
  \overline{\mathrm{lowerQuadrantMod}\, R} \longrightarrow 0.$$ -/
theorem exact_lowerQuadrantPresentation (R : Type u) [CommRing R] :
    (ShortComplex.mk (lowerQuadrantRelHom R) (lowerQuadrantGenHom R)
      (lowerQuadrantRelHom_comp_genHom R)).Exact := by
  let S₀ := ShortComplex.mk (lowerQuadrantRelHom R) (extLowerQuadrantGenHom R)
    (lowerQuadrantRelHom_comp_extGenHom R)
  let S₁ := ShortComplex.mk (lowerQuadrantRelHom R) (lowerQuadrantGenHom R)
    (lowerQuadrantRelHom_comp_genHom R)
  suffices hEx₀ : S₀.Exact by
    have eIso : S₀ ≅ S₁ := ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (coinduceLowerQuadrantModIso R).symm (by simp [S₀, S₁])
      (by dsimp [S₀, S₁, lowerQuadrantGenHom]; rw [Category.id_comp])
    exact ((ShortComplex.exact_and_epi_g_iff_of_iso eIso).mp ⟨hEx₀, inferInstance⟩).1
  suffices Nonempty (IsColimit (CokernelCofork.ofπ (extLowerQuadrantGenHom R)
      (lowerQuadrantRelHom_comp_extGenHom R))) from
    (S₀.exact_and_epi_g_iff_g_is_cokernel.mpr this).1
  have hGenVal : (extLowerQuadrantGenHom R).app ![⊥, ⊥] (freeMorGen R ![⊥, ⊥]) =
      (eqToIso (extLowerQuadrantMod_obj_of_le R (bot_vec_le _))).inv (1 : ModuleCat.of R R) :=
    freeMorDesc_app_freeMorGen _
  have hDesc : ∀ {Z : ExtIntGrid 2 ⥤ ModuleCat.{u} R}
      (k : freeMorMod R (![⊥, ⊥] : ExtIntGrid 2) ⟶ Z), lowerQuadrantRelHom R ≫ k = 0 →
      { u : extLowerQuadrantMod R ⟶ Z // extLowerQuadrantGenHom R ≫ u = k } := fun {Z} k hk ↦ by
    let z₀ : Z.obj ![⊥, ⊥] := k.app ![⊥, ⊥] (freeMorGen R ![⊥, ⊥])
    have hz_kill : ∀ {p : ExtIntGrid 2} (hKill :
        freeMorDesc ((freeMorMod R (![⊥, ⊥] : ExtIntGrid 2)).map (homOfLE (bot_vec_le p))
          (freeMorGen R (![⊥, ⊥] : ExtIntGrid 2))) ≫ k = 0),
        Z.map (homOfLE (bot_vec_le p)) z₀ = 0 := fun {p} hKill ↦ by
      have hval := ConcreteCategory.congr_hom (congr_app hKill p) (freeMorGen R p)
      rw [NatTrans.comp_app, ModuleCat.comp_apply, freeMorDesc_app_freeMorGen,
        NatTrans.app_zero] at hval
      exact (ConcreteCategory.congr_hom (k.naturality (homOfLE (bot_vec_le p)))
        (freeMorGen R (![⊥, ⊥] : ExtIntGrid 2))).symm.trans hval
    have hz_one_bot : Z.map (homOfLE (bot_vec_le ![1, ⊥])) z₀ = 0 := hz_kill (by
      have h1 : biprod.inl ≫ lowerQuadrantRelHom R ≫ k = 0 := by rw [hk, comp_zero]
      rwa [lowerQuadrantRelHom, biprod.inl_desc_assoc] at h1)
    have hz_bot_one : Z.map (homOfLE (bot_vec_le ![⊥, 1])) z₀ = 0 := hz_kill (by
      have h2 : biprod.inr ≫ lowerQuadrantRelHom R ≫ k = 0 := by rw [hk, comp_zero]
      rwa [lowerQuadrantRelHom, biprod.inr_desc_assoc] at h2)
    have hz_not_le : ∀ {c : ExtIntGrid 2}, ¬ c ≤ intToExtGrid 2 0 →
        Z.map (homOfLE (bot_vec_le c)) z₀ = 0 := fun {c} hc ↦ by
      rcases not_le_extIntGrid_zero_cases hc with hle₁ | hle₂
      · rw [Subsingleton.elim (homOfLE (bot_vec_le c))
          (homOfLE (bot_vec_le ![1, ⊥]) ≫ homOfLE hle₁),
          Functor.map_comp, ModuleCat.comp_apply, hz_one_bot, map_zero]
      · rw [Subsingleton.elim (homOfLE (bot_vec_le c))
          (homOfLE (bot_vec_le ![⊥, 1]) ≫ homOfLE hle₂),
          Functor.map_comp, ModuleCat.comp_apply, hz_bot_one, map_zero]
    refine ⟨{ app := fun c ↦
                @dite ((extLowerQuadrantMod R).obj c ⟶ Z.obj c)
                  (c ≤ intToExtGrid 2 0) (Classical.dec (c ≤ intToExtGrid 2 0))
                  (fun hc ↦ eqToHom (extLowerQuadrantMod_obj_of_le R hc) ≫
                    ModuleCat.ofHom (LinearMap.toSpanSingleton R (Z.obj c)
                      (Z.map (homOfLE (bot_vec_le c)) z₀))) (fun _ ↦ 0)
              naturality := fun {c₁ c₂} f ↦ ?_ }, ?_⟩
    · by_cases hc₂ : c₂ ≤ intToExtGrid 2 0
      · have hc₁ : c₁ ≤ intToExtGrid 2 0 := f.le.trans hc₂
        rw [@dite_eq_left _ _ hc₂, @dite_eq_left _ _ hc₁, extLowerQuadrantMod_map_of_le R f hc₂]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        apply (cancel_epi (eqToHom (extLowerQuadrantMod_obj_of_le R hc₁))).mpr
        refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply]
        rw [map_smul]; congr 1
        change Z.map (homOfLE (bot_vec_le c₂)) z₀ = (Z.map (homOfLE (bot_vec_le c₁)) ≫ Z.map f) z₀
        rw [← Functor.map_comp]; exact congrArg (fun u ↦ Z.map u z₀) (Subsingleton.elim _ _)
      · by_cases hc₁ : c₁ ≤ intToExtGrid 2 0
        · rw [@dite_eq_right _ _ hc₂, @dite_eq_left _ _ hc₁, comp_zero, Category.assoc]
          have hZeroRhs : ModuleCat.ofHom (LinearMap.toSpanSingleton R (Z.obj c₁)
              (Z.map (homOfLE (bot_vec_le c₁)) z₀)) ≫ Z.map f = 0 := by
            refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
              LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.zero_apply, map_smul]
            have hz₂ : (Z.map f) ((Z.map (homOfLE (bot_vec_le c₁))) z₀) = 0 := by
              change (Z.map (homOfLE (bot_vec_le c₁)) ≫ Z.map f) z₀ = 0
              rw [← Functor.map_comp,
                Subsingleton.elim (homOfLE (bot_vec_le c₁) ≫ f) (homOfLE (bot_vec_le c₂))]
              exact hz_not_le hc₂
            rw [hz₂, smul_zero]
          rw [hZeroRhs, comp_zero]
        · exact (isZero_extLowerQuadrantMod_obj_of_not_le R hc₁).eq_of_src _ _
    · refine freeMorMod_hom_ext ?_
      simp only [NatTrans.comp_app, ModuleCat.comp_apply, hGenVal]
      rw [@dite_eq_left (![⊥, ⊥] ≤ intToExtGrid 2 0) _ (bot_vec_le _)]
      change (ModuleCat.ofHom (LinearMap.toSpanSingleton R (Z.obj ![⊥, ⊥])
        (Z.map (homOfLE (bot_vec_le ![⊥, ⊥])) (k.app ![⊥, ⊥] (freeMorGen R ![⊥, ⊥])))))
        ((eqToHom (extLowerQuadrantMod_obj_of_le R (bot_vec_le (intToExtGrid 2 0))).symm ≫
          eqToHom (extLowerQuadrantMod_obj_of_le R (bot_vec_le (intToExtGrid 2 0))))
          (1 : ModuleCat.of R R)) = _
      rw [eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]
      change (1 : R) •
        Z.map (homOfLE (bot_vec_le ![⊥, ⊥])) (k.app ![⊥, ⊥] (freeMorGen R ![⊥, ⊥])) = _
      rw [one_smul, Subsingleton.elim (homOfLE (bot_vec_le ![⊥, ⊥])) (𝟙 _),
        CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  exact ⟨CokernelCofork.IsColimit.ofπ _ _ (fun k hk ↦ (hDesc k hk).1) (fun k hk ↦ (hDesc k hk).2)
    (fun k hk _ hm ↦ (cancel_epi (extLowerQuadrantGenHom R)).mp (hm.trans (hDesc k hk).2.symm))⟩

/-- Bundled explicit presentation of $\overline{\mathrm{lowerQuadrantMod}\, R}$. -/
theorem lowerQuadrantExplicitPresentation (R : Type u) [CommRing R] :
    ∃ (f : (freeMorMod R (![1, ⊥] : ExtIntGrid 2) ⊞ freeMorMod R (![⊥, 1] : ExtIntGrid 2)) ⟶
        freeMorMod R (![⊥, ⊥] : ExtIntGrid 2))
      (g : freeMorMod R (![⊥, ⊥] : ExtIntGrid 2) ⟶ (coinduceExt R 2).obj (lowerQuadrantMod R))
      (w : f ≫ g = 0), (ShortComplex.mk f g w).Exact ∧ Epi g :=
  ⟨lowerQuadrantRelHom R, lowerQuadrantGenHom R, lowerQuadrantRelHom_comp_genHom R,
    exact_lowerQuadrantPresentation R, inferInstance⟩

/-- Over any nontrivial commutative ring $R$, $(-\infty, -\infty)$ is the unique birth point of the
coinduced lower-quadrant module on $\overline{\mathbb{Z}}^2$. -/
theorem isBirthPoint_coinduce_lowerQuadrantMod_iff (R : Type u) [CommRing R] [Nontrivial R]
    (c : ExtIntGrid 2) :
    IsBirthPoint ((coinduceExt R 2).obj (lowerQuadrantMod R)) c ↔ c = ![⊥, ⊥] := by
  rw [isBirthPoint_iff_of_iso (coinduceLowerQuadrantModIso R) c]; dsimp only [extLowerQuadrantMod]
  exact (isBirthPoint_lowerSetMod_iff R lowerQuadrantExt_lower
    ⟨intToExtGrid 2 0, Set.mem_Iic.mpr le_rfl⟩ c).trans
    ⟨fun h ↦ h.trans bot_extIntGrid_two_eq, fun h ↦ h.trans bot_extIntGrid_two_eq.symm⟩

/-- Non-strict index $d \le c$ on $S = \overline{[(1, 1), (1, 1)]}$ makes $(-\infty, -\infty)$ an
epimorphism, whereas strict $d < c$ makes $(-\infty, -\infty)$ a birth. -/
theorem epi_colimitIicSubposetMap_lowerQuadrantMod_bot (R : Type u) [CommRing R] [Nontrivial R] :
    Epi (colimitIicSubposetMap (extBox (unitVec 2) (unitVec 2))
      ((coinduceExt R 2).obj (lowerQuadrantMod R)) ![⊥, ⊥]) ∧
    ¬ ¬ Epi (colimitIicSubposetMap (extBox (unitVec 2) (unitVec 2))
      ((coinduceExt R 2).obj (lowerQuadrantMod R)) ![⊥, ⊥]) ∧
    IsBirthPoint ((coinduceExt R 2).obj (lowerQuadrantMod R)) ![⊥, ⊥] := by
  have hMem : (![⊥, ⊥] : ExtIntGrid 2) ∈ extBox (unitVec 2) (unitVec 2) := by
    rw [extBox_unitVec_two_eq]; exact Or.inl rfl
  have hEpi := epi_colimitIicSubposetMap_of_mem hMem ((coinduceExt R 2).obj (lowerQuadrantMod R))
  exact ⟨hEpi, not_not.mpr hEpi, (isBirthPoint_coinduce_lowerQuadrantMod_iff R ![⊥, ⊥]).mpr rfl⟩

private theorem le_zero_of_le_one_of_ne_one {x : WithBot ℤ} (hle : x ≤ 1) (hne : x ≠ 1) :
    x ≤ ((0 : ℤ) : WithBot ℤ) := by
  cases x with
  | bot => exact bot_le
  | coe z =>
    have hz : z ≤ 1 := WithBot.coe_le_coe.mp hle
    have hz1 : z ≠ 1 := fun h ↦ hne (h ▸ rfl)
    exact WithBot.coe_le_coe.mpr (by omega)

/-- Over any nontrivial commutative ring $R$, the death points of the coinduced lower-quadrant
module on $\overline{\mathbb{Z}}^2$ are precisely $(1, -\infty)$ and $(-\infty, 1)$. -/
theorem isDeathPoint_coinduce_lowerQuadrantMod_iff (R : Type u) [CommRing R] [Nontrivial R]
    (c : ExtIntGrid 2) :
    IsDeathPoint ((coinduceExt R 2).obj (lowerQuadrantMod R)) c ↔ c = ![1, ⊥] ∨ c = ![⊥, 1] := by
  rw [isDeathPoint_iff_of_iso (coinduceLowerQuadrantModIso R) c]; dsimp only [extLowerQuadrantMod]
  rw [isDeathPoint_lowerSetMod_iff R lowerQuadrantExt_lower
    ⟨intToExtGrid 2 0, Set.mem_Iic.mpr le_rfl⟩ c]
  constructor
  · rintro ⟨hcNot, hMin⟩
    rcases not_le_extIntGrid_zero_cases hcNot with hle₁ | hle₂
    · left; by_contra hne
      exact not_one_bot_le_zero (hMin (lt_of_le_of_ne hle₁ (Ne.symm hne)))
    · right; by_contra hne
      exact not_bot_one_le_zero (hMin (lt_of_le_of_ne hle₂ (Ne.symm hne)))
  · rintro (rfl | rfl)
    · refine ⟨not_one_bot_le_zero, fun d hd i ↦ ?_⟩
      have hd1 : d 1 = ⊥ := le_bot_iff.mp (hd.le 1)
      fin_cases i
      · simpa using le_zero_of_le_one_of_ne_one (hd.le 0) fun h0 ↦
          hd.ne (funext fun j ↦ by fin_cases j <;> simp [h0, hd1])
      · simp [hd1]
    · refine ⟨not_bot_one_le_zero, fun d hd i ↦ ?_⟩
      have hd0 : d 0 = ⊥ := le_bot_iff.mp (hd.le 0)
      fin_cases i
      · simp [hd0]
      · simpa using le_zero_of_le_one_of_ne_one (hd.le 1) fun h1 ↦
          hd.ne (funext fun j ↦ by fin_cases j <;> simp [hd0, h1])

/-- Over any nontrivial commutative ring $R$, `lowerQuadrantMod R` is not $S$-determined on
$\mathbb{Z}^2$ for any finite subset $S \subseteq \mathbb{Z}^2$. -/
theorem not_exists_finite_isSDetermined_lowerQuadrantMod (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ ∃ S : Set (IntGrid 2), S.Finite ∧ IsSDetermined S (lowerQuadrantMod R) := by
  rintro ⟨S, hS, hDet⟩
  let N : ℕ := hS.toFinset.sum (fun s : IntGrid 2 ↦ (s 0).natAbs)
  let x₀ : ℤ := -(N : ℤ) - 1
  let c : IntGrid 2 := ![x₀, 0]
  have hcLE : c ≤ 0 := fun i ↦ by
    fin_cases i
    · change x₀ ≤ 0; omega
    · exact le_rfl
  have hcSupp : c ∈ modSupp (lowerQuadrantMod R) := by
    rw [mem_modSupp_iff, lowerQuadrantMod_obj_of_le R hcLE]; exact not_isZero_moduleCat_self R
  rcases mem_upset_iff.mp (((isSDetermined_iff S _).mp hDet).1 hcSupp) with ⟨s, hs, hsc⟩
  have hs0 : s 0 ≤ x₀ := hsc 0
  have hAbs : (s 0).natAbs ≤ N := Finset.single_le_sum (f := fun t : IntGrid 2 ↦ (t 0).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (hS.mem_toFinset.mpr hs)
  omega

/-- Over any nontrivial commutative ring $R$, `lowerQuadrantMod R` is not finitely presented as an
$R\mathbb{Z}^2$-module. -/
theorem not_isFinitelyPresentedMod_lowerQuadrantMod (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsFinitelyPresentedMod (lowerQuadrantMod R) :=
  fun hFP ↦ not_exists_finite_isSDetermined_lowerQuadrantMod R hFP.exists_finite_isSDetermined

end LowerQuadrantExample

/-! ### Antidiagonal half-plane module over a field (finite generation vs. finite presentation) -/

section HalfPlaneExample

/-- Underlying open antidiagonal half-plane $\{(x, y) \in \mathbb{Z}^2 \mid x + y < 0\}$. -/
@[expose] def halfPlaneSet : Set (IntGrid 2) := {c : IntGrid 2 | c 0 + c 1 < 0}

theorem halfPlaneSet_def : halfPlaneSet = {c : IntGrid 2 | c 0 + c 1 < 0} := rfl

@[simp, grind =] theorem mem_halfPlaneSet_iff {c : IntGrid 2} : c ∈ halfPlaneSet ↔ c 0 + c 1 < 0 :=
  Iff.rfl

/-- `halfPlaneSet` is downward-closed in $\mathbb{Z}^2$. -/
theorem halfPlaneSet_lower :
    ∀ ⦃x y : IntGrid 2⦄, x ≤ y → y ∈ halfPlaneSet → x ∈ halfPlaneSet := fun x y hxy hy ↦ by
  have h0 : x 0 ≤ y 0 := hxy 0
  have h1 : x 1 ≤ y 1 := hxy 1
  have hy' : y 0 + y 1 < 0 := hy
  change x 0 + x 1 < 0; omega

/-- Extended antidiagonal half-plane in $\overline{\mathbb{Z}}^2$. -/
@[expose] def extHalfPlaneSet : Set (ExtIntGrid 2) :=
  {c : ExtIntGrid 2 | c 0 = ⊥ ∨ c 1 = ⊥ ∨ ∃ x y : ℤ, c 0 = (x : WithBot ℤ) ∧
    c 1 = (y : WithBot ℤ) ∧ x + y < 0}

theorem extHalfPlaneSet_def : extHalfPlaneSet = {c : ExtIntGrid 2 | c 0 = ⊥ ∨ c 1 = ⊥ ∨
    ∃ x y : ℤ, c 0 = (x : WithBot ℤ) ∧ c 1 = (y : WithBot ℤ) ∧ x + y < 0} := rfl

@[simp, grind =] theorem mem_extHalfPlaneSet_iff {c : ExtIntGrid 2} : c ∈ extHalfPlaneSet ↔
    c 0 = ⊥ ∨ c 1 = ⊥ ∨ ∃ x y : ℤ, c 0 = (x : WithBot ℤ) ∧ c 1 = (y : WithBot ℤ) ∧ x + y < 0 :=
  Iff.rfl

/-- Equivalent characterization of `extHalfPlaneSet`. -/
theorem mem_extHalfPlaneSet_iff_not_exists_nonneg {c : ExtIntGrid 2} :
    c ∈ extHalfPlaneSet ↔
      ¬ ∃ x y : ℤ, c 0 = (x : WithBot ℤ) ∧ c 1 = (y : WithBot ℤ) ∧ 0 ≤ x + y := by
  rw [mem_extHalfPlaneSet_iff]
  cases h0 : c 0 with
  | bot => simp
  | coe x =>
    cases h1 : c 1 with
    | bot => simp
    | coe y =>
      simp only [WithBot.coe_ne_bot, WithBot.coe_inj, false_or]
      exact ⟨fun ⟨_, _, rfl, rfl, h⟩ ⟨_, _, rfl, rfl, h'⟩ ↦ by omega,
        fun h ↦ ⟨x, y, rfl, rfl, by by_contra h'; exact h ⟨x, y, rfl, rfl, by omega⟩⟩⟩

private theorem extHalfPlaneSet_lower :
    ∀ ⦃c₁ c₂ : ExtIntGrid 2⦄, c₁ ≤ c₂ → c₂ ∈ extHalfPlaneSet → c₁ ∈ extHalfPlaneSet := by
  intro c₁ c₂ hle hc₂; rw [mem_extHalfPlaneSet_iff_not_exists_nonneg] at hc₂ ⊢
  rintro ⟨x₁, y₁, hx₁, hy₁, hsum₁⟩
  have h0 : (x₁ : WithBot ℤ) ≤ c₂ 0 := hx₁ ▸ hle 0
  have h1 : (y₁ : WithBot ℤ) ≤ c₂ 1 := hy₁ ▸ hle 1
  cases hx₂ : c₂ 0 with
  | bot => rw [hx₂] at h0; exact (WithBot.bot_lt_coe x₁).not_ge h0
  | coe x₂ =>
    cases hy₂ : c₂ 1 with
    | bot => rw [hy₂] at h1; exact (WithBot.bot_lt_coe y₁).not_ge h1
    | coe y₂ =>
      have hxle : x₁ ≤ x₂ := WithBot.coe_le_coe.mp (hx₂ ▸ h0)
      have hyle : y₁ ≤ y₂ := WithBot.coe_le_coe.mp (hy₂ ▸ h1)
      exact hc₂ ⟨x₂, y₂, hx₂, hy₂, by omega⟩

/-- The antidiagonal half-plane $k\mathbb{Z}^2$-module over a field $k$. -/
noncomputable def halfPlaneMod (k : Type u) [Field k] : IntGrid 2 ⥤ ModuleCat.{u} k :=
  lowerSetMod k halfPlaneSet halfPlaneSet_lower

theorem halfPlaneMod_obj_of_lt (k : Type u) [Field k] {c : IntGrid 2} (hc : c 0 + c 1 < 0) :
    (halfPlaneMod k).obj c = ModuleCat.of k k := lowerSetObjVal_of_mem k hc

theorem isZero_halfPlaneMod_obj_of_not_lt (k : Type u) [Field k] {c : IntGrid 2}
    (hc : ¬ c 0 + c 1 < 0) : Limits.IsZero ((halfPlaneMod k).obj c) :=
  isZero_lowerSetObjVal_of_notMem k hc

/-- Explicit extended antidiagonal half-plane $k\overline{\mathbb{Z}}^2$-module. -/
noncomputable def extHalfPlaneMod (k : Type u) [Field k] : ExtIntGrid 2 ⥤ ModuleCat.{u} k :=
  lowerSetMod k extHalfPlaneSet extHalfPlaneSet_lower

/-- Explicit natural isomorphism identifying $\overline{\mathrm{halfPlaneMod}\, k}$ with
`extHalfPlaneMod k`. -/
noncomputable def coinduceHalfPlaneModIso (k : Type u) [Field k] :
    (coinduceExt k 2).obj (halfPlaneMod k) ≅ extHalfPlaneMod k :=
  coinduceLowerSetModIso k halfPlaneSet_lower extHalfPlaneSet_lower
    (fun d ↦ by simp [extHalfPlaneSet, halfPlaneSet])
    (fun c hc ↦ by
      cases h0 : c 0 with
      | bot =>
        cases h1 : c 1 with
        | bot => exact ⟨![-1, 0], fun i ↦ by fin_cases i <;> simp [h0, h1],
            by change (-1 : ℤ) + 0 < 0; omega⟩
        | coe y => exact ⟨![-y - 1, y], fun i ↦ by fin_cases i <;> simp [h0, h1],
            by change (-y - 1) + y < 0; omega⟩
      | coe x =>
        cases h1 : c 1 with
        | bot => exact ⟨![x, -x - 1], fun i ↦ by fin_cases i <;> simp [h0, h1],
            by change x + (-x - 1) < 0; omega⟩
        | coe y =>
          rw [mem_extHalfPlaneSet_iff, h0, h1] at hc
          simp only [WithBot.coe_ne_bot, WithBot.coe_inj, false_or] at hc
          rcases hc with ⟨_, _, rfl, rfl, hxy⟩
          exact ⟨![x, y], fun i ↦ by fin_cases i <;> simp [h0, h1], hxy⟩)

/-- Canonical epimorphism $k[\mathrm{Mor}_{\overline{\mathbb{Z}}^2}((-\infty, -\infty), -)] \to
\overline{\mathrm{halfPlaneMod}\, k}$. -/
noncomputable def halfPlaneCoinduceGenHom (k : Type u) [Field k] :
    freeMorMod k (![⊥, ⊥] : ExtIntGrid 2) ⟶ (coinduceExt k 2).obj (halfPlaneMod k) :=
  lowerSetGenHom k extHalfPlaneSet_lower (Or.inl rfl) ≫ (coinduceHalfPlaneModIso k).inv

/-- The generator morphism `halfPlaneCoinduceGenHom k` from $(-\infty, -\infty)$ is an
epimorphism. -/
instance instEpiHalfPlaneCoinduceGenHom (k : Type u) [Field k] :
    Epi (halfPlaneCoinduceGenHom k) :=
  epi_comp_iso_inv
    (epi_lowerSetGenHom k extHalfPlaneSet_lower (Or.inl rfl) (fun c _ ↦ bot_vec_le c))
    (coinduceHalfPlaneModIso k)

/-- Over any field $k$, $\overline{\mathrm{halfPlaneMod}\, k}$ is finitely generated. -/
theorem isFinitelyGeneratedMod_coinduce_halfPlaneMod (k : Type u) [Field k] :
    IsFinitelyGeneratedMod ((coinduceExt k 2).obj (halfPlaneMod k)) :=
  (isFinitelyGeneratedMod_freeMorMod (![⊥, ⊥] : ExtIntGrid 2)).of_epi (halfPlaneCoinduceGenHom k)

/-- Over any field $k$, $(-\infty, -\infty)$ is the unique birth point of
$\overline{\mathrm{halfPlaneMod}\, k}$. -/
theorem isBirthPoint_coinduce_halfPlaneMod_iff (k : Type u) [Field k] (c : ExtIntGrid 2) :
    IsBirthPoint ((coinduceExt k 2).obj (halfPlaneMod k)) c ↔ c = ![⊥, ⊥] := by
  rw [isBirthPoint_iff_of_iso (coinduceHalfPlaneModIso k) c]; dsimp only [extHalfPlaneMod]
  exact (isBirthPoint_lowerSetMod_iff k extHalfPlaneSet_lower ⟨⊥, Or.inl rfl⟩ c).trans
    ⟨fun h ↦ h.trans bot_extIntGrid_two_eq, fun h ↦ h.trans bot_extIntGrid_two_eq.symm⟩

/-- Over any field $k$, `halfPlaneMod k` is not finitely determined on $\mathbb{Z}^2$. -/
theorem not_isFinitelyDetermined_halfPlaneMod (k : Type u) [Field k] :
    ¬ IsFinitelyDetermined (halfPlaneMod k) := by
  rintro ⟨_, a, b, hab, hEnc⟩
  let x : ℤ := b 0 + 1
  let c₁ : IntGrid 2 := ![x, -x - 1]
  let c₂ : IntGrid 2 := ![x + 1, -x - 1]
  have hπEq : convexProjVal a b c₁ = convexProjVal a b c₂ := by
    ext i; rw [convexProjVal_apply, convexProjVal_apply]; fin_cases i
    · change max (a 0) (min x (b 0)) = max (a 0) (min (x + 1) (b 0))
      rw [min_eq_right (by omega), min_eq_right (by omega)]
    · rfl
  rcases nonempty_obj_iso_convexProjVal_of_isEncodedBy hEnc c₁ with ⟨e₁⟩
  rcases nonempty_obj_iso_convexProjVal_of_isEncodedBy hEnc c₂ with ⟨e₂⟩
  have hZ₂ : Limits.IsZero ((halfPlaneMod k).obj c₂) :=
    isZero_halfPlaneMod_obj_of_not_lt k (by change ¬ (x + 1) + (-x - 1) < 0; omega)
  have hZ₁ : Limits.IsZero ((halfPlaneMod k).obj c₁) :=
    hZ₂.of_iso (e₁ ≪≫ eqToIso (congrArg (halfPlaneMod k).obj hπEq) ≪≫ e₂.symm)
  have hc₁Lt : c₁ 0 + c₁ 1 < 0 := by change x + (-x - 1) < 0; omega
  exact not_isZero_moduleCat_self k (hZ₁.of_iso (eqToIso (halfPlaneMod_obj_of_lt k hc₁Lt)).symm)

/-- Over any field $k$, $\overline{\mathrm{halfPlaneMod}\, k}$ is not finitely presented. -/
theorem not_isFinitelyPresentedMod_coinduce_halfPlaneMod (k : Type u) [Field k] :
    ¬ IsFinitelyPresentedMod ((coinduceExt k 2).obj (halfPlaneMod k)) :=
  mt (isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt_unconditional
    (halfPlaneMod k)).mpr (not_isFinitelyDetermined_halfPlaneMod k)

/-- Exact death-point classification for $\overline{\mathrm{halfPlaneMod}\, k}$: $c \in
\overline{\mathbb{Z}}^2$ is a death point if and only if $c = (m, -m)$ for some $m \in
\mathbb{Z}$. -/
theorem isDeathPoint_coinduce_halfPlaneMod_iff (k : Type u) [Field k] (c : ExtIntGrid 2) :
    IsDeathPoint ((coinduceExt k 2).obj (halfPlaneMod k)) c ↔
      ∃ m : ℤ, c = ![(m : WithBot ℤ), ((-m : ℤ) : WithBot ℤ)] := by
  rw [isDeathPoint_iff_of_iso (coinduceHalfPlaneModIso k) c]; dsimp only [extHalfPlaneMod]
  rw [isDeathPoint_lowerSetMod_iff k extHalfPlaneSet_lower ⟨⊥, Or.inl rfl⟩ c]
  constructor
  · rintro ⟨hcNot, hMin⟩
    rw [mem_extHalfPlaneSet_iff_not_exists_nonneg, not_not] at hcNot
    rcases hcNot with ⟨x, y, hx, hy, hsum⟩
    have hcEq : c = ![(x : WithBot ℤ), (y : WithBot ℤ)] :=
      funext fun i ↦ by fin_cases i <;> simp [hx, hy]
    by_cases hgt : 0 < x + y
    · exfalso
      let d : ExtIntGrid 2 := ![((x - 1 : ℤ) : WithBot ℤ), (y : WithBot ℤ)]
      have hdc : d < c := by
        rw [hcEq]; refine lt_of_le_of_ne (fun i ↦ ?_) (fun hEq ↦ ?_)
        · fin_cases i
          · exact WithBot.coe_le_coe.mpr (by omega)
          · exact le_rfl
        · have h0' : x - 1 = x := WithBot.coe_injective (congr_fun hEq 0); omega
      exact (mem_extHalfPlaneSet_iff_not_exists_nonneg.mp (hMin hdc)) ⟨x - 1, y, rfl, rfl, by omega⟩
    · have hyEq : y = -x := by omega
      exact ⟨x, by rw [hcEq, hyEq]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨?_, fun d hd ↦ ?_⟩
    · rw [mem_extHalfPlaneSet_iff_not_exists_nonneg, not_not]; exact ⟨m, -m, rfl, rfl, by omega⟩
    · rw [mem_extHalfPlaneSet_iff]
      cases h0 : d 0 with
      | bot => exact Or.inl rfl
      | coe x =>
        cases h1 : d 1 with
        | bot => exact Or.inr (Or.inl rfl)
        | coe y =>
          right; right
          have hx : x ≤ m := WithBot.coe_le_coe.mp (h0 ▸ hd.le 0)
          have hy : y ≤ -m := WithBot.coe_le_coe.mp (h1 ▸ hd.le 1)
          have hne : ¬ (x = m ∧ y = -m) := fun ⟨hxm, hym⟩ ↦ hd.ne <| funext fun i ↦ by
            fin_cases i <;> simp [h0, h1, hxm, hym]
          exact ⟨x, y, rfl, rfl, by omega⟩

/-- Every antidiagonal point $(m, -m) \in \overline{\mathbb{Z}}^2$ ($m \in \mathbb{Z}$) is a death
point of $\overline{\mathrm{halfPlaneMod}\, k}$. -/
theorem isDeathPoint_coinduce_halfPlaneMod_antidiag (k : Type u) [Field k] (m : ℤ) :
    IsDeathPoint ((coinduceExt k 2).obj (halfPlaneMod k))
      ![(m : WithBot ℤ), ((-m : ℤ) : WithBot ℤ)] :=
  (isDeathPoint_coinduce_halfPlaneMod_iff k _).mpr ⟨m, rfl⟩

/-- Over any field $k$, $\overline{\mathrm{halfPlaneMod}\, k}$ is finitely generated but not
finitely presented over $k\overline{\mathbb{Z}}^2$. -/
theorem finitelyGenerated_not_finitelyPresented_coinduce_halfPlaneMod (k : Type u) [Field k] :
    IsFinitelyGeneratedMod ((coinduceExt k 2).obj (halfPlaneMod k)) ∧
      ¬ IsFinitelyPresentedMod ((coinduceExt k 2).obj (halfPlaneMod k)) :=
  ⟨isFinitelyGeneratedMod_coinduce_halfPlaneMod k,
    not_isFinitelyPresentedMod_coinduce_halfPlaneMod k⟩

end HalfPlaneExample

/-! ### Comprehensive joint intended-domain non-vacuity over $\mathbb{Z}$ -/

section NonVacuity

/-- Concrete non-degenerate two-parameter witness over $\mathbb{Z}$ (`M := lowerQuadrantMod ℤ`,
`L := extBox (unitVec 2) (unitVec 2)`) simultaneously instantiating pointwise finite presentation,
finite determinacy, absence of any finite determining set or finite presentation on $\mathbb{Z}^2$,
and $L$-determinacy, $M$-admissibility, $\alpha_L$-encoding, finite presentation, and exact
infinitary birth/death classification on $\overline{\mathbb{Z}}^2$. -/
theorem joint_intended_domain_nonvacuity :
    let M : IntGrid 2 ⥤ ModuleCat.{0} ℤ := lowerQuadrantMod ℤ
    let L : Set (ExtIntGrid 2) := extBox (unitVec 2) (unitVec 2)
    let hL : L.Finite := extBox_finite (unitVec 2) (unitVec 2)
    let hJoin : IsJoinSublattice L := isJoinSublattice_extBox
    ¬ Limits.IsZero M ∧ IsPointwiseFinitelyPresented M ∧ IsFinitelyDetermined M ∧
      (¬ ∃ S : Set (IntGrid 2), S.Finite ∧ IsSDetermined S M) ∧ ¬ IsFinitelyPresentedMod M ∧
      L = {![⊥, ⊥], ![1, ⊥], ![⊥, 1], ![1, 1]} ∧ L.Finite ∧ IsJoinSublattice L ∧
      IsSDetermined L ((coinduceExt ℤ 2).obj M) ∧ IsAdmissible M L hL hJoin ∧
      IsEncodedBy (alphaFunctor L hL) ((coinduceExt ℤ 2).obj M) ∧
      IsFinitelyPresentedMod ((coinduceExt ℤ 2).obj M) ∧
      (∀ c : ExtIntGrid 2, IsBirthPoint ((coinduceExt ℤ 2).obj M) c ↔ c = ![⊥, ⊥]) ∧
      (∀ c : ExtIntGrid 2,
        IsDeathPoint ((coinduceExt ℤ 2).obj M) c ↔ c = ![1, ⊥] ∨ c = ![⊥, 1]) := by
  dsimp only
  let M : IntGrid 2 ⥤ ModuleCat.{0} ℤ := lowerQuadrantMod ℤ
  let L : Set (ExtIntGrid 2) := extBox (unitVec 2) (unitVec 2)
  have hL : L.Finite := extBox_finite (unitVec 2) (unitVec 2)
  have hJoin : IsJoinSublattice L := isJoinSublattice_extBox
  have hDet : IsSDetermined L ((coinduceExt ℤ 2).obj M) := isSDetermined_coinduce_lowerQuadrantMod ℤ
  have hNotZero : ¬ Limits.IsZero M := fun hZM ↦ by
    have hId0 : 𝟙 (M.obj 0) = 0 := congr_app ((Limits.IsZero.iff_id_eq_zero M).mp hZM) 0
    have hZ0 : Limits.IsZero (M.obj 0) := (Limits.IsZero.iff_id_eq_zero _).mpr hId0
    exact not_isZero_moduleCat_self ℤ
      (hZ0.of_iso (eqToIso (lowerQuadrantMod_obj_of_le ℤ le_rfl)).symm)
  exact ⟨hNotZero, isPointwiseFinitelyPresented_lowerQuadrantMod ℤ,
    isFinitelyDetermined_lowerQuadrantMod ℤ, not_exists_finite_isSDetermined_lowerQuadrantMod ℤ,
    not_isFinitelyPresentedMod_lowerQuadrantMod ℤ, extBox_unitVec_two_eq, hL, hJoin, hDet,
    hDet.isAdmissible hL hJoin, hDet.isEncodedBy_alphaFunctor hL,
    isFinitelyPresentedMod_coinduce_lowerQuadrantMod ℤ,
    isBirthPoint_coinduce_lowerQuadrantMod_iff ℤ, isDeathPoint_coinduce_lowerQuadrantMod_iff ℤ⟩

end NonVacuity

end Papers.arxiv_2301_08538
