module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "Classical Mereology is
   Axiomatizable Using Primitive Fusion in Two Sorted Logic", arXiv:2312.15381,
   https://arxiv.org/abs/2312.15381. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15381.FusionToPart
public import Papers.arxiv_2312_15381.PartToFusion
public import PaperLib.Order.Frame.Point

import Mathlib.Tactic.FinCases

/-!
# Definitional Equivalence of $\mathsf{GEM}^{\mathsf{pl}}_F$ and $\mathsf{GEM}^{\mathsf{pl}}_P$

This module combines `FusionToPart` and `PartToFusion` to establish the main theorem of Marcin
Łyczak, *Classical Mereology is Axiomatizable Using Primitive Fusion in Two-Sorted Logic*
(`arXiv:2312.15381`, Theorem 3):

1. **Definitional equivalence (Main Theorem)**:
   - Model-class equality (`Papers.arxiv_2312_15381.models_gemFDefTheory_iff_models_gemPDefTheory`):
     an arbitrary two-sorted `mereologyLang`-structure `M` models
     $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ if and only if `M` models
     $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$.
   - Semantic equivalence
     (`Papers.arxiv_2312_15381.gemFDefTheory_semanticallyEquivalent_gemPDefTheory`):
     `gemFDefTheory.SemanticallyEquivalent gemPDefTheory`.
   - Deductive-closure / consequence-set equality
     (`Papers.arxiv_2312_15381.consequenceSet_gemFDefTheory_eq_gemPDefTheory`):
     $\{\varphi \mid \mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing} \models \varphi\} =
      \{\varphi \mid \mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP} \models \varphi\}$.
   - Unique definitional expansion in both directions
     (`Papers.arxiv_2312_15381.unique_expansion_of_models_gemFDefTheory`,
     `Papers.arxiv_2312_15381.unique_relations_of_models_gemPDefTheory`): the defined symbols
     ($P, O, PP, \mathrm{Mub}$ in `gemFDefTheory`, and $F, O, PP, \mathrm{Mub}, \mathsf{U}$ in
     `gemPDefTheory`) are uniquely determined by the primitive symbols on every model.
2. **Canonical intended-domain models (atomicity neutrality & non-vacuity)**:
   - For every complete Boolean algebra `B` (`[CompleteBooleanAlgebra B]`), the type of nonzero
     elements `{ b : B // b ≠ ⊥ }` paired with its full powerset `Set { b : B // b ≠ ⊥ }` carries
     a canonical `mereologyLang`-structure `completeBooleanAlgebraStructure B` modeling both
     `gemFDefTheory` and `gemPDefTheory`
     (`Papers.arxiv_2312_15381.models_gemFDefTheory_completeBooleanAlgebra`,
     `Papers.arxiv_2312_15381.models_gemPDefTheory_completeBooleanAlgebra`).
   - **Atomic intended model**: taking `B = Set (Fin 3)` (the $8$-element Boolean algebra, giving
     a $7$-element atomic mereology) exhibits a nontrivial atomic model of both theories
     (`Papers.arxiv_2312_15381.exists_atomic_model_gemFDefTheory`).
   - **Atomless intended model**: taking `B = TopologicalSpace.Opens.regularOpensSublocale ℚ`
     (the complete atomless Boolean algebra of regular open subsets of $\mathbb{Q}$) exhibits a
     nontrivial atomless model of both theories
     (`Papers.arxiv_2312_15381.exists_atomless_model_gemFDefTheory`), confirming formally the
     abstract's statement that classical mereology is neutral regarding the existence of atoms.
   - **Printed typo refutation witness (`\label{defsum}`)**: a refutation on the canonical
     $7$-element mereology showing that the literally printed first conjunct
     $\forall_{y \prec zz}(P z x)$ of `\label{defsum}` (with an unbound $z$ in place of $y$) fails
     to agree with the intended fusion relation
     (`Papers.arxiv_2312_15381.literal_defsum_typo_refutation`); see
     `README.md#formalization-notes`.

## Main declarations

- `models_gemFDefTheory_iff_models_gemPDefTheory`: model-class equivalence of
  $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ and $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$.
- `Papers.arxiv_2312_15381.gemFDefTheory_semanticallyEquivalent_gemPDefTheory`: semantic
  equivalence theorem.
- `Papers.arxiv_2312_15381.consequenceSet`,
  `Papers.arxiv_2312_15381.consequenceSet_gemFDefTheory_eq_gemPDefTheory`: equality of the sets of
  logical consequences (Main Theorem 3).
- `Papers.arxiv_2312_15381.completeBooleanAlgebraCarrier`,
  `Papers.arxiv_2312_15381.completeBooleanAlgebraStructure`,
  `Papers.arxiv_2312_15381.models_gemPDefTheory_completeBooleanAlgebra`,
  `Papers.arxiv_2312_15381.models_gemFDefTheory_completeBooleanAlgebra`: canonical complete Boolean
  algebra models of classical mereology.
- `Papers.arxiv_2312_15381.IsMereologicalAtom`,
  `Papers.arxiv_2312_15381.exists_atomic_model_gemFDefTheory`,
  `Papers.arxiv_2312_15381.exists_atomless_model_gemFDefTheory`: atomic and atomless
  intended-domain models.
- `Papers.arxiv_2312_15381.literal_defsum_typo_refutation`: counterexample for the
  `\label{defsum}` bound-variable typo in `main.tex`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 3 (unlabelled main theorem, lines 279–281):
  $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing} = \mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$:
  `Papers.arxiv_2312_15381.models_gemFDefTheory_iff_models_gemPDefTheory`,
  `Papers.arxiv_2312_15381.gemFDefTheory_semanticallyEquivalent_gemPDefTheory`,
  `Papers.arxiv_2312_15381.consequenceSet_gemFDefTheory_eq_gemPDefTheory`.
- Abstract (lines 52–54): neutrality regarding the existence of atoms:
  `Papers.arxiv_2312_15381.exists_atomic_model_gemFDefTheory`,
  `Papers.arxiv_2312_15381.exists_atomless_model_gemFDefTheory`.
-/

@[expose] public section

namespace Papers.arxiv_2312_15381

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. Main Theorem: Definitional Equivalence -/

/-- Main Theorem 3 (model-class equivalence): an arbitrary two-sorted `mereologyLang`-structure
`M` models $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ if and only if it models
$\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$. -/
theorem models_gemFDefTheory_iff_models_gemPDefTheory
    (M : MereologySort → Type*) [mereologyLang.MSStructure M] :
    M ⊨ gemFDefTheory ↔ M ⊨ gemPDefTheory :=
  ⟨models_gemPDefTheory_of_models_gemFDefTheory, models_gemFDefTheory_of_models_gemPDefTheory⟩

/-- Main Theorem 3 (`SemanticallyEquivalent` form):
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ and $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$
are semantically equivalent multi-sorted theories in `mereologyLang`. -/
theorem gemFDefTheory_semanticallyEquivalent_gemPDefTheory :
    gemFDefTheory.SemanticallyEquivalent gemPDefTheory :=
  fun M _ ↦ models_gemFDefTheory_iff_models_gemPDefTheory M

/-- Set of all `mereologyLang`-sentences semantically entailed by a multi-sorted theory `T`. -/
def consequenceSet (T : mereologyLang.MSTheory) : mereologyLang.MSTheory :=
  { φ : mereologyLang.MSSentence | T ⊨ᵇ φ }

/-- Definitional unfolding of `consequenceSet`. -/
lemma consequenceSet_def (T : mereologyLang.MSTheory) :
    consequenceSet T = { φ : mereologyLang.MSSentence | T ⊨ᵇ φ } := rfl

/-- Membership characterization of `consequenceSet`. -/
@[simp, grind =] lemma mem_consequenceSet_iff {T : mereologyLang.MSTheory}
    {φ : mereologyLang.MSSentence} :
    φ ∈ consequenceSet T ↔ T ⊨ᵇ φ := Iff.rfl

/-- Main Theorem 3 (consequence-set equality):
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing} = \mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$
as sets of valid theorems in two-sorted logic. -/
theorem consequenceSet_gemFDefTheory_eq_gemPDefTheory :
    consequenceSet gemFDefTheory = consequenceSet gemPDefTheory := by
  ext φ
  rw [mem_consequenceSet_iff, mem_consequenceSet_iff]
  exact ⟨fun h M _ hM v xs ↦ h M (models_gemFDefTheory_of_models_gemPDefTheory hM) v xs,
    fun h M _ hM v xs ↦ h M (models_gemPDefTheory_of_models_gemFDefTheory hM) v xs⟩

/-- Uniqueness of the defined relations (`P`, `O`, `PP`, `Mub`) in any model of `gemFDefTheory`:
two `mereologyLang`-structures on the same carrier `M` modeling `gemFDefTheory` that agree on
`fusionLang` primitives (`≺`, `I`, `∪`, `∩`, `U`, `F`) agree on the full language. -/
theorem unique_expansion_of_models_gemFDefTheory {M : MereologySort → Type*}
    (inst₁ inst₂ : mereologyLang.MSStructure M)
    (h₁ : @MSTheory.Models _ mereologyLang M inst₁ gemFDefTheory)
    (h₂ : @MSTheory.Models _ mereologyLang M inst₂ gemFDefTheory)
    (hfun : ∀ {n σ s} (f : MereologyFunc n σ s) (x : ∀ i, M (σ i)),
      inst₁.funMap f x = inst₂.funMap f x)
    (hmem : ∀ (x : M .ind) (zz : M .plur),
      @relIsOneOf M inst₁ x zz ↔ @relIsOneOf M inst₂ x zz)
    (hfus : ∀ (zz : M .plur) (x : M .ind),
      @relFusion M inst₁ zz x ↔ @relFusion M inst₂ zz x) :
    inst₁ = inst₂ := by
  have hpart : ∀ x y : M .ind, @relPart M inst₁ x y ↔ @relPart M inst₂ x y := by
    intro x y
    have hp₁ := (@realize_defPartFromFusion_iff M inst₁).mp
      (h₁ defPartFromFusion (by simp)) x y
    have hp₂ := (@realize_defPartFromFusion_iff M inst₂).mp
      (h₂ defPartFromFusion (by simp)) x y
    rw [hp₁, hp₂]
    exact exists_congr fun zz ↦ and_congr (hfus zz y) (hmem x zz)
  have hoverlap : ∀ x y : M .ind, @relOverlap M inst₁ x y ↔ @relOverlap M inst₂ x y := by
    intro x y
    have ho₁ := (@realize_defOverlap_iff M inst₁).mp
      (h₁ defOverlap (by simp)) x y
    have ho₂ := (@realize_defOverlap_iff M inst₂).mp
      (h₂ defOverlap (by simp)) x y
    rw [ho₁, ho₂]
    exact exists_congr fun z ↦ and_congr (hpart z x) (hpart z y)
  have hpp : ∀ x y : M .ind, @relProperPart M inst₁ x y ↔ @relProperPart M inst₂ x y := by
    intro x y
    have hpp₁ := (@realize_defPPFromPart_iff M inst₁).mp
      (h₁ defPPFromPart (by simp)) x y
    have hpp₂ := (@realize_defPPFromPart_iff M inst₂).mp
      (h₂ defPPFromPart (by simp)) x y
    rw [hpp₁, hpp₂]
    exact and_congr (hpart x y) Iff.rfl
  have hmub : ∀ (zz : M .plur) (x : M .ind), @relMub M inst₁ zz x ↔ @relMub M inst₂ zz x := by
    intro zz x
    have hm₁ := (@realize_defMub_iff M inst₁).mp (h₁ defMub (by simp)) zz x
    have hm₂ := (@realize_defMub_iff M inst₂).mp (h₂ defMub (by simp)) zz x
    rw [hm₁, hm₂]
    exact and_congr (exists_congr fun y ↦ hmem y zz)
      (and_congr (forall_congr' fun y ↦ imp_congr (hmem y zz) (hpart y x))
        (forall_congr' fun y ↦ imp_congr (forall_congr' fun v ↦ imp_congr (hmem v zz) (hpart v y))
          (hpart x y)))
  cases inst₁ with
  | mk fm₁ rm₁ =>
    cases inst₂ with
    | mk fm₂ rm₂ =>
      congr 1
      · funext n σ s f x; exact hfun f x
      · funext n σ r
        ext t
        cases r with
        | isOneOf =>
          have ht : t = tup2 (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) := by
            funext i; fin_cases i <;> rfl
          rw [ht]; exact hmem _ _
        | fusion =>
          have ht : t = tup2 (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) := by
            funext i; fin_cases i <;> rfl
          rw [ht]; exact hfus _ _
        | part =>
          have ht : t = tup2 (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) := by
            funext i; fin_cases i <;> rfl
          rw [ht]; exact hpart _ _
        | properPart =>
          have ht : t = tup2 (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) := by
            funext i; fin_cases i <;> rfl
          rw [ht]; exact hpp _ _
        | overlap =>
          have ht : t = tup2 (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) := by
            funext i; fin_cases i <;> rfl
          rw [ht]; exact hoverlap _ _
        | mub =>
          have ht : t = tup2 (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) := by
            funext i; fin_cases i <;> rfl
          rw [ht]; exact hmub _ _

/-- Uniqueness of the defined relations (`F`, `O`, `PP`, `Mub`) and coextensional uniqueness of
`U` in any model of `gemPDefTheory`: if two models agree on `≺` and `P`, they agree on `F`, `O`,
`PP`, `Mub`, and have coextensional `U`. -/
theorem unique_relations_of_models_gemPDefTheory {M : MereologySort → Type*}
    (inst₁ inst₂ : mereologyLang.MSStructure M)
    (h₁ : @MSTheory.Models _ mereologyLang M inst₁ gemPDefTheory)
    (h₂ : @MSTheory.Models _ mereologyLang M inst₂ gemPDefTheory)
    (hmem : ∀ (x : M .ind) (zz : M .plur),
      @relIsOneOf M inst₁ x zz ↔ @relIsOneOf M inst₂ x zz)
    (hpart : ∀ x y : M .ind, @relPart M inst₁ x y ↔ @relPart M inst₂ x y) :
    (∀ (zz : M .plur) (x : M .ind), @relFusion M inst₁ zz x ↔ @relFusion M inst₂ zz x) ∧
    (∀ x y : M .ind, @relOverlap M inst₁ x y ↔ @relOverlap M inst₂ x y) ∧
    (∀ x y : M .ind, @relProperPart M inst₁ x y ↔ @relProperPart M inst₂ x y) ∧
    (∀ (zz : M .plur) (x : M .ind), @relMub M inst₁ zz x ↔ @relMub M inst₂ zz x) ∧
    (∀ (zz : M .plur) (x : M .ind),
      @relIsOneOf M inst₁ x (@funComp M inst₁ zz) ↔
        @relIsOneOf M inst₂ x (@funComp M inst₂ zz)) := by
  have hoverlap : ∀ x y : M .ind, @relOverlap M inst₁ x y ↔ @relOverlap M inst₂ x y := by
    intro x y
    have ho₁ := (@realize_defOverlap_iff M inst₁).mp
      (h₁ defOverlap (by simp)) x y
    have ho₂ := (@realize_defOverlap_iff M inst₂).mp
      (h₂ defOverlap (by simp)) x y
    rw [ho₁, ho₂]
    exact exists_congr fun z ↦ and_congr (hpart z x) (hpart z y)
  have hfus : ∀ (zz : M .plur) (x : M .ind),
      @relFusion M inst₁ zz x ↔ @relFusion M inst₂ zz x := by
    intro zz x
    have hf₁ := (@realize_defFusionFromPart_iff M inst₁).mp
      (h₁ defFusionFromPart (by simp)) zz x
    have hf₂ := (@realize_defFusionFromPart_iff M inst₂).mp
      (h₂ defFusionFromPart (by simp)) zz x
    rw [hf₁, hf₂]
    exact and_congr (forall_congr' fun y ↦ imp_congr (hmem y zz) (hpart y x))
      (forall_congr' fun y ↦ imp_congr (hpart y x)
        (exists_congr fun v ↦ and_congr (hmem v zz) (hoverlap v y)))
  have hpp : ∀ x y : M .ind, @relProperPart M inst₁ x y ↔ @relProperPart M inst₂ x y := by
    intro x y
    have hpp₁ := (@realize_defPPFromPart_iff M inst₁).mp
      (h₁ defPPFromPart (by simp)) x y
    have hpp₂ := (@realize_defPPFromPart_iff M inst₂).mp
      (h₂ defPPFromPart (by simp)) x y
    rw [hpp₁, hpp₂]
    exact and_congr (hpart x y) Iff.rfl
  have hmub : ∀ (zz : M .plur) (x : M .ind), @relMub M inst₁ zz x ↔ @relMub M inst₂ zz x := by
    intro zz x
    have hm₁ := (@realize_defMub_iff M inst₁).mp
      (h₁ defMub (by simp)) zz x
    have hm₂ := (@realize_defMub_iff M inst₂).mp
      (h₂ defMub (by simp)) zz x
    rw [hm₁, hm₂]
    exact and_congr (exists_congr fun y ↦ hmem y zz)
      (and_congr (forall_congr' fun y ↦ imp_congr (hmem y zz) (hpart y x))
        (forall_congr' fun y ↦ imp_congr (forall_congr' fun v ↦ imp_congr (hmem v zz) (hpart v y))
          (hpart x y)))
  have hcomp : ∀ (zz : M .plur) (x : M .ind),
      @relIsOneOf M inst₁ x (@funComp M inst₁ zz) ↔
        @relIsOneOf M inst₂ x (@funComp M inst₂ zz) := by
    intro zz x
    have hc₁ := (@realize_defCompPart_iff M inst₁).mp
      (h₁ defCompPart (by simp)) zz x
    have hc₂ := (@realize_defCompPart_iff M inst₂).mp
      (h₂ defCompPart (by simp)) zz x
    rw [hc₁, hc₂]
    exact exists_congr fun y ↦ and_congr (hmem y zz) (hpart x y)
  exact ⟨hfus, hoverlap, hpp, hmub, hcomp⟩

/-! ### 2. Canonical Models on Complete Boolean Algebras (Atomic and Atomless) -/

section CanonicalModels

/-- Nonzero elements of a complete Boolean algebra `B`, forming the individual sort of the
canonical Tarski mereology $B \setminus \{\bot\}$. -/
abbrev NonzeroElem (B : Type*) [CompleteBooleanAlgebra B] : Type _ :=
  { b : B // b ≠ ⊥ }

/-- Two-sorted carrier associated to a complete Boolean algebra `B`: individuals are nonzero
elements `NonzeroElem B`, and pluralities are arbitrary subsets `Set (NonzeroElem B)`. -/
abbrev completeBooleanAlgebraCarrier (B : Type*) [CompleteBooleanAlgebra B] :
    MereologySort → Type _
  | .ind => NonzeroElem B
  | .plur => Set (NonzeroElem B)

/-- Function symbol interpretations for the canonical complete Boolean algebra model. -/
def cbaFunMap (B : Type*) [CompleteBooleanAlgebra B] :
    ∀ {n : ℕ} {σ : Fin n → MereologySort} {s : MereologySort},
      MereologyFunc n σ s → (∀ i, completeBooleanAlgebraCarrier B (σ i)) →
        completeBooleanAlgebraCarrier B s
  | _, _, _, .sing, t =>
    let x : NonzeroElem B := t ⟨0, by decide⟩
    ({x} : Set (NonzeroElem B))
  | _, _, _, .union, t =>
    let yy : Set (NonzeroElem B) := t ⟨0, by decide⟩
    let zz : Set (NonzeroElem B) := t ⟨1, by decide⟩
    yy ∪ zz
  | _, _, _, .inter, t =>
    let yy : Set (NonzeroElem B) := t ⟨0, by decide⟩
    let zz : Set (NonzeroElem B) := t ⟨1, by decide⟩
    yy ∩ zz
  | _, _, _, .comp, t =>
    let zz : Set (NonzeroElem B) := t ⟨0, by decide⟩
    { x : NonzeroElem B | ∃ y ∈ zz, x.1 ≤ y.1 }

/-- Relation symbol interpretations for the canonical complete Boolean algebra model. -/
noncomputable def cbaRelMap (B : Type*) [CompleteBooleanAlgebra B] :
    ∀ {n : ℕ} {σ : Fin n → MereologySort},
      MereologyRel n σ → Set (∀ i, completeBooleanAlgebraCarrier B (σ i))
  | _, _, .isOneOf =>
    { t | let x : NonzeroElem B := t ⟨0, by decide⟩
          let zz : Set (NonzeroElem B) := t ⟨1, by decide⟩
          x ∈ zz }
  | _, _, .fusion =>
    { t | let zz : Set (NonzeroElem B) := t ⟨0, by decide⟩
          let x : NonzeroElem B := t ⟨1, by decide⟩
          zz.Nonempty ∧ x.1 = ⨆ y ∈ zz, y.1 }
  | _, _, .part =>
    { t | let x : NonzeroElem B := t ⟨0, by decide⟩
          let y : NonzeroElem B := t ⟨1, by decide⟩
          x.1 ≤ y.1 }
  | _, _, .properPart =>
    { t | let x : NonzeroElem B := t ⟨0, by decide⟩
          let y : NonzeroElem B := t ⟨1, by decide⟩
          x.1 ≤ y.1 ∧ x ≠ y }
  | _, _, .overlap =>
    { t | let x : NonzeroElem B := t ⟨0, by decide⟩
          let y : NonzeroElem B := t ⟨1, by decide⟩
          x.1 ⊓ y.1 ≠ ⊥ }
  | _, _, .mub =>
    { t | let zz : Set (NonzeroElem B) := t ⟨0, by decide⟩
          let x : NonzeroElem B := t ⟨1, by decide⟩
          zz.Nonempty ∧ x.1 = ⨆ y ∈ zz, y.1 }

/-- Canonical `mereologyLang`-structure on `completeBooleanAlgebraCarrier B`:
- $x \prec zz \iff x \in zz$,
- $\mathsf{I} y = \{y\}$, $yy \cup zz$ and $yy \cap zz$ are set union and intersection,
- $\mathsf{U} zz = \{x \mid \exists y \in zz, x \le y\}$,
- $P x y \iff x \le y$, $PP x y \iff x < y$, $O x y \iff x \sqcap y \ne \bot$,
- $F_{zz} x \iff \mathrm{Mub}_{zz} x \iff zz.\mathrm{Nonempty} \land x = \bigsqcup_{y \in zz} y$. -/
@[instance_reducible]
noncomputable def completeBooleanAlgebraStructure (B : Type*) [CompleteBooleanAlgebra B] :
    mereologyLang.MSStructure (completeBooleanAlgebraCarrier B) where
  funMap := cbaFunMap B
  relMap := cbaRelMap B

/-- Helper lemma: in `completeBooleanAlgebraStructure B`, `relIsOneOf` is set membership. -/
@[simp] lemma cba_relIsOneOf_iff {B : Type*} [CompleteBooleanAlgebra B]
    (x : NonzeroElem B) (zz : Set (NonzeroElem B)) :
    @relIsOneOf (completeBooleanAlgebraCarrier B) (completeBooleanAlgebraStructure B) x zz ↔
      x ∈ zz := Iff.rfl

/-- Helper lemma: in `completeBooleanAlgebraStructure B`, `relPart` is the Boolean order `≤`. -/
@[simp] lemma cba_relPart_iff {B : Type*} [CompleteBooleanAlgebra B]
    (x y : NonzeroElem B) :
    @relPart (completeBooleanAlgebraCarrier B) (completeBooleanAlgebraStructure B) x y ↔
      x.1 ≤ y.1 := Iff.rfl

/-- Helper lemma: in `completeBooleanAlgebraStructure B`, `relOverlap` is `x ⊓ y ≠ ⊥`. -/
@[simp] lemma cba_relOverlap_iff {B : Type*} [CompleteBooleanAlgebra B]
    (x y : NonzeroElem B) :
    @relOverlap (completeBooleanAlgebraCarrier B) (completeBooleanAlgebraStructure B) x y ↔
      x.1 ⊓ y.1 ≠ ⊥ := Iff.rfl

/-- Helper lemma: in `completeBooleanAlgebraStructure B`, `relFusion` is nonempty supremum. -/
@[simp] lemma cba_relFusion_iff {B : Type*} [CompleteBooleanAlgebra B]
    (zz : Set (NonzeroElem B)) (x : NonzeroElem B) :
    @relFusion (completeBooleanAlgebraCarrier B) (completeBooleanAlgebraStructure B) zz x ↔
      zz.Nonempty ∧ x.1 = ⨆ y ∈ zz, y.1 := Iff.rfl

/-- Every complete Boolean algebra `B` yields a genuine two-sorted model of
$\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$ (`gemPDefTheory`). -/
theorem models_gemPDefTheory_completeBooleanAlgebra (B : Type*) [CompleteBooleanAlgebra B] :
    @MSTheory.Models _ mereologyLang (completeBooleanAlgebraCarrier B)
      (completeBooleanAlgebraStructure B) gemPDefTheory := by
  let _ : mereologyLang.MSStructure (completeBooleanAlgebraCarrier B) :=
    completeBooleanAlgebraStructure B
  intro φ hφ
  rcases hφ with hP | hUP
  · rcases hP with hpl | hax
    · rcases hpl with ⟨Γ, ψ, rfl⟩ | rfl | rfl | rfl
      · rw [realize_comprehensionSentence_iff]
        intro xs
        exact ⟨{ x : NonzeroElem B | ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons x xs) },
          fun _ ↦ Iff.rfl⟩
      · rw [realize_singDefSentence_iff]
        intro y x; exact Set.mem_singleton_iff
      · rw [realize_unionDefSentence_iff]
        intro yy zz x; exact Set.mem_union x yy zz
      · rw [realize_interDefSentence_iff]
        intro yy zz x; exact Set.mem_inter_iff x yy zz
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [realize_axReflPart_iff]; intro x; exact le_rfl
      · rw [realize_axAntisymPart_iff]; intro x y hxy hyx; exact Subtype.ext (le_antisymm hxy hyx)
      · rw [realize_axTransPart_iff]; intro x y z hxy hyz; exact le_trans hxy hyz
      · rw [realize_axExFusion_iff]
        rintro zz ⟨x, hx⟩
        have hne : (⨆ y ∈ zz, y.1) ≠ ⊥ := by
          intro hbot
          have hle : x.1 ≤ ⨆ y ∈ zz, y.1 := le_biSup (fun y : NonzeroElem B ↦ y.1) hx
          rw [hbot] at hle
          exact x.2 (le_bot_iff.mp hle)
        exact ⟨⟨⨆ y ∈ zz, y.1, hne⟩, ⟨⟨x, hx⟩, rfl⟩⟩
      · rw [realize_axFunFusion_iff]
        rintro zz x y ⟨_, hx⟩ ⟨_, hy⟩
        exact Subtype.ext (hx.trans hy.symm)
      · rw [realize_defFusionFromPart_iff]
        intro zz x
        change (zz.Nonempty ∧ x.1 = ⨆ y ∈ zz, y.1) ↔
          (∀ y : NonzeroElem B, y ∈ zz → y.1 ≤ x.1) ∧
          (∀ y : NonzeroElem B, y.1 ≤ x.1 → ∃ v : NonzeroElem B, v ∈ zz ∧ v.1 ⊓ y.1 ≠ ⊥)
        constructor
        · rintro ⟨hne, hx⟩
          refine ⟨fun y hy ↦ hx ▸ le_biSup (fun w : NonzeroElem B ↦ w.1) hy, fun y hy ↦ ?_⟩
          by_contra hnone
          push Not at hnone
          have hle : x.1 ≤ y.1ᶜ := by
            rw [hx, iSup₂_le_iff]
            intro v hv
            exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (hnone v hv))
          have hbot : y.1 ≤ ⊥ := by
            have hle' : y.1 ≤ y.1 ⊓ y.1ᶜ := le_inf le_rfl (le_trans hy hle)
            rwa [inf_compl_eq_bot] at hle'
          exact y.2 (le_bot_iff.mp hbot)
        · rintro ⟨hub, hcov⟩
          obtain ⟨v₀, hv₀, _⟩ := hcov x le_rfl
          refine ⟨⟨v₀, hv₀⟩, le_antisymm ?_ (iSup₂_le hub)⟩
          by_contra hnle
          let d : B := x.1 ⊓ (⨆ y ∈ zz, y.1)ᶜ
          have hd_ne : d ≠ ⊥ := by
            intro hbot
            apply hnle
            have hdisj : Disjoint x.1 (⨆ y ∈ zz, y.1)ᶜ := disjoint_iff.mpr hbot
            have hle_cc : x.1 ≤ ((⨆ y ∈ zz, y.1)ᶜ)ᶜ := le_compl_iff_disjoint_right.mpr hdisj
            rwa [compl_compl] at hle_cc
          have hd_le_x : d ≤ x.1 := inf_le_left
          obtain ⟨v, hv, hOv⟩ := hcov ⟨d, hd_ne⟩ hd_le_x
          apply hOv
          have hv_le : v.1 ≤ ⨆ y ∈ zz, y.1 := le_biSup (fun w : NonzeroElem B ↦ w.1) hv
          have hd_le_c : d ≤ (⨆ y ∈ zz, y.1)ᶜ := inf_le_right
          have hle_bot : v.1 ⊓ d ≤ (⨆ y ∈ zz, y.1) ⊓ (⨆ y ∈ zz, y.1)ᶜ := inf_le_inf hv_le hd_le_c
          rw [inf_compl_eq_bot] at hle_bot
          exact le_bot_iff.mp hle_bot
      · rw [realize_defOverlap_iff]
        intro x y
        change x.1 ⊓ y.1 ≠ ⊥ ↔ ∃ z : NonzeroElem B, z.1 ≤ x.1 ∧ z.1 ≤ y.1
        constructor
        · intro hne; exact ⟨⟨x.1 ⊓ y.1, hne⟩, inf_le_left, inf_le_right⟩
        · rintro ⟨z, hzx, hzy⟩ hbot
          have hle : z.1 ≤ ⊥ := by
            have := le_inf hzx hzy
            rwa [hbot] at this
          exact z.2 (le_bot_iff.mp hle)
      · rw [realize_defPPFromPart_iff]; intro _ _; exact Iff.rfl
      · rw [realize_defMub_iff]
        intro zz x
        change (zz.Nonempty ∧ x.1 = ⨆ y ∈ zz, y.1) ↔
          (∃ y : NonzeroElem B, y ∈ zz) ∧
          (∀ y : NonzeroElem B, y ∈ zz → y.1 ≤ x.1) ∧
          (∀ y : NonzeroElem B, (∀ v : NonzeroElem B, v ∈ zz → v.1 ≤ y.1) → x.1 ≤ y.1)
        constructor
        · rintro ⟨hne, hx⟩
          exact ⟨hne, fun y hy ↦ hx ▸ le_biSup (fun w : NonzeroElem B ↦ w.1) hy,
            fun y hy ↦ hx ▸ iSup₂_le hy⟩
        · rintro ⟨hne, hub, hmin⟩
          refine ⟨hne, le_antisymm ?_ (iSup₂_le hub)⟩
          rcases hne with ⟨y₀, hy₀⟩
          have hsup_ne : (⨆ y ∈ zz, y.1) ≠ ⊥ := by
            intro hbot
            have hle : y₀.1 ≤ ⨆ y ∈ zz, y.1 := le_biSup (fun w : NonzeroElem B ↦ w.1) hy₀
            rw [hbot] at hle
            exact y₀.2 (le_bot_iff.mp hle)
          exact hmin ⟨⨆ y ∈ zz, y.1, hsup_ne⟩
            (fun v hv ↦ le_biSup (fun w : NonzeroElem B ↦ w.1) hv)
  · rw [Set.mem_singleton_iff] at hUP
    rw [hUP, realize_defCompPart_iff]
    intro _ _; exact Iff.rfl

/-- Every complete Boolean algebra `B` yields a genuine two-sorted model of
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ (`gemFDefTheory`). -/
theorem models_gemFDefTheory_completeBooleanAlgebra (B : Type*) [CompleteBooleanAlgebra B] :
    @MSTheory.Models _ mereologyLang (completeBooleanAlgebraCarrier B)
      (completeBooleanAlgebraStructure B) gemFDefTheory :=
  let _ := completeBooleanAlgebraStructure B
  models_gemFDefTheory_of_models_gemPDefTheory
    (models_gemPDefTheory_completeBooleanAlgebra B)

/-- An individual `a : M .ind` is a *mereological atom* if it has no proper parts. -/
def IsMereologicalAtom {M : MereologySort → Type*} [mereologyLang.MSStructure M]
    (a : M .ind) : Prop :=
  ¬ ∃ b : M .ind, relProperPart M b a

/-- Definitional unfolding of `IsMereologicalAtom`. -/
lemma isMereologicalAtom_def {M : MereologySort → Type*} [mereologyLang.MSStructure M]
    (a : M .ind) :
    IsMereologicalAtom a = ¬ ∃ b : M .ind, relProperPart M b a := rfl

/-- Characterization of `IsMereologicalAtom`. -/
@[grind =] lemma isMereologicalAtom_iff {M : MereologySort → Type*} [mereologyLang.MSStructure M]
    (a : M .ind) :
    IsMereologicalAtom a ↔ ¬ ∃ b : M .ind, relProperPart M b a := Iff.rfl

/-- **Atomic intended-domain model**: `completeBooleanAlgebraCarrier (Set (Fin 3))` is a nontrivial
atomic model of both `gemFDefTheory` and `gemPDefTheory` in which every individual contains a
mereological atom. -/
theorem exists_atomic_model_gemFDefTheory :
    ∃ (M : MereologySort → Type) (inst : mereologyLang.MSStructure M),
      Nontrivial (M .ind) ∧
      @MSTheory.Models _ mereologyLang M inst gemFDefTheory ∧
      @MSTheory.Models _ mereologyLang M inst gemPDefTheory ∧
      ∀ x : M .ind, ∃ a : M .ind, @relPart M inst a x ∧ @IsMereologicalAtom M inst a := by
  let B := Set (Fin 3)
  let M := completeBooleanAlgebraCarrier B
  let inst := completeBooleanAlgebraStructure B
  have hnt : Nontrivial (M .ind) := by
    refine ⟨⟨⟨{0}, Set.singleton_ne_empty 0⟩, ⟨{1}, Set.singleton_ne_empty 1⟩, ?_⟩⟩
    intro h
    have hval : ({0} : Set (Fin 3)) = {1} := congrArg Subtype.val h
    have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hval ▸ Set.mem_singleton 0
    simp at h0
  refine ⟨M, inst, hnt, models_gemFDefTheory_completeBooleanAlgebra B,
    models_gemPDefTheory_completeBooleanAlgebra B, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr x.2
  let a : NonzeroElem B := ⟨{i}, Set.singleton_ne_empty i⟩
  refine ⟨a, Set.singleton_subset_iff.mpr hi, ?_⟩
  rintro ⟨b, hble, hbne⟩
  change b.1 ⊆ ({i} : Set (Fin 3)) at hble
  change b ≠ a at hbne
  obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr b.2
  have hji : j = i := Set.mem_singleton_iff.mp (hble hj)
  apply hbne
  apply Subtype.ext
  apply Set.Subset.antisymm hble
  rw [Set.singleton_subset_iff]
  exact hji ▸ hj

/-- **Atomless intended-domain model**:
`completeBooleanAlgebraCarrier (TopologicalSpace.Opens.regularOpensSublocale ℚ)` is a nontrivial
atomless model of both `gemFDefTheory` and `gemPDefTheory`, witnessing formally that classical
mereology is neutral regarding the existence of atoms. -/
theorem exists_atomless_model_gemFDefTheory :
    ∃ (M : MereologySort → Type) (inst : mereologyLang.MSStructure M),
      Nontrivial (M .ind) ∧
      @MSTheory.Models _ mereologyLang M inst gemFDefTheory ∧
      @MSTheory.Models _ mereologyLang M inst gemPDefTheory ∧
      ∀ x : M .ind, ¬ @IsMereologicalAtom M inst x := by
  let B := TopologicalSpace.Opens.regularOpensSublocale ℚ
  let M := completeBooleanAlgebraCarrier B
  let inst := completeBooleanAlgebraStructure B
  have htop_ne : (⊤ : B) ≠ ⊥ := bot_ne_top.symm
  have htop_pos : (⊥ : B) < ⊤ := bot_lt_iff_ne_bot.mpr htop_ne
  obtain ⟨c₀, hc₀_pos, hc₀_lt⟩ :=
    TopologicalSpace.Opens.exists_lt_lt_regularOpensSublocale_rat ⊤ htop_pos
  have hnt : Nontrivial (M .ind) :=
    ⟨⟨⟨c₀, hc₀_pos.ne'⟩, ⟨⊤, htop_ne⟩, fun h ↦ hc₀_lt.ne (congrArg Subtype.val h)⟩⟩
  refine ⟨M, inst, hnt, models_gemFDefTheory_completeBooleanAlgebra B,
    models_gemPDefTheory_completeBooleanAlgebra B, fun x hatom ↦ ?_⟩
  have hx_pos : (⊥ : B) < x.1 := bot_lt_iff_ne_bot.mpr x.2
  obtain ⟨c, hc_pos, hc_lt⟩ :=
    TopologicalSpace.Opens.exists_lt_lt_regularOpensSublocale_rat x.1 hx_pos
  exact hatom ⟨⟨c, hc_pos.ne'⟩, hc_lt.le, fun h ↦ hc_lt.ne (congrArg Subtype.val h)⟩

/-! ### 3. Refutation of the Printed Bound-Variable Typo in `\label{defsum}` -/

/-- Counterexample on the canonical $7$-element atomic classical mereology
`completeBooleanAlgebraCarrier (Set (Fin 3))` showing that replacing the bound variable `y` in
the first conjunct of `\label{defsum}` ($\forall_{y \prec zz}(P y x)$) by a free variable `z`
($\forall_{y \prec zz}(P z x)$, as printed on line 113 of `main.tex`)
does not agree with the fusion predicate `relFusion` (and fails even when universally closed over
`z`). -/
theorem literal_defsum_typo_refutation :
    let B := Set (Fin 3)
    let M := completeBooleanAlgebraCarrier B
    let inst := completeBooleanAlgebraStructure B
    ∃ (zz : M .plur) (x z : M .ind),
      ¬ (@relFusion M inst zz x ↔
        (∀ y : M .ind, @relIsOneOf M inst y zz → @relPart M inst z x) ∧
        (∀ y : M .ind, @relPart M inst y x →
          ∃ v : M .ind, @relIsOneOf M inst v zz ∧ @relOverlap M inst v y)) := by
  let B := Set (Fin 3)
  let M := completeBooleanAlgebraCarrier B
  let inst := completeBooleanAlgebraStructure B
  let a : NonzeroElem B := ⟨{0}, Set.singleton_ne_empty 0⟩
  let b : NonzeroElem B := ⟨{1}, Set.singleton_ne_empty 1⟩
  refine ⟨({a} : Set (NonzeroElem B)), a, b, fun hiff ↦ ?_⟩
  have hfus : @relFusion M inst ({a} : Set (NonzeroElem B)) a := by
    change ({a} : Set (NonzeroElem B)).Nonempty ∧ a.1 = ⨆ y ∈ ({a} : Set (NonzeroElem B)), y.1
    exact ⟨Set.singleton_nonempty a, by simp⟩
  have hba : b.1 ≤ a.1 := (hiff.mp hfus).1 a (Set.mem_singleton a)
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hba (Set.mem_singleton 1)
  simp at h1

end CanonicalModels

end Papers.arxiv_2312_15381
