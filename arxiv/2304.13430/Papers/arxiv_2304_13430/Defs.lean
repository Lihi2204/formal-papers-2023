module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Denecker, David S. Warren, "The Logic
   of Logic Programming", arXiv:2304.13430, https://arxiv.org/abs/2304.13430. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
import Mathlib.Tactic.Basic

/-!
# Core Syntax and Semantics of the Definition Logic `L_D`

This file formalizes the foundational definitions of Section 2 of
Marc Denecker and David S. Warren, *"The Logic of Logic Programming"* (`arXiv:2304.13430`):

- First-order vocabularies, subvocabularies, and structures (`FirstOrder.Language`,
  `FirstOrder.Language.Structure` with `[Nonempty M]`; Definition 2.1, `main.tex:109–110`).
- The Herbrand universe `HU(Σ)` and Herbrand structures (`HerbrandUniverse`,
  `IsHerbrandStructure`, `herbrandStructure`; Definition 2.2, `main.tex:111–113`).
- Isomorphism relative to a subvocabulary `Σ` (`IsoOn`; Definition 2.3, `main.tex:119–120`).
- The Herbrand Axiom `H(CF)` (`SatisfiesHerbrandAxiom`; Definition 2.4,
  `main.tex:140–142`), together with its unique-name / domain-closure bijection characterization
  and inconsistency when `CF` contains no constants.
- Formal definitions `D`, rules `A ← B₁, …, Bₙ`, defined predicates `Def(D)`, and parameters
  `Param(D)` (`RelAtom`, `BodyAtom`, `DefRule`, `FormalDef`; Definition 2.5, `main.tex:185–189`),
  together with a direct semantic translation into `FirstOrder.Language.Formula`.
- Dependency graph and inductive definitions (`DepEdge`, `IsInductive`; Definition 2.6,
  `main.tex:192–194`).
- First-order satisfaction `M ⊨_FO D`, definitional satisfaction `M ⊨_D D` (`SatisfiesFO`,
  `SatisfiesDef`; Definition 2.7, `main.tex:227–229`), and Clark completion
  (`SatisfiesClarkCompletion`; Footnote `foot-completion`, `main.tex:241`).
-/

public section

namespace Papers.arxiv_2304_13430

open FirstOrder FirstOrder.Language

universe u v w w' uα

/-! ## Subvocabularies and Function Vocabularies -/

/-- A subvocabulary `Σ` of an ambient first-order language `L`, specifying which function
(including constant, arity `0`) and predicate symbols belong to `Σ`. -/
@[ext]
structure SubVocab (L : FirstOrder.Language.{u, v}) : Type (max u v) where
  /-- Membership predicate on function symbols of each arity. -/
  funMem : ∀ {n : ℕ}, L.Functions n → Prop
  /-- Membership predicate on relation (predicate) symbols of each arity. -/
  relMem : ∀ {n : ℕ}, L.Relations n → Prop

namespace SubVocab

variable {L : FirstOrder.Language.{u, v}}

/-- Inclusion order on subvocabularies of `L`. -/
instance instLE : LE (SubVocab L) where
  le V₁ V₂ := (∀ {n} (f : L.Functions n), V₁.funMem f → V₂.funMem f) ∧
    (∀ {n} (r : L.Relations n), V₁.relMem r → V₂.relMem r)

/-- Characterization of the inclusion order on subvocabularies. -/
theorem le_iff {V₁ V₂ : SubVocab L} :
    V₁ ≤ V₂ ↔ (∀ {n} (f : L.Functions n), V₁.funMem f → V₂.funMem f) ∧
      (∀ {n} (r : L.Relations n), V₁.relMem r → V₂.relMem r) :=
  Iff.rfl

/-- Function-symbol monotonicity from subvocabulary inclusion. -/
theorem le_fun {V₁ V₂ : SubVocab L} (h : V₁ ≤ V₂) {n : ℕ} {f : L.Functions n}
    (hf : V₁.funMem f) : V₂.funMem f :=
  h.1 f hf

/-- Relation-symbol monotonicity from subvocabulary inclusion. -/
theorem le_rel {V₁ V₂ : SubVocab L} (h : V₁ ≤ V₂) {n : ℕ} {r : L.Relations n}
    (hr : V₁.relMem r) : V₂.relMem r :=
  h.2 r hr

/-- Reflexivity of subvocabulary inclusion. -/
theorem le_refl (V : SubVocab L) : V ≤ V :=
  ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- Transitivity of subvocabulary inclusion. -/
theorem le_trans {V₁ V₂ V₃ : SubVocab L} (h₁₂ : V₁ ≤ V₂) (h₂₃ : V₂ ≤ V₃) : V₁ ≤ V₃ :=
  ⟨fun f hf ↦ h₂₃.1 f (h₁₂.1 f hf), fun r hr ↦ h₂₃.2 r (h₁₂.2 r hr)⟩

/-- Union of two subvocabularies. -/
def union (V₁ V₂ : SubVocab L) : SubVocab L where
  funMem f := V₁.funMem f ∨ V₂.funMem f
  relMem r := V₁.relMem r ∨ V₂.relMem r

@[simp]
theorem union_funMem (V₁ V₂ : SubVocab L) {n : ℕ} (f : L.Functions n) :
    (V₁.union V₂).funMem f = (V₁.funMem f ∨ V₂.funMem f) := by rfl

@[simp]
theorem union_relMem (V₁ V₂ : SubVocab L) {n : ℕ} (r : L.Relations n) :
    (V₁.union V₂).relMem r = (V₁.relMem r ∨ V₂.relMem r) := by rfl

/-- The full subvocabulary containing all symbols of `L`. -/
def univ (L : FirstOrder.Language.{u, v}) : SubVocab L where
  funMem _ := True
  relMem _ := True

@[simp]
theorem univ_funMem {n : ℕ} (f : L.Functions n) : (SubVocab.univ L).funMem f = True := by rfl

@[simp]
theorem univ_relMem {n : ℕ} (r : L.Relations n) : (SubVocab.univ L).relMem r = True := by rfl

/-- The `FirstOrder.Language` induced by a subvocabulary `V` of `L`. -/
@[expose]
def toLanguage (V : SubVocab L) : FirstOrder.Language.{u, v} where
  Functions n := { f : L.Functions n // V.funMem f }
  Relations n := { r : L.Relations n // V.relMem r }

/-- Canonical injective language homomorphism embedding `V.toLanguage` into `L`. -/
@[expose]
def lhom (V : SubVocab L) : V.toLanguage →ᴸ L where
  onFunction _ f := f.1
  onRelation _ r := r.1

/-- `V.lhom` is injective on all function and relation symbols. -/
theorem lhom_injective (V : SubVocab L) : V.lhom.Injective :=
  ⟨fun h ↦ Subtype.ext h, fun h ↦ Subtype.ext h⟩

/-- Reduct of an `L`-structure `S` on `M` to the subvocabulary `V.toLanguage`. -/
@[instance_reducible, expose]
def reduct (V : SubVocab L) {M : Type w} (S : L.Structure M) : V.toLanguage.Structure M :=
  @LHom.reduct V.toLanguage L V.lhom M S

@[simp]
theorem reduct_funMap (V : SubVocab L) {M : Type w} (S : L.Structure M) {n : ℕ}
    (f : V.toLanguage.Functions n) (xs : Fin n → M) :
    (V.reduct S).funMap f xs = S.funMap f.1 xs :=
  rfl

@[simp]
theorem reduct_relMap (V : SubVocab L) {M : Type w} (S : L.Structure M) {n : ℕ}
    (r : V.toLanguage.Relations n) (xs : Fin n → M) :
    (V.reduct S).RelMap r xs = S.RelMap r.1 xs :=
  rfl

/-- Two `L`-structures on the same universe `M` agree on every symbol in `V`. -/
def AgreesOn (V : SubVocab L) {M : Type w} (S₁ S₂ : L.Structure M) : Prop :=
  (∀ {n} (f : L.Functions n), V.funMem f → ∀ xs : Fin n → M, S₁.funMap f xs = S₂.funMap f xs) ∧
  (∀ {n} (r : L.Relations n), V.relMem r → ∀ xs : Fin n → M, S₁.RelMap r xs ↔ S₂.RelMap r xs)

/-- Characterization of `AgreesOn`. -/
theorem agreesOn_iff {V : SubVocab L} {M : Type w} {S₁ S₂ : L.Structure M} :
    V.AgreesOn S₁ S₂ ↔
      (∀ {n} (f : L.Functions n), V.funMem f →
        ∀ xs : Fin n → M, S₁.funMap f xs = S₂.funMap f xs) ∧
      (∀ {n} (r : L.Relations n), V.relMem r →
        ∀ xs : Fin n → M, S₁.RelMap r xs ↔ S₂.RelMap r xs) :=
  Iff.rfl

/-- Function-symbol agreement extracted from `AgreesOn`. -/
theorem AgreesOn.funMap {V : SubVocab L} {M : Type w} {S₁ S₂ : L.Structure M}
    (h : V.AgreesOn S₁ S₂) {n : ℕ} {f : L.Functions n} (hf : V.funMem f) (xs : Fin n → M) :
    S₁.funMap f xs = S₂.funMap f xs :=
  h.1 f hf xs

/-- Relation-symbol agreement extracted from `AgreesOn`. -/
theorem AgreesOn.relMap {V : SubVocab L} {M : Type w} {S₁ S₂ : L.Structure M}
    (h : V.AgreesOn S₁ S₂) {n : ℕ} {r : L.Relations n} (hr : V.relMem r) (xs : Fin n → M) :
    S₁.RelMap r xs ↔ S₂.RelMap r xs :=
  h.2 r hr xs

/-- Agreement on `V` is reflexive. -/
theorem agreesOn_refl (V : SubVocab L) {M : Type w} (S : L.Structure M) : V.AgreesOn S S :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- Agreement on `V` is symmetric. -/
theorem AgreesOn.symm {V : SubVocab L} {M : Type w} {S₁ S₂ : L.Structure M}
    (h : V.AgreesOn S₁ S₂) : V.AgreesOn S₂ S₁ :=
  ⟨fun f hf xs ↦ (h.1 f hf xs).symm, fun r hr xs ↦ (h.2 r hr xs).symm⟩

/-- Agreement on `V` is transitive. -/
theorem AgreesOn.trans {V : SubVocab L} {M : Type w} {S₁ S₂ S₃ : L.Structure M}
    (h₁₂ : V.AgreesOn S₁ S₂) (h₂₃ : V.AgreesOn S₂ S₃) : V.AgreesOn S₁ S₃ :=
  ⟨fun f hf xs ↦ (h₁₂.1 f hf xs).trans (h₂₃.1 f hf xs),
   fun r hr xs ↦ (h₁₂.2 r hr xs).trans (h₂₃.2 r hr xs)⟩

/-- Agreement on a larger subvocabulary implies agreement on a smaller one. -/
theorem AgreesOn.mono {V₁ V₂ : SubVocab L} (hle : V₁ ≤ V₂) {M : Type w} {S₁ S₂ : L.Structure M}
    (h : V₂.AgreesOn S₁ S₂) : V₁.AgreesOn S₁ S₂ :=
  ⟨fun f hf xs ↦ h.1 f (hle.1 f hf) xs, fun r hr xs ↦ h.2 r (hle.2 r hr) xs⟩

/-- Agreement on `V` is equivalent to equality of the reduct structures on `V.toLanguage`. -/
theorem agreesOn_iff_reduct_eq {V : SubVocab L} {M : Type w} {S₁ S₂ : L.Structure M} :
    V.AgreesOn S₁ S₂ ↔ V.reduct S₁ = V.reduct S₂ := by
  constructor
  · rintro ⟨hf, hr⟩
    cases S₁
    cases S₂
    change (⟨_, _⟩ : V.toLanguage.Structure M) = ⟨_, _⟩
    congr 1
    · funext n f xs
      exact hf f.1 f.2 xs
    · funext n r xs
      exact propext (hr r.1 r.2 xs)
  · intro h
    refine ⟨fun f hf xs ↦ ?_, fun r hr xs ↦ ?_⟩
    · have := congrArg (fun S : V.toLanguage.Structure M ↦ S.funMap ⟨f, hf⟩ xs) h
      exact this
    · have := congrArg (fun S : V.toLanguage.Structure M ↦ S.RelMap ⟨r, hr⟩ xs) h
      exact iff_of_eq this

/-- Definition 2.3 (`main.tex:119–120`): Two `L`-structures `S₁` on `M` and `S₂` on `N` are
isomorphic relative to subvocabulary `V` (`M ≅_V N`) if there exists a bijection `b : M ≃ N`
preserving every symbol of `V`. -/
def IsoOn (V : SubVocab L) {M : Type w} {N : Type w'}
    (S₁ : L.Structure M) (S₂ : L.Structure N) : Prop :=
  Nonempty (@FirstOrder.Language.Equiv V.toLanguage M N (V.reduct S₁) (V.reduct S₂))

/-- Characterization of `IsoOn` via a bijection preserving symbols in `V`. -/
theorem isoOn_iff_exists_equiv {V : SubVocab L} {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N} :
    V.IsoOn S₁ S₂ ↔
      ∃ b : M ≃ N,
        (∀ {n} (f : L.Functions n), V.funMem f → ∀ xs : Fin n → M,
          b (S₁.funMap f xs) = S₂.funMap f (b ∘ xs)) ∧
        (∀ {n} (r : L.Relations n), V.relMem r → ∀ xs : Fin n → M,
          S₂.RelMap r (b ∘ xs) ↔ S₁.RelMap r xs) := by
  let _ := V.reduct S₁
  let _ := V.reduct S₂
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, fun f hf xs ↦ ?_, fun r hr xs ↦ ?_⟩
    · exact e.map_fun' ⟨f, hf⟩ xs
    · exact e.map_rel' ⟨r, hr⟩ xs
  · rintro ⟨b, hf, hr⟩
    exact ⟨{
      toEquiv := b
      map_fun' := fun f xs ↦ hf f.1 f.2 xs
      map_rel' := fun r xs ↦ hr r.1 r.2 xs
    }⟩

/-- Relative isomorphism is reflexive. -/
theorem isoOn_refl (V : SubVocab L) {M : Type w} (S : L.Structure M) : V.IsoOn S S :=
  ⟨@FirstOrder.Language.Equiv.refl V.toLanguage M (V.reduct S)⟩

/-- Relative isomorphism is symmetric. -/
theorem IsoOn.symm {V : SubVocab L} {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N} (h : V.IsoOn S₁ S₂) : V.IsoOn S₂ S₁ := by
  let _ := V.reduct S₁
  let _ := V.reduct S₂
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

/-- Relative isomorphism is transitive. -/
theorem IsoOn.trans {V : SubVocab L} {M : Type w} {N : Type w'} {P : Type*}
    {S₁ : L.Structure M} {S₂ : L.Structure N} {S₃ : L.Structure P}
    (h₁₂ : V.IsoOn S₁ S₂) (h₂₃ : V.IsoOn S₂ S₃) : V.IsoOn S₁ S₃ := by
  rw [isoOn_iff_exists_equiv] at h₁₂ h₂₃ ⊢
  obtain ⟨b₁₂, hf₁₂, hr₁₂⟩ := h₁₂
  obtain ⟨b₂₃, hf₂₃, hr₂₃⟩ := h₂₃
  refine ⟨b₁₂.trans b₂₃, fun f hf xs ↦ ?_, fun r hr xs ↦ ?_⟩
  · change b₂₃ (b₁₂ (S₁.funMap f xs)) = S₃.funMap f (b₂₃ ∘ b₁₂ ∘ xs)
    rw [hf₁₂ f hf xs, hf₂₃ f hf (b₁₂ ∘ xs)]
  · change S₃.RelMap r (b₂₃ ∘ b₁₂ ∘ xs) ↔ S₁.RelMap r xs
    rw [hr₂₃ r hr (b₁₂ ∘ xs), hr₁₂ r hr xs]

/-- Isomorphism relative to a larger subvocabulary restricts to any smaller subvocabulary. -/
theorem IsoOn.mono {V₁ V₂ : SubVocab L} (hle : V₁ ≤ V₂) {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N} (h : V₂.IsoOn S₁ S₂) : V₁.IsoOn S₁ S₂ := by
  rw [isoOn_iff_exists_equiv] at h ⊢
  obtain ⟨b, hf, hr⟩ := h
  exact ⟨b, fun f hf₁ xs ↦ hf f (hle.1 f hf₁) xs, fun r hr₁ xs ↦ hr r (hle.2 r hr₁) xs⟩

/-- Full `L`-isomorphism (`M ≅ N`, Definition 2.3, `main.tex:120`) implies `IsoOn V` for every
subvocabulary `V` of `L`. -/
theorem isoOn_of_equiv (V : SubVocab L) {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N}
    (e : @FirstOrder.Language.Equiv L M N S₁ S₂) : V.IsoOn S₁ S₂ := by
  rw [isoOn_iff_exists_equiv]
  exact ⟨e.toEquiv, fun f _ xs ↦ e.map_fun' f xs, fun r _ xs ↦ e.map_rel' r xs⟩

/-- `IsoOn (SubVocab.univ L)` is equivalent to full `L`-isomorphism `Nonempty (M ≃[L] N)`. -/
theorem isoOn_univ_iff {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N} :
    (SubVocab.univ L).IsoOn S₁ S₂ ↔ Nonempty (@FirstOrder.Language.Equiv L M N S₁ S₂) := by
  constructor
  · intro h
    rw [isoOn_iff_exists_equiv] at h
    obtain ⟨b, hf, hr⟩ := h
    exact ⟨{
      toEquiv := b
      map_fun' := fun f xs ↦ hf f trivial xs
      map_rel' := fun r xs ↦ hr r trivial xs
    }⟩
  · rintro ⟨e⟩
    exact isoOn_of_equiv (SubVocab.univ L) e

end SubVocab

/-! ## Herbrand Universe, Herbrand Structures, and the Herbrand Axiom -/

/-- Definition 2.2 (`main.tex:111`): The Herbrand universe `HU(L)` of a first-order language `L`
is the type of ground (closed) terms over `L`. -/
abbrev HerbrandUniverse (L : FirstOrder.Language.{u, v}) : Type u :=
  L.Term Empty

/-- Definition 2.2 (`main.tex:111–113`): An `L`-structure `S` on `HU(L)` is a *Herbrand structure*
if every constant `c` and `n`-ary functor `f` has its Herbrand interpretation
`f^S(t₁, …, tₙ) = f(t₁, …, tₙ)`. -/
def IsHerbrandStructure (L : FirstOrder.Language.{u, v})
    (S : L.Structure (HerbrandUniverse L)) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → HerbrandUniverse L),
    S.funMap f ts = Term.func f ts

/-- Characterization of `IsHerbrandStructure`. -/
theorem isHerbrandStructure_iff (L : FirstOrder.Language.{u, v})
    (S : L.Structure (HerbrandUniverse L)) :
    IsHerbrandStructure L S ↔
      ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → HerbrandUniverse L),
        S.funMap f ts = Term.func f ts :=
  Iff.rfl

/-- Constructs the Herbrand `L`-structure on `HU(L)` with a given relation interpretation `rel`. -/
@[instance_reducible, expose]
def herbrandStructure (L : FirstOrder.Language.{u, v})
    (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → HerbrandUniverse L) → Prop) :
    L.Structure (HerbrandUniverse L) where
  funMap f ts := Term.func f ts
  RelMap r ts := rel r ts

/-- Every `herbrandStructure` satisfies `IsHerbrandStructure`. -/
theorem isHerbrandStructure_herbrandStructure (L : FirstOrder.Language.{u, v})
    (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → HerbrandUniverse L) → Prop) :
    IsHerbrandStructure L (herbrandStructure L rel) :=
  fun _ _ ↦ rfl

/-- `HU(L)` is non-empty if and only if `L` contains at least one constant symbol
(`main.tex:114`). -/
theorem nonempty_herbrandUniverse_iff (L : FirstOrder.Language.{u, v}) :
    Nonempty (HerbrandUniverse L) ↔ Nonempty L.Constants := by
  constructor
  · rintro ⟨t⟩
    induction t with
    | var e => exact e.elim
    | @func l f ts ih =>
      cases l with
      | zero => exact ⟨f⟩
      | succ k => exact ih ⟨0, Nat.zero_lt_succ k⟩
  · rintro ⟨c⟩
    exact ⟨Term.func c Fin.elim0⟩

/-- A set `CF` of constant and function symbols in `L`, used for the Herbrand Axiom `H(CF)`. -/
@[ext]
structure FunVocab (L : FirstOrder.Language.{u, v}) : Type u where
  /-- Membership predicate on function symbols of each arity (arity `0` = constants). -/
  funMem : ∀ {n : ℕ}, L.Functions n → Prop

namespace FunVocab

variable {L : FirstOrder.Language.{u, v}}

/-- The purely algebraic first-order language consisting of the function symbols in `CF`. -/
@[expose]
def toLanguage (CF : FunVocab L) : FirstOrder.Language.{u, 0} where
  Functions n := { f : L.Functions n // CF.funMem f }
  Relations _ := PEmpty

/-- View a `FunVocab` as a `SubVocab` with no predicate symbols. -/
def toSubVocab (CF : FunVocab L) : SubVocab L where
  funMem := CF.funMem
  relMem _ := False

@[simp]
theorem toSubVocab_funMem (CF : FunVocab L) {n : ℕ} (f : L.Functions n) :
    CF.toSubVocab.funMem f = CF.funMem f := by rfl

@[simp]
theorem toSubVocab_relMem (CF : FunVocab L) {n : ℕ} (r : L.Relations n) :
    CF.toSubVocab.relMem r = False := by rfl

/-- Canonical embedding of `CF.toLanguage` into `L`. -/
@[expose]
def lhom (CF : FunVocab L) : CF.toLanguage →ᴸ L where
  onFunction _ f := f.1
  onRelation _ r := r.elim

/-- Reduct of an `L`-structure `S` to `CF.toLanguage`. -/
@[instance_reducible, expose]
def reduct (CF : FunVocab L) {M : Type w} (S : L.Structure M) : CF.toLanguage.Structure M :=
  @LHom.reduct CF.toLanguage L CF.lhom M S

/-- The Herbrand universe `HU(CF)` of ground terms built from symbols in `CF`. -/
abbrev Universe (CF : FunVocab L) : Type u :=
  HerbrandUniverse CF.toLanguage

/-- Canonical Herbrand algebra structure on `HU(CF)` for `CF.toLanguage`. -/
@[instance_reducible, expose]
def algStructure (CF : FunVocab L) : CF.toLanguage.Structure (CF.Universe) :=
  herbrandStructure CF.toLanguage (fun r _ ↦ r.elim)

/-- Canonical evaluation map `HU(CF) → M` interpreting every ground `CF`-term in `S`. -/
@[expose]
def evalTerm (CF : FunVocab L) {M : Type w} (S : L.Structure M) : CF.Universe → M :=
  @Term.realize CF.toLanguage M (CF.reduct S) Empty Empty.elim

@[simp]
theorem evalTerm_func (CF : FunVocab L) {M : Type w} (S : L.Structure M) {n : ℕ}
    (f : CF.toLanguage.Functions n) (ts : Fin n → CF.Universe) :
    CF.evalTerm S (Term.func f ts) = S.funMap f.1 (CF.evalTerm S ∘ ts) :=
  rfl

/-- Every `CF`-homomorphism `h : HU(CF) → M` equals `CF.evalTerm S` (initiality of `HU(CF)`). -/
theorem eq_evalTerm_of_map_fun (CF : FunVocab L) {M : Type w} (S : L.Structure M)
    (h : CF.Universe → M)
    (hh : ∀ {n} (f : L.Functions n) (hf : CF.funMem f) (ts : Fin n → CF.Universe),
      h (Term.func (⟨f, hf⟩ : CF.toLanguage.Functions n) ts) = S.funMap f (h ∘ ts)) :
    h = CF.evalTerm S := by
  funext t
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    rcases f with ⟨f, hf⟩
    rw [hh f hf ts]
    change S.funMap f (h ∘ ts) = S.funMap f (CF.evalTerm S ∘ ts)
    congr 1
    funext i
    exact ih i

/-- `HU(CF)` is non-empty if and only if `CF` contains at least one constant symbol. -/
theorem nonempty_universe_iff (CF : FunVocab L) :
    Nonempty CF.Universe ↔ ∃ c : L.Constants, CF.funMem c := by
  rw [nonempty_herbrandUniverse_iff]
  exact ⟨fun ⟨⟨c, hc⟩⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨⟨c, hc⟩⟩⟩

/-- Predicate stating that an `L`-structure `S` on `HU(CF)` assigns Herbrand values to all
symbols in `CF` (`main.tex:141`). -/
def HasHerbrandValues (CF : FunVocab L) (S : L.Structure CF.Universe) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (hf : CF.funMem f) (ts : Fin n → CF.Universe),
    S.funMap f ts = Term.func (⟨f, hf⟩ : CF.toLanguage.Functions n) ts

/-- Characterization of `HasHerbrandValues`. -/
theorem hasHerbrandValues_iff (CF : FunVocab L) (S : L.Structure CF.Universe) :
    CF.HasHerbrandValues S ↔
      ∀ {n : ℕ} (f : L.Functions n) (hf : CF.funMem f) (ts : Fin n → CF.Universe),
        S.funMap f ts = Term.func (⟨f, hf⟩ : CF.toLanguage.Functions n) ts :=
  Iff.rfl

/-- Definition 2.4 (`\label{def-H}`, `main.tex:140–142`): A first-order structure `S` on a
non-empty universe `M` satisfies the Herbrand Axiom `H(CF)` (`M ⊨_D H(CF)`) if `M` is
isomorphic to an `L`-structure on `HU(CF)` in which all symbols in `CF` have Herbrand values. -/
def SatisfiesHerbrandAxiom (CF : FunVocab L) {M : Type w} (S : L.Structure M) : Prop :=
  Nonempty M ∧
    ∃ (S' : L.Structure CF.Universe),
      CF.HasHerbrandValues S' ∧ Nonempty (@FirstOrder.Language.Equiv L M CF.Universe S S')

/-- Algebraic characterization of `H(CF)`: a structure satisfies `H(CF)` iff `M` is non-empty and
the canonical evaluation map `evalTerm : HU(CF) → M` is bijective (Unique Name Axiom +
Domain Closure Axiom, `main.tex:145`). -/
theorem satisfiesHerbrandAxiom_iff_bijective_eval {CF : FunVocab L} {M : Type w}
    {S : L.Structure M} :
    CF.SatisfiesHerbrandAxiom S ↔ Nonempty M ∧ Function.Bijective (CF.evalTerm S) := by
  constructor
  · rintro ⟨hM, S', hH, ⟨e⟩⟩
    refine ⟨hM, ?_⟩
    have hEq : (e.symm : CF.Universe → M) = CF.evalTerm S := by
      refine CF.eq_evalTerm_of_map_fun S (fun t ↦ e.symm t) (fun f hf ts ↦ ?_)
      have h1 := e.symm.map_fun' f ts
      rw [hH f hf ts] at h1
      exact h1
    rw [← hEq]
    exact e.symm.toEquiv.bijective
  · rintro ⟨hM, hbij⟩
    let b : CF.Universe ≃ M := Equiv.ofBijective (CF.evalTerm S) hbij
    let S' : L.Structure CF.Universe := {
      funMap := fun f ts ↦ b.symm (S.funMap f (b ∘ ts))
      RelMap := fun r ts ↦ S.RelMap r (b ∘ ts)
    }
    have hH : CF.HasHerbrandValues S' := by
      intro n f hf ts
      change b.symm (S.funMap f (b ∘ ts)) = Term.func (⟨f, hf⟩ : CF.toLanguage.Functions n) ts
      apply b.injective
      rw [b.apply_symm_apply]
      change S.funMap f (CF.evalTerm S ∘ ts) =
        CF.evalTerm S (Term.func (⟨f, hf⟩ : CF.toLanguage.Functions n) ts)
      rfl
    refine ⟨hM, S', hH, ⟨{
      toEquiv := b.symm
      map_fun' := fun f xs ↦ by
        change b.symm (S.funMap f xs) = b.symm (S.funMap f (b ∘ b.symm ∘ xs))
        congr 2
        funext i
        exact (b.apply_symm_apply (xs i)).symm
      map_rel' := fun r xs ↦ by
        change S.RelMap r (b ∘ b.symm ∘ xs) ↔ S.RelMap r xs
        have hcomp : (b ∘ b.symm ∘ xs) = xs := by
          funext i
          exact b.apply_symm_apply (xs i)
        rw [hcomp]
    }⟩⟩

/-- Equivalent characterization of `H(CF)` as `CF.toLanguage`-isomorphism with the Herbrand
term algebra `HU(CF)` (with `Nonempty M`). -/
theorem satisfiesHerbrandAxiom_iff_exists_equiv {CF : FunVocab L} {M : Type w}
    {S : L.Structure M} :
    CF.SatisfiesHerbrandAxiom S ↔
      Nonempty M ∧
        Nonempty (@FirstOrder.Language.Equiv CF.toLanguage CF.Universe M
          CF.algStructure (CF.reduct S)) := by
  let _ := CF.algStructure
  let _ := CF.reduct S
  rw [satisfiesHerbrandAxiom_iff_bijective_eval]
  constructor
  · rintro ⟨hM, hbij⟩
    let b : CF.Universe ≃ M := Equiv.ofBijective (CF.evalTerm S) hbij
    exact ⟨hM, ⟨{
      toEquiv := b
      map_fun' := fun f ts ↦ rfl
      map_rel' := fun r _ ↦ r.elim
    }⟩⟩
  · rintro ⟨hM, ⟨e⟩⟩
    refine ⟨hM, ?_⟩
    have hEq : (e : CF.Universe → M) = CF.evalTerm S :=
      CF.eq_evalTerm_of_map_fun S e (fun f hf ts ↦ e.map_fun' ⟨f, hf⟩ ts)
    rw [← hEq]
    exact e.toEquiv.bijective

/-- If `CF` contains no constant symbols, then `HU(CF)` is empty and `H(CF)` is inconsistent
(`main.tex:143`). -/
theorem not_satisfiesHerbrandAxiom_of_no_constants {CF : FunVocab L}
    (hno : ∀ c : L.Constants, ¬ CF.funMem c) {M : Type w} (S : L.Structure M) :
    ¬ CF.SatisfiesHerbrandAxiom S := by
  rw [satisfiesHerbrandAxiom_iff_bijective_eval]
  rintro ⟨⟨m⟩, _, hsurj⟩
  obtain ⟨t, _⟩ := hsurj m
  have hne : Nonempty CF.Universe := ⟨t⟩
  obtain ⟨c, hc⟩ := (CF.nonempty_universe_iff).mp hne
  exact hno c hc

/-- Invariance of `H(CF)` under isomorphism relative to any subvocabulary containing `CF`
(`main.tex:117`). -/
theorem satisfiesHerbrandAxiom_iso_iff {CF : FunVocab L} {V : SubVocab L}
    (hCF : CF.toSubVocab ≤ V) {M : Type w} {N : Type w'}
    {S₁ : L.Structure M} {S₂ : L.Structure N} (hiso : V.IsoOn S₁ S₂) :
    CF.SatisfiesHerbrandAxiom S₁ ↔ CF.SatisfiesHerbrandAxiom S₂ := by
  rw [SubVocab.isoOn_iff_exists_equiv] at hiso
  obtain ⟨b, hf, _⟩ := hiso
  have hcomm : b ∘ CF.evalTerm S₁ = CF.evalTerm S₂ := by
    refine CF.eq_evalTerm_of_map_fun S₂ (b ∘ CF.evalTerm S₁) (fun f hfm ts ↦ ?_)
    change b (S₁.funMap f (CF.evalTerm S₁ ∘ ts)) = S₂.funMap f (b ∘ CF.evalTerm S₁ ∘ ts)
    exact hf f (hCF.1 f hfm) (CF.evalTerm S₁ ∘ ts)
  rw [satisfiesHerbrandAxiom_iff_bijective_eval, satisfiesHerbrandAxiom_iff_bijective_eval]
  constructor
  · rintro ⟨⟨m⟩, hbij⟩
    refine ⟨⟨b m⟩, ?_⟩
    rw [← hcomm]
    exact b.bijective.comp hbij
  · rintro ⟨⟨n⟩, hbij⟩
    refine ⟨⟨b.symm n⟩, ?_⟩
    have hcomp : CF.evalTerm S₁ = b.symm ∘ CF.evalTerm S₂ := by
      funext t
      rw [← hcomm]
      exact (b.symm_apply_apply _).symm
    rw [hcomp]
    exact b.symm.bijective.comp hbij

end FunVocab

/-! ## Formal Definitions, Rules, Parameters, and Dependency Graphs -/

/-- Set of all function symbols (tagged with their arity) occurring in a first-order term `t`. -/
def termFunSyms {L : FirstOrder.Language.{u, v}} {α : Type uα} :
    L.Term α → Set (Σ n, L.Functions n)
  | Term.var _ => ∅
  | Term.func f ts => insert ⟨_, f⟩ (⋃ i, termFunSyms (ts i))

@[simp]
theorem termFunSyms_var {L : FirstOrder.Language.{u, v}} {α : Type uα} (x : α) :
    termFunSyms (Term.var x : L.Term α) = ∅ := by
  rfl

@[simp]
theorem termFunSyms_func {L : FirstOrder.Language.{u, v}} {α : Type uα} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    termFunSyms (Term.func f ts) = insert ⟨n, f⟩ (⋃ i, termFunSyms (ts i)) := by
  rfl

/-- Term realization depends only on the interpretations of function symbols occurring in `t`. -/
theorem term_realize_eq_of_agrees {L : FirstOrder.Language.{u, v}} {α : Type uα}
    {M : Type w} {S₁ S₂ : L.Structure M} (t : L.Term α) (v : α → M)
    (h : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ termFunSyms t →
      ∀ xs : Fin n → M, S₁.funMap f xs = S₂.funMap f xs) :
    @Term.realize L M S₁ α v t = @Term.realize L M S₂ α v t := by
  induction t with
  | var x => rfl
  | @func l f ts ih =>
    simp only [Term.realize]
    have hf : S₁.funMap f (fun i ↦ @Term.realize L M S₁ α v (ts i)) =
        S₂.funMap f (fun i ↦ @Term.realize L M S₁ α v (ts i)) :=
      h f (Set.mem_insert _ _) _
    rw [hf]
    congr 1
    funext i
    exact ih i (fun g hg xs ↦ h g (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hg⟩)) xs)

/-- Term realization commutes with any map preserving the function symbols occurring in `t`. -/
theorem term_realize_map_of_equiv {L : FirstOrder.Language.{u, v}} {α : Type uα}
    {M : Type w} {N : Type w'} {S₁ : L.Structure M} {S₂ : L.Structure N}
    (b : M → N) (t : L.Term α) (v : α → M)
    (h : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ termFunSyms t →
      ∀ xs : Fin n → M, b (S₁.funMap f xs) = S₂.funMap f (b ∘ xs)) :
    b (@Term.realize L M S₁ α v t) = @Term.realize L N S₂ α (b ∘ v) t := by
  induction t with
  | var x => rfl
  | @func l f ts ih =>
    simp only [Term.realize]
    rw [h f (Set.mem_insert _ _)]
    congr 1
    funext i
    exact ih i (fun g hg xs ↦ h g (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hg⟩)) xs)

/-- A relational atomic formula `P(t₁, …, tₖ)` over language `L` and variable type `α`
(Definition 2.5, `main.tex:186–188`). -/
structure RelAtom (L : FirstOrder.Language.{u, v}) (α : Type uα) : Type (max u v uα) where
  /-- Arity `k` of the predicate symbol. -/
  arity : ℕ
  /-- Predicate symbol `P` of arity `k`. -/
  rel : L.Relations arity
  /-- Argument terms `t₁, …, tₖ`. -/
  args : Fin arity → L.Term α

namespace RelAtom

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-- The sigma-packed predicate symbol `⟨arity, rel⟩` of a relational atom. -/
@[expose]
def pred (a : RelAtom L α) : Σ n, L.Relations n :=
  ⟨a.arity, a.rel⟩

@[simp]
theorem pred_mk {n : ℕ} (r : L.Relations n) (args : Fin n → L.Term α) :
    (RelAtom.mk n r args).pred = ⟨n, r⟩ := by
  rfl

/-- Function symbols occurring in the argument terms of `a`. -/
def funSyms (a : RelAtom L α) : Set (Σ n, L.Functions n) :=
  ⋃ i, termFunSyms (a.args i)

/-- Membership in `a.funSyms`. -/
theorem mem_funSyms_iff {a : RelAtom L α} {f : Σ n, L.Functions n} :
    f ∈ a.funSyms ↔ ∃ i : Fin a.arity, f ∈ termFunSyms (a.args i) :=
  Set.mem_iUnion

/-- Satisfaction of a relational atom `P(t₁, …, tₖ)` in structure `S` under valuation `v`. -/
def Holds {M : Type w} (a : RelAtom L α) (S : L.Structure M) (v : α → M) : Prop :=
  S.RelMap a.rel (fun i ↦ @Term.realize L M S α v (a.args i))

/-- Characterization of `RelAtom.Holds`. -/
theorem holds_iff {M : Type w} (a : RelAtom L α) (S : L.Structure M) (v : α → M) :
    a.Holds S v ↔ S.RelMap a.rel (fun i ↦ @Term.realize L M S α v (a.args i)) :=
  Iff.rfl

/-- Translation of `a` into a `Mathlib` first-order formula `L.Formula α`. -/
def toFormula (a : RelAtom L α) : L.Formula α :=
  Relations.formula a.rel a.args

/-- Semantic fidelity: `RelAtom.Holds` agrees identically with `FirstOrder.Language.Formula.Realize`
on `a.toFormula`. -/
theorem holds_iff_realize_toFormula {M : Type w} (a : RelAtom L α) (S : L.Structure M)
    (v : α → M) :
    a.Holds S v ↔ @Formula.Realize L M S α a.toFormula v := by
  let _ := S
  change S.RelMap a.rel (fun i ↦ (a.args i).realize v) ↔
    (Relations.formula a.rel a.args).Realize v
  rw [Formula.realize_rel]

/-- `RelAtom.Holds` depends only on the symbols occurring in `a`. -/
theorem holds_iff_of_agrees {M : Type w} {S₁ S₂ : L.Structure M} (a : RelAtom L α) (v : α → M)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ a.funSyms →
      ∀ xs : Fin n → M, S₁.funMap f xs = S₂.funMap f xs)
    (hr : ∀ xs : Fin a.arity → M, S₁.RelMap a.rel xs ↔ S₂.RelMap a.rel xs) :
    a.Holds S₁ v ↔ a.Holds S₂ v := by
  rw [holds_iff, holds_iff]
  have hargs : (fun i ↦ @Term.realize L M S₁ α v (a.args i)) =
      (fun i ↦ @Term.realize L M S₂ α v (a.args i)) := by
    funext i
    exact term_realize_eq_of_agrees (a.args i) v
      (fun f hfm xs ↦ hf f (Set.mem_iUnion.mpr ⟨i, hfm⟩) xs)
  rw [hargs]
  exact hr _

/-- `RelAtom.Holds` is preserved by any map preserving the function and relation symbols of `a`. -/
theorem holds_map_iff {M : Type w} {N : Type w'} {S₁ : L.Structure M} {S₂ : L.Structure N}
    (b : M → N) (a : RelAtom L α) (v : α → M)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ a.funSyms →
      ∀ xs : Fin n → M, b (S₁.funMap f xs) = S₂.funMap f (b ∘ xs))
    (hr : ∀ xs : Fin a.arity → M, S₂.RelMap a.rel (b ∘ xs) ↔ S₁.RelMap a.rel xs) :
    a.Holds S₂ (b ∘ v) ↔ a.Holds S₁ v := by
  rw [holds_iff, holds_iff]
  have hargs : (fun i ↦ @Term.realize L N S₂ α (b ∘ v) (a.args i)) =
      b ∘ (fun i ↦ @Term.realize L M S₁ α v (a.args i)) := by
    funext i
    exact (term_realize_map_of_equiv b (a.args i) v
      (fun f hfm xs ↦ hf f (Set.mem_iUnion.mpr ⟨i, hfm⟩) xs)).symm
  rw [hargs]
  exact hr _

end RelAtom

/-- A body atom `B_i` of a definitional rule (Definition 2.5, `main.tex:186–188`):
either a relational atom `P(t₁, …, tₖ)`, truth `t`, falsity `f`, equality `s = t`, or
disequality `s ≠ t`. -/
inductive BodyAtom (L : FirstOrder.Language.{u, v}) (α : Type uα) : Type (max u v uα)
  /-- A standard relational atomic formula `P(t₁, …, tₖ)`. -/
  | rel (a : RelAtom L α) : BodyAtom L α
  /-- Truth constant `t`. -/
  | top : BodyAtom L α
  /-- Falsity constant `f`. -/
  | bot : BodyAtom L α
  /-- Equality atom `s = t`. -/
  | eq (t₁ t₂ : L.Term α) : BodyAtom L α
  /-- Disequality atom `s ≠ t`. -/
  | neq (t₁ t₂ : L.Term α) : BodyAtom L α

namespace BodyAtom

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-- Function symbols occurring in a body atom. -/
def funSyms : BodyAtom L α → Set (Σ n, L.Functions n)
  | .rel a => a.funSyms
  | .top => ∅
  | .bot => ∅
  | .eq t₁ t₂ => termFunSyms t₁ ∪ termFunSyms t₂
  | .neq t₁ t₂ => termFunSyms t₁ ∪ termFunSyms t₂

@[simp]
theorem funSyms_rel (a : RelAtom L α) : (BodyAtom.rel a).funSyms = a.funSyms := by rfl

@[simp]
theorem funSyms_top : (BodyAtom.top : BodyAtom L α).funSyms = ∅ := by rfl

@[simp]
theorem funSyms_bot : (BodyAtom.bot : BodyAtom L α).funSyms = ∅ := by rfl

@[simp]
theorem funSyms_eq (t₁ t₂ : L.Term α) :
    (BodyAtom.eq t₁ t₂).funSyms = termFunSyms t₁ ∪ termFunSyms t₂ := by rfl

@[simp]
theorem funSyms_neq (t₁ t₂ : L.Term α) :
    (BodyAtom.neq t₁ t₂).funSyms = termFunSyms t₁ ∪ termFunSyms t₂ := by rfl

/-- Predicate symbols occurring in a body atom. -/
def predSyms : BodyAtom L α → Set (Σ n, L.Relations n)
  | .rel a => {a.pred}
  | .top => ∅
  | .bot => ∅
  | .eq _ _ => ∅
  | .neq _ _ => ∅

@[simp]
theorem predSyms_rel (a : RelAtom L α) : (BodyAtom.rel a).predSyms = {a.pred} := by rfl

@[simp]
theorem predSyms_top : (BodyAtom.top : BodyAtom L α).predSyms = ∅ := by rfl

@[simp]
theorem predSyms_bot : (BodyAtom.bot : BodyAtom L α).predSyms = ∅ := by rfl

@[simp]
theorem predSyms_eq (t₁ t₂ : L.Term α) : (BodyAtom.eq t₁ t₂).predSyms = ∅ := by rfl

@[simp]
theorem predSyms_neq (t₁ t₂ : L.Term α) : (BodyAtom.neq t₁ t₂).predSyms = ∅ := by rfl

/-- Satisfaction of a body atom in structure `S` under valuation `v`. -/
def Holds {M : Type w} (b : BodyAtom L α) (S : L.Structure M) (v : α → M) : Prop :=
  match b with
  | .rel a => a.Holds S v
  | .top => True
  | .bot => False
  | .eq t₁ t₂ => @Term.realize L M S α v t₁ = @Term.realize L M S α v t₂
  | .neq t₁ t₂ => @Term.realize L M S α v t₁ ≠ @Term.realize L M S α v t₂

@[simp]
theorem holds_rel {M : Type w} (a : RelAtom L α) (S : L.Structure M) (v : α → M) :
    (BodyAtom.rel a).Holds S v = a.Holds S v := by
  rfl

@[simp]
theorem holds_top {M : Type w} (S : L.Structure M) (v : α → M) :
    (BodyAtom.top : BodyAtom L α).Holds S v = True := by
  rfl

@[simp]
theorem holds_bot {M : Type w} (S : L.Structure M) (v : α → M) :
    (BodyAtom.bot : BodyAtom L α).Holds S v = False := by
  rfl

@[simp]
theorem holds_eq {M : Type w} (t₁ t₂ : L.Term α) (S : L.Structure M) (v : α → M) :
    (BodyAtom.eq t₁ t₂).Holds S v =
      (@Term.realize L M S α v t₁ = @Term.realize L M S α v t₂) := by
  rfl

@[simp]
theorem holds_neq {M : Type w} (t₁ t₂ : L.Term α) (S : L.Structure M) (v : α → M) :
    (BodyAtom.neq t₁ t₂).Holds S v =
      (@Term.realize L M S α v t₁ ≠ @Term.realize L M S α v t₂) := by
  rfl

/-- Translation of a body atom into a `Mathlib` first-order formula `L.Formula α`. -/
def toFormula : BodyAtom L α → L.Formula α
  | .rel a => a.toFormula
  | .top => ⊤
  | .bot => ⊥
  | .eq t₁ t₂ => t₁.equal t₂
  | .neq t₁ t₂ => (t₁.equal t₂).not

/-- Semantic fidelity: `BodyAtom.Holds` agrees identically with `Formula.Realize` on `toFormula`. -/
theorem holds_iff_realize_toFormula {M : Type w} (b : BodyAtom L α) (S : L.Structure M)
    (v : α → M) :
    b.Holds S v ↔ @Formula.Realize L M S α b.toFormula v := by
  let _ := S
  cases b with
  | rel a => exact a.holds_iff_realize_toFormula S v
  | top => simp [toFormula]
  | bot => simp [toFormula]
  | eq t₁ t₂ =>
    change t₁.realize v = t₂.realize v ↔ (t₁.equal t₂).Realize v
    rw [Formula.realize_equal]
  | neq t₁ t₂ =>
    change t₁.realize v ≠ t₂.realize v ↔ (t₁.equal t₂).not.Realize v
    rw [Formula.realize_not, Formula.realize_equal]

/-- Positive monotonicity of body atoms: keeping functions fixed and enlarging relations preserves
satisfaction of every body atom. -/
theorem Holds.mono_rel {M : Type w} {S₁ S₂ : L.Structure M} {b : BodyAtom L α} {v : α → M}
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ b.funSyms →
      ∀ xs : Fin n → M, S₁.funMap f xs = S₂.funMap f xs)
    (hr : ∀ {n} (r : L.Relations n), ⟨n, r⟩ ∈ b.predSyms →
      ∀ xs : Fin n → M, S₁.RelMap r xs → S₂.RelMap r xs)
    (hb : b.Holds S₁ v) : b.Holds S₂ v := by
  cases b with
  | rel a =>
    rw [holds_rel, RelAtom.holds_iff] at hb ⊢
    have hargs : (fun i ↦ @Term.realize L M S₁ α v (a.args i)) =
        (fun i ↦ @Term.realize L M S₂ α v (a.args i)) := by
      funext i
      exact term_realize_eq_of_agrees (a.args i) v
        (fun f hfm xs ↦ hf f (Set.mem_iUnion.mpr ⟨i, hfm⟩) xs)
    rw [← hargs]
    exact hr a.rel rfl _ hb
  | top => trivial
  | bot => exact hb.elim
  | eq t₁ t₂ =>
    have h1 := term_realize_eq_of_agrees t₁ v (fun f hfm xs ↦ hf f (Or.inl hfm) xs)
    have h2 := term_realize_eq_of_agrees t₂ v (fun f hfm xs ↦ hf f (Or.inr hfm) xs)
    rw [holds_eq] at hb ⊢
    rw [← h1, ← h2]
    exact hb
  | neq t₁ t₂ =>
    have h1 := term_realize_eq_of_agrees t₁ v (fun f hfm xs ↦ hf f (Or.inl hfm) xs)
    have h2 := term_realize_eq_of_agrees t₂ v (fun f hfm xs ↦ hf f (Or.inr hfm) xs)
    rw [holds_neq] at hb ⊢
    rw [← h1, ← h2]
    exact hb

/-- `BodyAtom.Holds` depends only on the symbols occurring in `b`. -/
theorem holds_iff_of_agrees {M : Type w} {S₁ S₂ : L.Structure M} (b : BodyAtom L α) (v : α → M)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ b.funSyms →
      ∀ xs : Fin n → M, S₁.funMap f xs = S₂.funMap f xs)
    (hr : ∀ {n} (r : L.Relations n), ⟨n, r⟩ ∈ b.predSyms →
      ∀ xs : Fin n → M, S₁.RelMap r xs ↔ S₂.RelMap r xs) :
    b.Holds S₁ v ↔ b.Holds S₂ v :=
  ⟨Holds.mono_rel hf (fun r hrm xs ↦ (hr r hrm xs).mp),
   Holds.mono_rel (fun f hfm xs ↦ (hf f hfm xs).symm) (fun r hrm xs ↦ (hr r hrm xs).mpr)⟩

/-- `BodyAtom.Holds` is preserved by any injective map preserving the symbols occurring in `b`. -/
theorem holds_map_iff {M : Type w} {N : Type w'} {S₁ : L.Structure M} {S₂ : L.Structure N}
    (b : M → N) (hb_inj : Function.Injective b) (atom : BodyAtom L α) (v : α → M)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ atom.funSyms →
      ∀ xs : Fin n → M, b (S₁.funMap f xs) = S₂.funMap f (b ∘ xs))
    (hr : ∀ {n} (r : L.Relations n), ⟨n, r⟩ ∈ atom.predSyms →
      ∀ xs : Fin n → M, S₂.RelMap r (b ∘ xs) ↔ S₁.RelMap r xs) :
    atom.Holds S₂ (b ∘ v) ↔ atom.Holds S₁ v := by
  cases atom with
  | rel a =>
    exact a.holds_map_iff b v hf (hr a.rel rfl)
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    have h1 := term_realize_map_of_equiv b t₁ v (fun f hfm xs ↦ hf f (Or.inl hfm) xs)
    have h2 := term_realize_map_of_equiv b t₂ v (fun f hfm xs ↦ hf f (Or.inr hfm) xs)
    rw [holds_eq, holds_eq, ← h1, ← h2]
    exact hb_inj.eq_iff
  | neq t₁ t₂ =>
    have h1 := term_realize_map_of_equiv b t₁ v (fun f hfm xs ↦ hf f (Or.inl hfm) xs)
    have h2 := term_realize_map_of_equiv b t₂ v (fun f hfm xs ↦ hf f (Or.inr hfm) xs)
    rw [holds_neq, holds_neq, ← h1, ← h2]
    exact hb_inj.ne_iff

end BodyAtom

/-- A definitional rule `A ← B₁, …, Bₙ` (Definition 2.5, `main.tex:186–188`), where `head` is a
relational atomic formula and `body` is a finite list of body atoms. All variables are implicitly
universally quantified. -/
@[ext]
structure DefRule (L : FirstOrder.Language.{u, v}) (α : Type uα) : Type (max u v uα) where
  /-- Head relational atom `A`. -/
  head : RelAtom L α
  /-- Body atoms `B₁, …, Bₙ` (empty list `[]` represents a fact `A ←`). -/
  body : List (BodyAtom L α)

namespace DefRule

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-- Function symbols occurring anywhere in the rule `r`. -/
def funSyms (r : DefRule L α) : Set (Σ n, L.Functions n) :=
  r.head.funSyms ∪ ⋃ b ∈ r.body, b.funSyms

/-- Membership in `r.funSyms`. -/
theorem mem_funSyms_iff {r : DefRule L α} {f : Σ n, L.Functions n} :
    f ∈ r.funSyms ↔ f ∈ r.head.funSyms ∨ ∃ b ∈ r.body, f ∈ b.funSyms := by
  simp only [funSyms, Set.mem_union, Set.mem_iUnion, exists_prop]

/-- Predicate symbols occurring in the body of the rule `r`. -/
def bodyPreds (r : DefRule L α) : Set (Σ n, L.Relations n) :=
  ⋃ b ∈ r.body, b.predSyms

/-- Membership in `r.bodyPreds`. -/
theorem mem_bodyPreds_iff {r : DefRule L α} {p : Σ n, L.Relations n} :
    p ∈ r.bodyPreds ↔ ∃ b ∈ r.body, p ∈ b.predSyms := by
  simp only [bodyPreds, Set.mem_iUnion, exists_prop]

/-- Satisfaction of a rule `r` at a specific variable assignment `v` as a material implication
`(∀ b ∈ r.body, b.Holds S v) → r.head.Holds S v`. -/
def HoldsAt {M : Type w} (r : DefRule L α) (S : L.Structure M) (v : α → M) : Prop :=
  (∀ b ∈ r.body, b.Holds S v) → r.head.Holds S v

/-- Characterization of `DefRule.HoldsAt`. -/
theorem holdsAt_iff {M : Type w} (r : DefRule L α) (S : L.Structure M) (v : α → M) :
    r.HoldsAt S v ↔ ((∀ b ∈ r.body, b.Holds S v) → r.head.Holds S v) :=
  Iff.rfl

/-- First-order satisfaction of a rule `r` in structure `S` (all variables universally
quantified). -/
def Holds {M : Type w} (r : DefRule L α) (S : L.Structure M) : Prop :=
  ∀ v : α → M, r.HoldsAt S v

/-- Characterization of `DefRule.Holds`. -/
theorem holds_iff {M : Type w} (r : DefRule L α) (S : L.Structure M) :
    r.Holds S ↔ ∀ v : α → M, (∀ b ∈ r.body, b.Holds S v) → r.head.Holds S v :=
  Iff.rfl

/-- Translation of the body of `r` into a conjunction formula `B₁ ∧ … ∧ Bₙ` in `L.Formula α`. -/
def bodyFormula (r : DefRule L α) : L.Formula α :=
  r.body.foldr (fun b acc ↦ b.toFormula ⊓ acc) ⊤

/-- Semantic fidelity for the body conjunction formula. -/
theorem realize_bodyFormula_iff {M : Type w} (r : DefRule L α) (S : L.Structure M) (v : α → M) :
    @Formula.Realize L M S α r.bodyFormula v ↔ ∀ b ∈ r.body, b.Holds S v := by
  let _ := S
  unfold bodyFormula
  generalize r.body = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldr_cons, Formula.realize_inf, List.mem_cons, forall_eq_or_imp]
    rw [b.holds_iff_realize_toFormula S v]
    exact and_congr_right fun _ ↦ ih

/-- Translation of a definitional rule `A ← B₁, …, Bₙ` into the material-implication formula
`(B₁ ∧ … ∧ Bₙ) → A` in `L.Formula α`. -/
def toFormula (r : DefRule L α) : L.Formula α :=
  r.bodyFormula.imp r.head.toFormula

/-- Semantic fidelity: `r.Holds S` holds iff every variable assignment realizes `r.toFormula`
in `Mathlib.ModelTheory.Semantics`. -/
theorem holds_iff_forall_realize_toFormula {M : Type w} (r : DefRule L α) (S : L.Structure M) :
    r.Holds S ↔ ∀ v : α → M, @Formula.Realize L M S α r.toFormula v := by
  let _ := S
  refine forall_congr' fun v ↦ ?_
  change ((∀ b ∈ r.body, b.Holds S v) → r.head.Holds S v) ↔
    (r.bodyFormula.imp r.head.toFormula).Realize v
  rw [Formula.realize_imp, r.realize_bodyFormula_iff S v, r.head.holds_iff_realize_toFormula S v]

/-- `DefRule.Holds` depends only on the symbols occurring in `r`. -/
theorem holds_iff_of_agrees {M : Type w} {S₁ S₂ : L.Structure M} (r : DefRule L α)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ r.funSyms →
      ∀ xs : Fin n → M, S₁.funMap f xs = S₂.funMap f xs)
    (hr : ∀ {n} (p : L.Relations n), (⟨n, p⟩ = r.head.pred ∨ ⟨n, p⟩ ∈ r.bodyPreds) →
      ∀ xs : Fin n → M, S₁.RelMap p xs ↔ S₂.RelMap p xs) :
    r.Holds S₁ ↔ r.Holds S₂ := by
  refine forall_congr' fun v ↦ ?_
  rw [holdsAt_iff, holdsAt_iff]
  have hhead : r.head.Holds S₁ v ↔ r.head.Holds S₂ v :=
    r.head.holds_iff_of_agrees v
      (fun f hfm xs ↦ hf f (r.mem_funSyms_iff.mpr (Or.inl hfm)) xs)
      (hr r.head.rel (Or.inl rfl))
  have hbody : (∀ b ∈ r.body, b.Holds S₁ v) ↔ (∀ b ∈ r.body, b.Holds S₂ v) := by
    refine forall₂_congr fun b hb ↦ b.holds_iff_of_agrees v
      (fun f hfm xs ↦ hf f (r.mem_funSyms_iff.mpr (Or.inr ⟨b, hb, hfm⟩)) xs)
      (fun p hpm xs ↦ hr p (Or.inr (r.mem_bodyPreds_iff.mpr ⟨b, hb, hpm⟩)) xs)
  rw [hhead, hbody]

/-- `DefRule.Holds` is preserved under any bijection preserving the symbols occurring in `r`. -/
theorem holds_map_iff {M : Type w} {N : Type w'} {S₁ : L.Structure M} {S₂ : L.Structure N}
    (b : M ≃ N) (r : DefRule L α)
    (hf : ∀ {n} (f : L.Functions n), ⟨n, f⟩ ∈ r.funSyms →
      ∀ xs : Fin n → M, b (S₁.funMap f xs) = S₂.funMap f (b ∘ xs))
    (hr : ∀ {n} (p : L.Relations n), (⟨n, p⟩ = r.head.pred ∨ ⟨n, p⟩ ∈ r.bodyPreds) →
      ∀ xs : Fin n → M, S₂.RelMap p (b ∘ xs) ↔ S₁.RelMap p xs) :
    r.Holds S₂ ↔ r.Holds S₁ := by
  constructor
  · intro hS₂ v
    have h1 := hS₂ (b ∘ v)
    rw [holdsAt_iff] at h1 ⊢
    intro hbody
    have hbody₂ : ∀ a ∈ r.body, a.Holds S₂ (b ∘ v) := fun a ha ↦
      (a.holds_map_iff b b.injective v
        (fun f hfm xs ↦ hf f (r.mem_funSyms_iff.mpr (Or.inr ⟨a, ha, hfm⟩)) xs)
        (fun p hpm xs ↦ hr p (Or.inr (r.mem_bodyPreds_iff.mpr ⟨a, ha, hpm⟩)) xs)).mpr (hbody a ha)
    exact (r.head.holds_map_iff b v
      (fun f hfm xs ↦ hf f (r.mem_funSyms_iff.mpr (Or.inl hfm)) xs)
      (hr r.head.rel (Or.inl rfl))).mp (h1 hbody₂)
  · intro hS₁ v
    have hv : v = b ∘ (b.symm ∘ v) := by
      funext x
      exact (b.apply_symm_apply (v x)).symm
    rw [hv, holdsAt_iff]
    intro hbody₂
    have hbody₁ : ∀ a ∈ r.body, a.Holds S₁ (b.symm ∘ v) := fun a ha ↦
      (a.holds_map_iff b b.injective (b.symm ∘ v)
        (fun f hfm xs ↦ hf f (r.mem_funSyms_iff.mpr (Or.inr ⟨a, ha, hfm⟩)) xs)
        (fun p hpm xs ↦ hr p (Or.inr (r.mem_bodyPreds_iff.mpr ⟨a, ha, hpm⟩)) xs)).mp (hbody₂ a ha)
    exact (r.head.holds_map_iff b (b.symm ∘ v)
      (fun f hfm xs ↦ hf f (r.mem_funSyms_iff.mpr (Or.inl hfm)) xs)
      (hr r.head.rel (Or.inl rfl))).mpr (hS₁ (b.symm ∘ v) hbody₁)

end DefRule

/-- Definition 2.5 (`main.tex:185–189`): A *formal definition* `D` is a non-empty set of
definitional rules `A ← B₁, …, Bₙ`. -/
@[ext]
structure FormalDef (L : FirstOrder.Language.{u, v}) (α : Type uα) : Type (max u v uα) where
  /-- The set of definitional rules comprising `D`. -/
  rules : Set (DefRule L α)
  /-- `D` is non-empty (`main.tex:186`). -/
  nonempty : rules.Nonempty

namespace FormalDef

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-- `Def(D)`: the set of predicate symbols defined by `D`, i.e., occurring in the head of
some rule in `D` (Definition 2.5, `main.tex:188–189`). -/
def defPreds (D : FormalDef L α) : Set (Σ n, L.Relations n) :=
  { p | ∃ r ∈ D.rules, r.head.pred = p }

/-- Membership in `D.defPreds`. -/
theorem mem_defPreds_iff {D : FormalDef L α} {p : Σ n, L.Relations n} :
    p ∈ D.defPreds ↔ ∃ r ∈ D.rules, r.head.pred = p :=
  Iff.rfl

/-- Function symbols occurring in `D`; every such symbol is a parameter of `D`. -/
def paramFuns (D : FormalDef L α) : Set (Σ n, L.Functions n) :=
  ⋃ r ∈ D.rules, r.funSyms

/-- Membership in `D.paramFuns`. -/
theorem mem_paramFuns_iff {D : FormalDef L α} {f : Σ n, L.Functions n} :
    f ∈ D.paramFuns ↔ ∃ r ∈ D.rules, f ∈ r.funSyms := by
  simp only [paramFuns, Set.mem_iUnion, exists_prop]

/-- Parameter predicate symbols of `D`: predicate symbols occurring in the body of some rule
of `D` that are not defined by `D` (Definition 2.5, `main.tex:188–189`). -/
def paramRels (D : FormalDef L α) : Set (Σ n, L.Relations n) :=
  { p | (∃ r ∈ D.rules, p ∈ r.bodyPreds) ∧ p ∉ D.defPreds }

/-- Membership in `D.paramRels`. -/
theorem mem_paramRels_iff {D : FormalDef L α} {p : Σ n, L.Relations n} :
    p ∈ D.paramRels ↔ (∃ r ∈ D.rules, p ∈ r.bodyPreds) ∧ p ∉ D.defPreds :=
  Iff.rfl

/-- `Param(D)` as a subvocabulary of `L`: all function symbols occurring in `D` together with all
predicate symbols occurring in rule bodies of `D` that are not in `Def(D)`. -/
def paramVocab (D : FormalDef L α) : SubVocab L where
  funMem {n} f := ⟨n, f⟩ ∈ D.paramFuns
  relMem {n} r := ⟨n, r⟩ ∈ D.paramRels

@[simp]
theorem paramVocab_funMem (D : FormalDef L α) {n : ℕ} (f : L.Functions n) :
    D.paramVocab.funMem f = (⟨n, f⟩ ∈ D.paramFuns) := by rfl

@[simp]
theorem paramVocab_relMem (D : FormalDef L α) {n : ℕ} (r : L.Relations n) :
    D.paramVocab.relMem r = (⟨n, r⟩ ∈ D.paramRels) := by rfl

/-- The full subvocabulary of symbols occurring in `D` (`Param(D) ∪ Def(D)`). -/
def vocab (D : FormalDef L α) : SubVocab L where
  funMem {n} f := ⟨n, f⟩ ∈ D.paramFuns
  relMem {n} r := ⟨n, r⟩ ∈ D.defPreds ∨ ⟨n, r⟩ ∈ D.paramRels

@[simp]
theorem vocab_funMem (D : FormalDef L α) {n : ℕ} (f : L.Functions n) :
    D.vocab.funMem f = (⟨n, f⟩ ∈ D.paramFuns) := by rfl

@[simp]
theorem vocab_relMem (D : FormalDef L α) {n : ℕ} (r : L.Relations n) :
    D.vocab.relMem r = (⟨n, r⟩ ∈ D.defPreds ∨ ⟨n, r⟩ ∈ D.paramRels) := by rfl

/-- The parameter function symbols of `D` as a `FunVocab L`. -/
def paramFunVocab (D : FormalDef L α) : FunVocab L where
  funMem {n} f := ⟨n, f⟩ ∈ D.paramFuns

@[simp]
theorem paramFunVocab_funMem (D : FormalDef L α) {n : ℕ} (f : L.Functions n) :
    D.paramFunVocab.funMem f = (⟨n, f⟩ ∈ D.paramFuns) := by rfl

/-- `Param(D)` is contained in `vocab D`. -/
theorem paramVocab_le_vocab (D : FormalDef L α) : D.paramVocab ≤ D.vocab :=
  ⟨fun _ hf ↦ hf, fun _ hr ↦ Or.inr hr⟩

/-- Every predicate symbol occurring in the body of a rule in `D` belongs to `vocab D`. -/
theorem bodyPred_mem_vocab {D : FormalDef L α} {r : DefRule L α} (hr : r ∈ D.rules)
    {n : ℕ} {p : L.Relations n} (hp : ⟨n, p⟩ ∈ r.bodyPreds) :
    D.vocab.relMem p := by
  by_cases hdef : ⟨n, p⟩ ∈ D.defPreds
  · exact Or.inl hdef
  · exact Or.inr ⟨⟨r, hr, hp⟩, hdef⟩

/-- Definition 2.6, Footnote 4 (`main.tex:192`): The dependency graph of `D` consists of pairs
`(P, Q)` of predicate symbols such that `Q` appears in the head and `P` in the body of a rule
in `D`. -/
def DepEdge (D : FormalDef L α) (p q : Σ n, L.Relations n) : Prop :=
  ∃ r ∈ D.rules, r.head.pred = q ∧ p ∈ r.bodyPreds

/-- Characterization of `DepEdge`. -/
theorem depEdge_iff {D : FormalDef L α} {p q : Σ n, L.Relations n} :
    D.DepEdge p q ↔ ∃ r ∈ D.rules, r.head.pred = q ∧ p ∈ r.bodyPreds :=
  Iff.rfl

/-- Definition 2.6 (`main.tex:192–194`): A formal definition `D` is *inductive* if its
dependency graph contains a cycle (a non-empty directed path from some predicate to itself). -/
def IsInductive (D : FormalDef L α) : Prop :=
  ∃ p : Σ n, L.Relations n, Relation.TransGen (D.DepEdge) p p

/-- Characterization of `IsInductive`. -/
theorem isInductive_iff {D : FormalDef L α} :
    D.IsInductive ↔ ∃ p : Σ n, L.Relations n, Relation.TransGen (D.DepEdge) p p :=
  Iff.rfl

/-- First-order satisfaction `M ⊨_FO D` (`main.tex:224`): every rule in `D` holds as a
universally quantified material implication. -/
def SatisfiesFO (D : FormalDef L α) {M : Type w} (S : L.Structure M) : Prop :=
  ∀ r ∈ D.rules, r.Holds S

/-- Characterization of `SatisfiesFO`. -/
theorem satisfiesFO_iff {D : FormalDef L α} {M : Type w} {S : L.Structure M} :
    D.SatisfiesFO S ↔ ∀ r ∈ D.rules, r.Holds S :=
  Iff.rfl

/-- `SatisfiesFO D` depends only on the symbols in `D.vocab`. -/
theorem satisfiesFO_iff_of_agrees {D : FormalDef L α} {M : Type w} {S₁ S₂ : L.Structure M}
    (h : D.vocab.AgreesOn S₁ S₂) : D.SatisfiesFO S₁ ↔ D.SatisfiesFO S₂ := by
  refine forall₂_congr fun r hr ↦ r.holds_iff_of_agrees
    (fun f hfm xs ↦ h.1 f (Set.mem_biUnion hr hfm) xs)
    (fun p hpm xs ↦ h.2 p ?_ xs)
  rcases hpm with hhead | hbody
  · exact Or.inl ⟨r, hr, hhead.symm⟩
  · exact D.bodyPred_mem_vocab hr hbody

/-- `SatisfiesFO D` is invariant under isomorphism relative to any subvocabulary containing
`D.vocab`. -/
theorem satisfiesFO_iso_iff {D : FormalDef L α} {V : SubVocab L} (hV : D.vocab ≤ V)
    {M : Type w} {N : Type w'} {S₁ : L.Structure M} {S₂ : L.Structure N}
    (hiso : V.IsoOn S₁ S₂) : D.SatisfiesFO S₁ ↔ D.SatisfiesFO S₂ := by
  rw [SubVocab.isoOn_iff_exists_equiv] at hiso
  obtain ⟨b, hf, hr⟩ := hiso
  refine (forall₂_congr fun r hrm ↦ ?_).symm
  refine r.holds_map_iff b
    (fun f hfm xs ↦ hf f (hV.1 f (Set.mem_biUnion hrm hfm)) xs)
    (fun p hpm xs ↦ hr p (hV.2 p ?_) xs)
  rcases hpm with hhead | hbody
  · exact Or.inl ⟨r, hrm, hhead.symm⟩
  · exact D.bodyPred_mem_vocab hrm hbody

/-- Definition 2.7 (`\label{def-sat}`, `main.tex:227–229`): A first-order structure `S` on `M`
satisfies `D` in `L_D` (`M ⊨_D D`) if `M ⊨_FO D` and for every structure `S'` on the same
universe `M` agreeing with `S` on `Param(D)` such that `S' ⊨_FO D`, we have `p^S ⊆ p^{S'}`
for every defined predicate `p ∈ Def(D)`. -/
def SatisfiesDef (D : FormalDef L α) {M : Type w} (S : L.Structure M) : Prop :=
  D.SatisfiesFO S ∧
    ∀ (S' : L.Structure M), D.paramVocab.AgreesOn S S' → D.SatisfiesFO S' →
      ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds →
        ∀ xs : Fin n → M, S.RelMap p xs → S'.RelMap p xs

/-- Characterization of `SatisfiesDef`: `S` satisfies `D` iff `S` satisfies `FO(D)` and is minimal
on `Def(D)` among all `FO(D)`-models on `M` with the same `Param(D)`-interpretation. -/
theorem satisfiesDef_iff {D : FormalDef L α} {M : Type w} {S : L.Structure M} :
    D.SatisfiesDef S ↔
      D.SatisfiesFO S ∧
        ∀ (S' : L.Structure M), D.paramVocab.AgreesOn S S' → D.SatisfiesFO S' →
          ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds →
            ∀ xs : Fin n → M, S.RelMap p xs → S'.RelMap p xs :=
  Iff.rfl

/-- Every model of `D` in `L_D` satisfies `FO(D)`. -/
theorem SatisfiesDef.satisfiesFO {D : FormalDef L α} {M : Type w} {S : L.Structure M}
    (h : D.SatisfiesDef S) : D.SatisfiesFO S :=
  h.1

/-- Minimality clause extracted from `SatisfiesDef`. -/
theorem SatisfiesDef.minimal {D : FormalDef L α} {M : Type w} {S : L.Structure M}
    (h : D.SatisfiesDef S) {S' : L.Structure M} (hparam : D.paramVocab.AgreesOn S S')
    (hfo : D.SatisfiesFO S') {n : ℕ} {p : L.Relations n} (hp : ⟨n, p⟩ ∈ D.defPreds)
    {xs : Fin n → M} (hxs : S.RelMap p xs) : S'.RelMap p xs :=
  h.2 S' hparam hfo p hp xs hxs

/-- `SatisfiesDef D` depends only on the symbols occurring in `D.vocab`. -/
theorem satisfiesDef_iff_of_agrees {D : FormalDef L α} {M : Type w} {S₁ S₂ : L.Structure M}
    (h : D.vocab.AgreesOn S₁ S₂) : D.SatisfiesDef S₁ ↔ D.SatisfiesDef S₂ := by
  have hparam : D.paramVocab.AgreesOn S₁ S₂ := h.mono D.paramVocab_le_vocab
  constructor
  · rintro ⟨hfo₁, hmin₁⟩
    refine ⟨(D.satisfiesFO_iff_of_agrees h).mp hfo₁, fun S' hS' hfo' n p hp xs hxs ↦ ?_⟩
    have hxs₁ : S₁.RelMap p xs := (h.2 p (Or.inl hp) xs).mpr hxs
    exact hmin₁ S' (hparam.trans hS') hfo' p hp xs hxs₁
  · rintro ⟨hfo₂, hmin₂⟩
    refine ⟨(D.satisfiesFO_iff_of_agrees h).mpr hfo₂, fun S' hS' hfo' n p hp xs hxs ↦ ?_⟩
    have hxs₂ : S₂.RelMap p xs := (h.2 p (Or.inl hp) xs).mp hxs
    exact hmin₂ S' (hparam.symm.trans hS') hfo' p hp xs hxs₂

/-- Clark completion satisfaction for a formal definition `D` (`main.tex:241`, Footnote
`foot-completion`): for every defined predicate `p ∈ Def(D)` and tuple `xs`, `p(xs)` holds in `S`
iff some rule in `D` with head `p(t₁, …, tₙ)` has a variable assignment matching `xs` whose body
all holds in `S`. -/
def SatisfiesClarkCompletion (D : FormalDef L α) {M : Type w} (S : L.Structure M) : Prop :=
  ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds → ∀ xs : Fin n → M,
    S.RelMap p xs ↔
      ∃ r ∈ D.rules, ∃ (h : r.head.pred = ⟨n, p⟩), ∃ v : α → M,
        (∀ b ∈ r.body, b.Holds S v) ∧
        (∀ i : Fin n,
          @Term.realize L M S α v
            (r.head.args (Fin.cast (congrArg Sigma.fst h).symm i)) = xs i)

/-- Characterization of `SatisfiesClarkCompletion`. -/
theorem satisfiesClarkCompletion_iff {D : FormalDef L α} {M : Type w} {S : L.Structure M} :
    D.SatisfiesClarkCompletion S ↔
      ∀ {n : ℕ} (p : L.Relations n), ⟨n, p⟩ ∈ D.defPreds → ∀ xs : Fin n → M,
        S.RelMap p xs ↔
          ∃ r ∈ D.rules, ∃ (h : r.head.pred = ⟨n, p⟩), ∃ v : α → M,
            (∀ b ∈ r.body, b.Holds S v) ∧
            (∀ i : Fin n,
              @Term.realize L M S α v
                (r.head.args (Fin.cast (congrArg Sigma.fst h).symm i)) = xs i) :=
  Iff.rfl

end FormalDef

end Papers.arxiv_2304_13430
