module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.PFilter

import Mathlib.Data.Set.Lattice.Image

/-!
# Arrow Structures, Implicative Structures, Arrow Algebras, and Nuclei (`arXiv:2308.14096v5`)

Core definitions and order-theoretic API for implicative structures, implicative algebras, arrow
structures, strong arrow algebras, arrow algebras, join compatibility, binary implicativity,
pointwise product structures, nuclei, locales, and intrinsic application/abstraction in Benno van
den Berg and Marcus Briet, *"Arrow algebras"* (`arXiv:2308.14096v5`), verified under standard Lean
axioms.

## Main declarations

- `ArrowStructure`, `ArrowStructure.kComb`, `ArrowStructure.sComb`, `ArrowStructure.aComb`,
  `ArrowStructure.unrestrictedAComb`, `ArrowStructure.IsSeparator`,
  `ArrowStructure.IsCompatibleWithJoins`, `ArrowStructure.IsBinaryImplicative`,
  `ArrowStructure.part`, `ArrowStructure.appSet`, `ArrowStructure.app`, `ArrowStructure.lam`,
  `ArrowStructure.pi`.
- `ArrowAlgebra`, `ArrowAlgebra.IsStrong`, `ArrowAlgebra.piPointwiseSep`,
  `ArrowAlgebra.piUniformSep`, `ArrowAlgebra.IsStrong.isSeparator_piUniformSep`,
  `ArrowAlgebra.IsNucleus`.
- `ImplicativeStructure`, `ImplicativeStructure.IsImplicativeSeparator`, `ImplicativeAlgebra`,
  `ImplicativeAlgebra.isStrong`, `ImplicativeAlgebra.exists_nontrivial_strong_arrowAlgebra`,
  `ImplicativeStructure.ofFrame`, `ImplicativeAlgebra.ofFramePFilter`.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex` (`arXiv:2308.14096v5`):
`{implstr}`, `{separator}`, `{implalgebra}`, `Locales`, `{arrowstr}`, `{separatorforarrowstr}`,
`{arrowalg}`, `{compwithjoins}`, `{nucleus}`, `{simplerdefinitionnotOK}` (`{strongarrowalgebra}`),
`{applicationinarrowstr}`, `{abstrinarrowstr}`, `{binaryimplicative}`, and pointwise powers `A^I`,
`S^I`, `S_I`. Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

universe u v w

/-! ### Arrow structures and complete-lattice API -/

/-- An arrow structure: a complete lattice `(A, ≤)` equipped with an implication `himp : A → A → A`
that is antitone in the first argument and monotone in the second argument. -/
structure ArrowStructure : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Complete lattice ordering on `carrier`. -/
  completeLattice : CompleteLattice carrier
  /-- Binary implication operation `a → b`. -/
  himp : carrier → carrier → carrier
  /-- Antitonicity in the antecedent: `a' ≤ a → (a → b) ≤ (a' → b)`. -/
  himp_anti_left' : ∀ ⦃a a' b : carrier⦄,
    completeLattice.le a' a → completeLattice.le (himp a b) (himp a' b)
  /-- Monotonicity in the consequent: `b ≤ b' → (a → b) ≤ (a → b')`. -/
  himp_mono_right' : ∀ ⦃a b b' : carrier⦄,
    completeLattice.le b b' → completeLattice.le (himp a b) (himp a b')

namespace ArrowStructure

section BasicOrder
variable (A : ArrowStructure.{u})

/-- Partial order `≤` on `A.carrier`. -/
def le (a b : A.carrier) : Prop := A.completeLattice.le a b

theorem le_def (a b : A.carrier) : A.le a b = A.completeLattice.le a b := by rfl

/-- Greatest element `⊤` in `A`. -/
def top : A.carrier := A.completeLattice.top

theorem top_def : A.top = A.completeLattice.top := by rfl

/-- Least element `⊥` in `A`. -/
def bot : A.carrier := A.completeLattice.bot

theorem bot_def : A.bot = A.completeLattice.bot := by rfl

/-- Binary meet `a ⊓ b` in `A`. -/
def inf (a b : A.carrier) : A.carrier := A.completeLattice.inf a b

theorem inf_def (a b : A.carrier) : A.inf a b = A.completeLattice.inf a b := by rfl

/-- Binary join `a ⊔ b` in `A`. -/
def sup (a b : A.carrier) : A.carrier := A.completeLattice.sup a b

theorem sup_def (a b : A.carrier) : A.sup a b = A.completeLattice.sup a b := by rfl

/-- Arbitrary infimum `⨅ B` of a set `B ⊆ A`. -/
def sInf (B : Set A.carrier) : A.carrier := A.completeLattice.sInf B

theorem sInf_def (B : Set A.carrier) : A.sInf B = A.completeLattice.sInf B := by rfl

/-- Arbitrary supremum `⨆ B` of a set `B ⊆ A`. -/
def sSup (B : Set A.carrier) : A.carrier := A.completeLattice.sSup B

theorem sSup_def (B : Set A.carrier) : A.sSup B = A.completeLattice.sSup B := by rfl

/-- Indexed infimum `⨅ i, f i` in `A`. -/
def iInf {ι : Sort*} (f : ι → A.carrier) : A.carrier :=
  @InfSet.sInf _ A.completeLattice.toInfSet (Set.range f)

theorem iInf_eq_sInf {ι : Sort*} (f : ι → A.carrier) :
    A.iInf f = A.sInf (Set.range f) := by rfl

/-- Indexed supremum `⨆ i, f i` in `A`. -/
def iSup {ι : Sort*} (f : ι → A.carrier) : A.carrier :=
  @SupSet.sSup _ A.completeLattice.toSupSet (Set.range f)

theorem iSup_def {ι : Sort*} (f : ι → A.carrier) :
    A.iSup f = @SupSet.sSup _ A.completeLattice.toSupSet (Set.range f) := by rfl

theorem iSup_eq_sSup {ι : Sort*} (f : ι → A.carrier) :
    A.iSup f = A.sSup (Set.range f) := by rfl

@[refl] theorem le_refl (a : A.carrier) : A.le a a :=
  let _ := A.completeLattice; _root_.le_refl a

theorem le_trans {a b c : A.carrier} (hab : A.le a b) (hbc : A.le b c) : A.le a c :=
  let _ := A.completeLattice; _root_.le_trans hab hbc

theorem le_antisymm {a b : A.carrier} (hab : A.le a b) (hba : A.le b a) : a = b :=
  let _ := A.completeLattice; _root_.le_antisymm hab hba

@[simp] theorem le_top (a : A.carrier) : A.le a A.top :=
  let _ := A.completeLattice; _root_.le_top

@[simp] theorem bot_le (a : A.carrier) : A.le A.bot a :=
  let _ := A.completeLattice; _root_.bot_le

theorem inf_le_left (a b : A.carrier) : A.le (A.inf a b) a :=
  let _ := A.completeLattice; _root_.inf_le_left

theorem inf_le_right (a b : A.carrier) : A.le (A.inf a b) b :=
  let _ := A.completeLattice; _root_.inf_le_right

theorem le_inf {a b c : A.carrier} (hab : A.le a b) (hac : A.le a c) :
    A.le a (A.inf b c) :=
  let _ := A.completeLattice; _root_.le_inf hab hac

@[simp, grind =] theorem le_inf_iff {a b c : A.carrier} :
    A.le a (A.inf b c) ↔ A.le a b ∧ A.le a c :=
  ⟨fun h ↦ ⟨A.le_trans h (A.inf_le_left b c), A.le_trans h (A.inf_le_right b c)⟩,
    fun h ↦ A.le_inf h.1 h.2⟩

theorem le_sup_left (a b : A.carrier) : A.le a (A.sup a b) :=
  let _ := A.completeLattice; _root_.le_sup_left

theorem le_sup_right (a b : A.carrier) : A.le b (A.sup a b) :=
  let _ := A.completeLattice; _root_.le_sup_right

theorem sup_le {a b c : A.carrier} (hac : A.le a c) (hbc : A.le b c) :
    A.le (A.sup a b) c :=
  let _ := A.completeLattice; _root_.sup_le hac hbc

@[simp, grind =] theorem sup_le_iff {a b c : A.carrier} :
    A.le (A.sup a b) c ↔ A.le a c ∧ A.le b c :=
  ⟨fun h ↦ ⟨A.le_trans (A.le_sup_left a b) h, A.le_trans (A.le_sup_right a b) h⟩,
    fun h ↦ A.sup_le h.1 h.2⟩

theorem sInf_le {B : Set A.carrier} {b : A.carrier} (hb : b ∈ B) : A.le (A.sInf B) b :=
  let _ := A.completeLattice; _root_.sInf_le hb

theorem le_sInf {a : A.carrier} {B : Set A.carrier} (h : ∀ b ∈ B, A.le a b) :
    A.le a (A.sInf B) :=
  let _ := A.completeLattice; _root_.le_sInf h

@[simp, grind =] theorem le_sInf_iff {a : A.carrier} {B : Set A.carrier} :
    A.le a (A.sInf B) ↔ ∀ b ∈ B, A.le a b :=
  ⟨fun h _ hb ↦ A.le_trans h (A.sInf_le hb), A.le_sInf⟩

theorem sInf_le_sInf {B₁ B₂ : Set A.carrier} (h : B₂ ⊆ B₁) : A.le (A.sInf B₁) (A.sInf B₂) :=
  let _ := A.completeLattice; _root_.sInf_le_sInf h

@[simp] theorem sInf_empty : A.sInf ∅ = A.top :=
  let _ := A.completeLattice; _root_.sInf_empty

theorem sInf_pair (a b : A.carrier) : A.sInf {a, b} = A.inf a b :=
  let _ := A.completeLattice; _root_.sInf_pair

theorem le_sSup {B : Set A.carrier} {b : A.carrier} (hb : b ∈ B) : A.le b (A.sSup B) :=
  let _ := A.completeLattice; _root_.le_sSup hb

theorem sSup_le {B : Set A.carrier} {a : A.carrier} (h : ∀ b ∈ B, A.le b a) :
    A.le (A.sSup B) a :=
  let _ := A.completeLattice; _root_.sSup_le h

@[simp, grind =] theorem sSup_le_iff {B : Set A.carrier} {a : A.carrier} :
    A.le (A.sSup B) a ↔ ∀ b ∈ B, A.le b a :=
  ⟨fun h _ hb ↦ A.le_trans (A.le_sSup hb) h, A.sSup_le⟩

theorem iInf_le {ι : Sort*} (f : ι → A.carrier) (i : ι) : A.le (A.iInf f) (f i) :=
  A.sInf_le ⟨i, rfl⟩

theorem le_iInf {ι : Sort*} {a : A.carrier} {f : ι → A.carrier} (h : ∀ i, A.le a (f i)) :
    A.le a (A.iInf f) :=
  A.le_sInf <| Set.forall_mem_range.mpr h

@[simp, grind =] theorem le_iInf_iff {ι : Sort*} {a : A.carrier} {f : ι → A.carrier} :
    A.le a (A.iInf f) ↔ ∀ i, A.le a (f i) :=
  ⟨fun h i ↦ A.le_trans h (A.iInf_le f i), A.le_iInf⟩

theorem iInf_mono {ι : Sort*} {f g : ι → A.carrier} (h : ∀ i, A.le (f i) (g i)) :
    A.le (A.iInf f) (A.iInf g) :=
  A.le_iInf fun i ↦ A.le_trans (A.iInf_le f i) (h i)

theorem iInf_le_of_le {ι : Sort*} {f : ι → A.carrier} (i : ι) {b : A.carrier}
    (hb : A.le (f i) b) : A.le (A.iInf f) b :=
  A.le_trans (A.iInf_le f i) hb

theorem iInf_inf {ι : Type*} (f g : ι → A.carrier) :
    (A.iInf fun i ↦ A.inf (f i) (g i)) = A.inf (A.iInf f) (A.iInf g) :=
  let _ := A.completeLattice; _root_.iInf_inf_eq

theorem le_iSup {ι : Sort*} (f : ι → A.carrier) (i : ι) : A.le (f i) (A.iSup f) :=
  A.le_sSup ⟨i, rfl⟩

theorem iSup_le {ι : Sort*} {f : ι → A.carrier} {a : A.carrier} (h : ∀ i, A.le (f i) a) :
    A.le (A.iSup f) a :=
  A.sSup_le <| Set.forall_mem_range.mpr h

@[simp, grind =] theorem iSup_le_iff {ι : Sort*} {f : ι → A.carrier} {a : A.carrier} :
    A.le (A.iSup f) a ↔ ∀ i, A.le (f i) a :=
  ⟨fun h i ↦ A.le_trans (A.le_iSup f i) h, A.iSup_le⟩

theorem sInf_image_eq_iInf {α : Type*} (s : Set α) (f : α → A.carrier) :
    A.sInf (f '' s) = A.iInf (fun x : s ↦ f x.1) := by
  let _ := A.completeLattice
  apply _root_.le_antisymm
  · refine _root_.le_sInf ?_; rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact _root_.sInf_le ⟨x, hx, rfl⟩
  · refine _root_.le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    exact _root_.sInf_le ⟨⟨x, hx⟩, rfl⟩

theorem himp_anti_left {a a' b : A.carrier} (h : A.le a' a) :
    A.le (A.himp a b) (A.himp a' b) := A.himp_anti_left' h

theorem himp_mono_right {a b b' : A.carrier} (h : A.le b b') :
    A.le (A.himp a b) (A.himp a b') := A.himp_mono_right' h

theorem himp_mono {a a' b b' : A.carrier} (ha : A.le a' a) (hb : A.le b b') :
    A.le (A.himp a b) (A.himp a' b') :=
  A.le_trans (A.himp_anti_left ha) (A.himp_mono_right hb)

/-- Monotonicity of implication into arbitrary infima: `a → ⨅ B ≤ ⨅ (a → b)`. -/
theorem himp_sInf_le (a : A.carrier) (B : Set A.carrier) :
    A.le (A.himp a (A.sInf B)) (A.sInf ((A.himp a) '' B)) := by
  refine A.le_sInf ?_
  rintro _ ⟨b, hb, rfl⟩
  exact A.himp_mono_right (A.sInf_le hb)

theorem himp_iInf_le {ι : Sort*} (a : A.carrier) (f : ι → A.carrier) :
    A.le (A.himp a (A.iInf f)) (A.iInf fun i ↦ A.himp a (f i)) :=
  A.le_iInf fun i ↦ A.himp_mono_right (A.iInf_le f i)

end BasicOrder

/-! ### Combinators `k`, `s`, `a`, separators, and structural properties -/

section Combinators
variable (A : ArrowStructure.{u})

/-- The combinator `k := ⨅ a b, a → (b → a)` in an arrow structure. -/
def kComb : A.carrier :=
  A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp a (A.himp b a)

theorem kComb_def :
    A.kComb = A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.himp a (A.himp b a) := by
  rfl

theorem kComb_le (a b : A.carrier) : A.le A.kComb (A.himp a (A.himp b a)) :=
  A.le_trans (A.iInf_le _ a) (A.iInf_le _ b)

/-- The combinator `s := ⨅ a b c, (a → b → c) → (a → b) → (a → c)` in an arrow structure. -/
def sComb : A.carrier :=
  A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦ A.iInf fun c : A.carrier ↦
    A.himp (A.himp a (A.himp b c)) (A.himp (A.himp a b) (A.himp a c))

theorem sComb_def :
    A.sComb = A.iInf fun a : A.carrier ↦ A.iInf fun b : A.carrier ↦
      A.iInf fun c : A.carrier ↦
        A.himp (A.himp a (A.himp b c)) (A.himp (A.himp a b) (A.himp a c)) := by rfl

theorem sComb_le (a b c : A.carrier) :
    A.le A.sComb (A.himp (A.himp a (A.himp b c)) (A.himp (A.himp a b) (A.himp a c))) :=
  A.le_trans (A.iInf_le _ a) (A.le_trans (A.iInf_le _ b) (A.iInf_le _ c))

/-- The arrow-algebra combinator `a := ⨅ x, B ⊆ Im(→), (⨅ b ∈ B, x → b) → x → ⨅ B`. -/
def aComb : A.carrier :=
  A.iInf fun x : A.carrier ↦
    A.iInf fun B : {B : Set A.carrier // ∀ b ∈ B, ∃ y z : A.carrier, A.himp y z = b} ↦
      A.himp (A.sInf ((A.himp x) '' B.1)) (A.himp x (A.sInf B.1))

theorem aComb_def :
    A.aComb = A.iInf fun x : A.carrier ↦
      A.iInf fun B : {B : Set A.carrier // ∀ b ∈ B, ∃ y z : A.carrier, A.himp y z = b} ↦
        A.himp (A.sInf ((A.himp x) '' B.1)) (A.himp x (A.sInf B.1)) := by rfl

theorem aComb_le (x : A.carrier) (B : Set A.carrier)
    (hB : ∀ b ∈ B, ∃ y z : A.carrier, A.himp y z = b) :
    A.le A.aComb (A.himp (A.sInf ((A.himp x) '' B)) (A.himp x (A.sInf B))) :=
  A.le_trans (A.iInf_le _ x) (A.iInf_le
    (fun C : {C : Set A.carrier // ∀ b ∈ C, ∃ y z : A.carrier, A.himp y z = b} ↦
      A.himp (A.sInf ((A.himp x) '' C.1)) (A.himp x (A.sInf C.1))) ⟨B, hB⟩)

theorem aComb_le_iInf {ι : Sort*} (x : A.carrier) (y z : ι → A.carrier) :
    A.le A.aComb (A.himp (A.iInf fun i ↦ A.himp x (A.himp (y i) (z i)))
      (A.himp x (A.iInf fun i ↦ A.himp (y i) (z i)))) := by
  let B : Set A.carrier := Set.range fun i ↦ A.himp (y i) (z i)
  have hB : ∀ b ∈ B, ∃ y' z' : A.carrier, A.himp y' z' = b := by
    rintro _ ⟨i, rfl⟩; exact ⟨y i, z i, rfl⟩
  have h1 : A.sInf ((A.himp x) '' B) = A.iInf fun i ↦ A.himp x (A.himp (y i) (z i)) := by
    refine A.le_antisymm (A.le_iInf fun i ↦ A.sInf_le ⟨_, ⟨i, rfl⟩, rfl⟩) (A.le_sInf ?_)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact A.iInf_le _ i
  have h2 : A.sInf B = A.iInf fun i ↦ A.himp (y i) (z i) := rfl
  rw [← h1, ← h2]; exact A.aComb_le x B hB

/-- Unrestricted combinator `a' := ⨅ a B, (⨅ b ∈ B, a → b) → (a → ⨅ B)` without requiring `B`
to lie in the image of `→` (`{simplerdefinitionnotOK}`). -/
def unrestrictedAComb : A.carrier :=
  A.iInf fun a : A.carrier ↦
    A.iInf fun B : Set A.carrier ↦
      A.himp (A.sInf ((A.himp a) '' B)) (A.himp a (A.sInf B))

theorem unrestrictedAComb_def :
    A.unrestrictedAComb =
      A.iInf fun a : A.carrier ↦
        A.iInf fun B : Set A.carrier ↦
          A.himp (A.sInf ((A.himp a) '' B)) (A.himp a (A.sInf B)) := by rfl

theorem unrestrictedAComb_le (a : A.carrier) (B : Set A.carrier) :
    A.le A.unrestrictedAComb (A.himp (A.sInf ((A.himp a) '' B)) (A.himp a (A.sInf B))) :=
  A.le_trans (A.iInf_le _ a) (A.iInf_le _ B)

/-- Order comparison `A.unrestrictedAComb ≤ A.aComb`. -/
theorem unrestrictedAComb_le_aComb : A.le A.unrestrictedAComb A.aComb := by
  rw [A.aComb_def, A.unrestrictedAComb_def]
  refine A.le_iInf fun a ↦ A.le_iInf fun ⟨B, _⟩ ↦ ?_
  exact A.le_trans (A.iInf_le _ a) (A.iInf_le _ B)

/-- A separator on an arrow structure `A`: an upward-closed subset closed under modus ponens and
containing `kComb`, `sComb`, and `aComb`. -/
def IsSeparator (S : Set A.carrier) : Prop :=
  (∀ ⦃a b : A.carrier⦄, a ∈ S → A.le a b → b ∈ S) ∧
    (∀ ⦃a b : A.carrier⦄, A.himp a b ∈ S → a ∈ S → b ∈ S) ∧
      A.kComb ∈ S ∧ A.sComb ∈ S ∧ A.aComb ∈ S

lemma isSeparator_def (S : Set A.carrier) :
    A.IsSeparator S =
      ((∀ ⦃a b : A.carrier⦄, a ∈ S → A.le a b → b ∈ S) ∧
        (∀ ⦃a b : A.carrier⦄, A.himp a b ∈ S → a ∈ S → b ∈ S) ∧
          A.kComb ∈ S ∧ A.sComb ∈ S ∧ A.aComb ∈ S) := by rfl

@[simp, grind =] theorem isSeparator_iff {S : Set A.carrier} :
    A.IsSeparator S ↔
      (∀ ⦃a b : A.carrier⦄, a ∈ S → A.le a b → b ∈ S) ∧
        (∀ ⦃a b : A.carrier⦄, A.himp a b ∈ S → a ∈ S → b ∈ S) ∧
          A.kComb ∈ S ∧ A.sComb ∈ S ∧ A.aComb ∈ S := by rfl

/-- Compatibility with joins: `(⨆ B) → a = ⨅ b ∈ B, (b → a)`. -/
def IsCompatibleWithJoins : Prop :=
  ∀ (a : A.carrier) (B : Set A.carrier), A.himp (A.sSup B) a = A.sInf ((fun b ↦ A.himp b a) '' B)

lemma isCompatibleWithJoins_def :
    A.IsCompatibleWithJoins =
      ∀ (a : A.carrier) (B : Set A.carrier),
        A.himp (A.sSup B) a = A.sInf ((fun b ↦ A.himp b a) '' B) := by rfl

@[simp, grind =] theorem isCompatibleWithJoins_iff :
    A.IsCompatibleWithJoins ↔
      ∀ (a : A.carrier) (B : Set A.carrier),
        A.himp (A.sSup B) a = A.sInf ((fun b ↦ A.himp b a) '' B) := by rfl

/-- Binary implicativity: `a → (b ⊓ b') = (a → b) ⊓ (a → b')`. -/
def IsBinaryImplicative : Prop :=
  ∀ a b b' : A.carrier, A.himp a (A.inf b b') = A.inf (A.himp a b) (A.himp a b')

lemma isBinaryImplicative_def :
    A.IsBinaryImplicative =
      ∀ a b b' : A.carrier, A.himp a (A.inf b b') = A.inf (A.himp a b) (A.himp a b') := by rfl

@[simp, grind =] theorem isBinaryImplicative_iff :
    A.IsBinaryImplicative ↔
      ∀ a b b' : A.carrier, A.himp a (A.inf b b') = A.inf (A.himp a b) (A.himp a b') := by rfl

end Combinators

/-! ### Intrinsic application and abstraction in an arrow structure -/

section AppAndLam
variable (A : ArrowStructure.{u})

/-- The application witness set `U_{a,b} = {x ∈ A | a ≤ b → x}` (`{applicationinarrowstr}`). -/
def appSet (a b : A.carrier) : Set A.carrier :=
  { x : A.carrier | A.le a (A.himp b x) }

theorem appSet_def (a b : A.carrier) :
    A.appSet a b = { x : A.carrier | A.le a (A.himp b x) } := by rfl

@[simp, grind =] theorem mem_appSet_iff {a b x : A.carrier} :
    x ∈ A.appSet a b ↔ A.le a (A.himp b x) := by rfl

/-- Intrinsic application `a · b := ⨅ U_{a,b}` in an arrow structure. -/
def app (a b : A.carrier) : A.carrier := A.sInf (A.appSet a b)

theorem app_def (a b : A.carrier) : A.app a b = A.sInf (A.appSet a b) := by rfl

/-- The regularity modality `∂ a := ⊤ → a` in an arrow structure. -/
def part (a : A.carrier) : A.carrier := A.himp A.top a

theorem part_def (a : A.carrier) : A.part a = A.himp A.top a := by rfl

theorem part_mono {a b : A.carrier} (h : A.le a b) : A.le (A.part a) (A.part b) :=
  A.himp_mono_right h

/-- Intrinsic abstraction `λ f := ⨅ x, x → f x` of `f : A.carrier → A.carrier`
(`{abstrinarrowstr}`). -/
def lam (f : A.carrier → A.carrier) : A.carrier :=
  A.iInf fun x : A.carrier ↦ A.himp x (f x)

theorem lam_def (f : A.carrier → A.carrier) :
    A.lam f = A.iInf fun x : A.carrier ↦ A.himp x (f x) := by rfl

theorem lam_le (f : A.carrier → A.carrier) (x : A.carrier) :
    A.le (A.lam f) (A.himp x (f x)) :=
  A.iInf_le _ x

end AppAndLam

/-! ### Pointwise power arrow structure `A^I` -/

section Pointwise
variable (I : Type w) (A : ArrowStructure.{u})

/-- Pointwise arrow structure on functions `I → A.carrier`. -/
@[expose] def pi : ArrowStructure.{max u w} where
  carrier := I → A.carrier
  completeLattice := @Pi.instCompleteLattice I (fun _ ↦ A.carrier) (fun _ ↦ A.completeLattice)
  himp φ ψ i := A.himp (φ i) (ψ i)
  himp_anti_left' {_ _ _} h i := A.himp_anti_left' (h i)
  himp_mono_right' {_ _ _} h i := A.himp_mono_right' (h i)

@[simp, grind =] theorem pi_le_iff {φ ψ : (A.pi I).carrier} :
    (A.pi I).le φ ψ ↔ ∀ i : I, A.le (φ i) (ψ i) := by rfl

@[simp, grind =] theorem pi_himp (φ ψ : (A.pi I).carrier) (i : I) :
    (A.pi I).himp φ ψ i = A.himp (φ i) (ψ i) := by rfl

theorem pi_himp_def (φ ψ : (A.pi I).carrier) :
    (A.pi I).himp φ ψ = fun i ↦ A.himp (φ i) (ψ i) := by rfl

@[simp, grind =] theorem pi_top (i : I) : (A.pi I).top i = A.top := by rfl

@[simp, grind =] theorem pi_bot (i : I) : (A.pi I).bot i = A.bot := by rfl

@[simp, grind =] theorem pi_inf (φ ψ : (A.pi I).carrier) (i : I) :
    (A.pi I).inf φ ψ i = A.inf (φ i) (ψ i) := by rfl

@[simp, grind =] theorem pi_sup (φ ψ : (A.pi I).carrier) (i : I) :
    (A.pi I).sup φ ψ i = A.sup (φ i) (ψ i) := by rfl

@[simp] theorem pi_sInf (B : Set (A.pi I).carrier) (i : I) :
    (A.pi I).sInf B i = A.sInf ((fun φ : I → A.carrier ↦ φ i) '' B) := by
  let _ := A.completeLattice
  exact _root_.sInf_apply_eq_sInf_image

@[simp] theorem pi_iInf {ι : Sort*} (f : ι → (A.pi I).carrier) (i : I) :
    (A.pi I).iInf f i = A.iInf (fun j ↦ f j i) := by
  change (A.pi I).sInf (Set.range f) i = A.sInf (Set.range fun j ↦ f j i)
  rw [pi_sInf]
  congr 1; ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨f j, ⟨j, rfl⟩, rfl⟩

theorem pi_kComb (i : I) : (A.pi I).kComb i = A.kComb := by
  rw [kComb_def]
  simp only [pi_iInf, pi_himp]
  refine A.le_antisymm ?_ ?_
  · refine A.le_iInf fun a ↦ A.le_iInf fun b ↦ ?_
    exact A.le_trans (A.iInf_le _ (fun _ ↦ a)) (A.iInf_le _ (fun _ ↦ b))
  · refine A.le_iInf fun φ ↦ A.le_iInf fun ψ ↦ ?_
    exact A.le_trans (A.iInf_le _ (φ i)) (A.iInf_le _ (ψ i))

theorem pi_sComb (i : I) : (A.pi I).sComb i = A.sComb := by
  rw [sComb_def]
  simp only [pi_iInf, pi_himp]
  refine A.le_antisymm ?_ ?_
  · refine A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.le_iInf fun c ↦ ?_
    exact A.le_trans (A.iInf_le _ (fun _ ↦ a)) (A.le_trans (A.iInf_le _ (fun _ ↦ b))
      (A.iInf_le _ (fun _ ↦ c)))
  · refine A.le_iInf fun φ ↦ A.le_iInf fun ψ ↦ A.le_iInf fun χ ↦ ?_
    exact A.le_trans (A.iInf_le _ (φ i)) (A.le_trans (A.iInf_le _ (ψ i)) (A.iInf_le _ (χ i)))

theorem pi_aComb_ge (i : I) : A.le A.aComb ((A.pi I).aComb i) := by
  rw [aComb_def (A.pi I)]
  simp only [pi_iInf, pi_himp, pi_sInf]
  refine A.le_iInf fun φ ↦ A.le_iInf fun ⟨B, hB⟩ ↦ ?_
  let Bᵢ : Set A.carrier := (fun ψ : I → A.carrier ↦ ψ i) '' B
  have hBᵢ : ∀ b ∈ Bᵢ, ∃ y z : A.carrier, A.himp y z = b := by
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨y, z, hyz⟩ := hB ψ hψ
    exact ⟨y i, z i, congrFun hyz i⟩
  have himg : ((fun ψ : I → A.carrier ↦ ψ i) '' (((A.pi I).himp φ) '' B)) =
      (A.himp (φ i)) '' Bᵢ := by
    ext x; constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩; exact ⟨ψ i, ⟨ψ, hψ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩; exact ⟨(A.pi I).himp φ ψ, ⟨ψ, hψ, rfl⟩, rfl⟩
  change A.le A.aComb
    (A.himp (A.sInf ((fun ψ : I → A.carrier ↦ ψ i) '' (((A.pi I).himp φ) '' B)))
      (A.himp (φ i) (A.sInf Bᵢ)))
  rw [himg]
  exact A.aComb_le (φ i) Bᵢ hBᵢ

end Pointwise
end ArrowStructure

/-! ### Arrow algebras, pointwise separators, and nuclei -/

/-- An arrow algebra: an arrow structure equipped with a separator `sep`. -/
structure ArrowAlgebra extends ArrowStructure.{u} where
  /-- Distinguished separator subset of `carrier`. -/
  sep : Set carrier
  /-- Proof that `sep` satisfies the separator axioms. -/
  isSeparator' : toArrowStructure.IsSeparator sep

namespace ArrowAlgebra

section Basic
variable (A : ArrowAlgebra.{u})

theorem isSeparator : A.toArrowStructure.IsSeparator A.sep := A.isSeparator'

theorem mem_sep_of_le {a b : A.carrier} (ha : a ∈ A.sep) (hab : A.le a b) : b ∈ A.sep :=
  A.isSeparator.1 ha hab

theorem mp_mem {a b : A.carrier} (hab : A.himp a b ∈ A.sep) (ha : a ∈ A.sep) : b ∈ A.sep :=
  A.isSeparator.2.1 hab ha

theorem kComb_mem : A.kComb ∈ A.sep := A.isSeparator.2.2.1
theorem sComb_mem : A.sComb ∈ A.sep := A.isSeparator.2.2.2.1
theorem aComb_mem : A.aComb ∈ A.sep := A.isSeparator.2.2.2.2

theorem top_mem : A.top ∈ A.sep := A.mem_sep_of_le A.kComb_mem (A.le_top _)

/-- The pointwise separator `S_I = {φ : I → A | ∀ i, φ i ∈ S}` on `A^I`. -/
def piPointwiseSep (I : Type w) : Set (A.toArrowStructure.pi I).carrier :=
  { φ | ∀ i : I, φ i ∈ A.sep }

@[simp, grind =] theorem mem_piPointwiseSep_iff {I : Type w} {φ : I → A.carrier} :
    φ ∈ A.piPointwiseSep I ↔ ∀ i : I, φ i ∈ A.sep := by rfl

/-- The uniform separator `S^I = {φ : I → A | (⨅ i, φ i) ∈ S}` on `A^I`. -/
def piUniformSep (I : Type w) : Set (A.toArrowStructure.pi I).carrier :=
  { φ | A.iInf φ ∈ A.sep }

@[simp, grind =] theorem mem_piUniformSep_iff {I : Type w} {φ : I → A.carrier} :
    φ ∈ A.piUniformSep I ↔ A.iInf φ ∈ A.sep := by rfl

theorem piUniformSep_subset_piPointwiseSep (I : Type w) :
    A.piUniformSep I ⊆ A.piPointwiseSep I := fun φ hφ i ↦
  A.mem_sep_of_le hφ (A.iInf_le φ i)

theorem piUniformSep_upward {I : Type w} {φ ψ : (A.toArrowStructure.pi I).carrier}
    (hφ : φ ∈ A.piUniformSep I) (hle : (A.toArrowStructure.pi I).le φ ψ) :
    ψ ∈ A.piUniformSep I :=
  A.mem_sep_of_le hφ (A.iInf_mono ((ArrowStructure.pi_le_iff I A.toArrowStructure).mp hle))

theorem pi_kComb_mem_piUniformSep (I : Type w) :
    (A.toArrowStructure.pi I).kComb ∈ A.piUniformSep I := by
  change A.iInf (fun i ↦ (A.toArrowStructure.pi I).kComb i) ∈ A.sep
  refine A.mem_sep_of_le A.kComb_mem (A.le_iInf fun i ↦ ?_)
  rw [ArrowStructure.pi_kComb]

theorem pi_sComb_mem_piUniformSep (I : Type w) :
    (A.toArrowStructure.pi I).sComb ∈ A.piUniformSep I := by
  change A.iInf (fun i ↦ (A.toArrowStructure.pi I).sComb i) ∈ A.sep
  refine A.mem_sep_of_le A.sComb_mem (A.le_iInf fun i ↦ ?_)
  rw [ArrowStructure.pi_sComb]

theorem pi_aComb_mem_piUniformSep (I : Type w) :
    (A.toArrowStructure.pi I).aComb ∈ A.piUniformSep I := by
  change A.iInf (fun i ↦ (A.toArrowStructure.pi I).aComb i) ∈ A.sep
  exact A.mem_sep_of_le A.aComb_mem (A.le_iInf fun i ↦ A.toArrowStructure.pi_aComb_ge I i)

/-- The pointwise separator `S_I` always defines a valid separator on `A^I`. -/
theorem isSeparator_piPointwiseSep (I : Type w) :
    (A.toArrowStructure.pi I).IsSeparator (A.piPointwiseSep I) := by
  refine ⟨fun φ ψ hφ hle i ↦ A.mem_sep_of_le (hφ i)
    ((ArrowStructure.pi_le_iff I A.toArrowStructure).mp hle i), ?_, ?_, ?_, ?_⟩
  · intro φ ψ hφψ hφ i; exact A.mp_mem (hφψ i) (hφ i)
  · intro i; rw [ArrowStructure.pi_kComb]; exact A.kComb_mem
  · intro i; rw [ArrowStructure.pi_sComb]; exact A.sComb_mem
  · intro i; exact A.mem_sep_of_le A.aComb_mem (A.toArrowStructure.pi_aComb_ge I i)

/-- The pointwise arrow algebra `(A^I, S_I)` induced by `A`. -/
@[expose] def piPointwise (I : Type w) : ArrowAlgebra.{max u w} where
  toArrowStructure := A.toArrowStructure.pi I
  sep := A.piPointwiseSep I
  isSeparator' := A.isSeparator_piPointwiseSep I

/-- A strong arrow algebra: `A.unrestrictedAComb ∈ A.sep` (`{strongarrowalgebra}`). -/
def IsStrong : Prop := A.unrestrictedAComb ∈ A.sep

theorem isStrong_def : A.IsStrong = (A.unrestrictedAComb ∈ A.sep) := by rfl

@[simp, grind =] theorem isStrong_iff : A.IsStrong ↔ A.unrestrictedAComb ∈ A.sep := by rfl

end Basic

/-- For a strong arrow algebra `A`, the uniform subset `S^J` is a separator on `A^J`. -/
theorem IsStrong.isSeparator_piUniformSep {A : ArrowAlgebra.{u}} (hstrong : A.IsStrong)
    (J : Type w) :
    (A.toArrowStructure.pi J).IsSeparator (A.piUniformSep J) := by
  refine ⟨fun φ ψ hφ hle ↦ A.piUniformSep_upward hφ hle, ?_,
    A.pi_kComb_mem_piUniformSep J, A.pi_sComb_mem_piUniformSep J,
    A.pi_aComb_mem_piUniformSep J⟩
  intro φ ψ hφψ hφ
  have hφψ' : (A.iInf fun j : J ↦ A.himp (φ j) (ψ j)) ∈ A.sep :=
    (A.mem_piUniformSep_iff).mp hφψ
  have hφ' : A.iInf φ ∈ A.sep := (A.mem_piUniformSep_iff).mp hφ
  have hant : A.sInf ((A.himp (A.iInf φ)) '' Set.range ψ) ∈ A.sep := by
    refine A.mem_sep_of_le hφψ' (A.le_sInf ?_)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact A.le_trans (A.iInf_le _ j) (A.himp_anti_left (A.iInf_le φ j))
  have ha' : A.himp (A.sInf ((A.himp (A.iInf φ)) '' Set.range ψ))
      (A.himp (A.iInf φ) (A.sInf (Set.range ψ))) ∈ A.sep :=
    A.mem_sep_of_le ((A.isStrong_iff).mp hstrong)
      (A.toArrowStructure.unrestrictedAComb_le (A.iInf φ) (Set.range ψ))
  exact (A.mem_piUniformSep_iff).mpr (A.mp_mem (A.mp_mem ha' hant) hφ')

/-! ### Nuclei on arrow algebras -/

section Nucleus
variable (A : ArrowAlgebra.{u})

/-- A nucleus on an arrow algebra `A`: a monotone map `j : A → A` satisfying
`⨅ a, a → j a ∈ S` and `⨅ a b, (a → j b) → (j a → j b) ∈ S`. -/
structure IsNucleus (j : A.carrier → A.carrier) : Prop where
  /-- Monotonicity with respect to `A.le`. -/
  mono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j a) (j b)
  /-- Inflationary law `⨅ a, a → j a ∈ A.sep`. -/
  id_le_sep : (A.iInf fun a ↦ A.himp a (j a)) ∈ A.sep
  /-- Nucleus law `⨅ a b, (a → j b) → (j a → j b) ∈ A.sep`. -/
  map_himp_sep :
    (A.iInf fun a ↦ A.iInf fun b ↦ A.himp (A.himp a (j b)) (A.himp (j a) (j b))) ∈ A.sep

end Nucleus

section ImplicativeSep
/-- In any `ArrowStructure` satisfying `a → ⨅ B = ⨅ b ∈ B, a → b`, every upward-closed set
containing `kComb` and `sComb` and closed under modus ponens also contains
`unrestrictedAComb`. -/
theorem unrestrictedAComb_mem_of_himp_sInf (A : ArrowStructure.{u}) (S : Set A.carrier)
    (hup : ∀ ⦃a b : A.carrier⦄, a ∈ S → A.le a b → b ∈ S)
    (hmp : ∀ ⦃a b : A.carrier⦄, A.himp a b ∈ S → a ∈ S → b ∈ S)
    (hk : A.kComb ∈ S) (hs : A.sComb ∈ S)
    (hhimp : ∀ (a : A.carrier) (B : Set A.carrier),
      A.himp a (A.sInf B) = A.sInf ((A.himp a) '' B)) : A.unrestrictedAComb ∈ S := by
  have hi : (A.iInf fun c ↦ A.himp c c) ∈ S := by
    have h4 : A.le A.sComb (A.himp A.kComb (A.himp A.kComb (A.iInf fun c ↦ A.himp c c))) := by
      have hL : ∀ c : A.carrier,
          A.le A.sComb (A.himp A.kComb (A.himp A.kComb (A.himp c c))) := fun c ↦ by
        refine A.le_trans (A.sComb_le c (A.himp c c) c)
          (A.himp_mono (A.kComb_le c (A.himp c c)) ?_)
        exact A.himp_anti_left (A.kComb_le c c)
      have heq1 : A.himp A.kComb (A.iInf fun c ↦ A.himp c c) =
          A.iInf fun c ↦ A.himp A.kComb (A.himp c c) := by
        rw [A.iInf_eq_sInf, A.iInf_eq_sInf, hhimp]; congr 1; ext x; simp
      have heq2 : A.himp A.kComb (A.iInf fun c ↦ A.himp A.kComb (A.himp c c)) =
          A.iInf fun c ↦ A.himp A.kComb (A.himp A.kComb (A.himp c c)) := by
        rw [A.iInf_eq_sInf, A.iInf_eq_sInf, hhimp]; congr 1; ext x; simp
      rw [heq1, heq2]
      exact A.le_iInf hL
    exact hmp (hmp (hup hs h4) hk) hk
  refine hup hi ?_
  rw [A.unrestrictedAComb_def]
  refine A.le_iInf fun a ↦ A.le_iInf fun B ↦ ?_
  have hsub : A.le (A.sInf ((A.himp a) '' B)) (A.himp a (A.sInf B)) := by
    rw [hhimp]
  exact A.le_trans (A.iInf_le (fun c ↦ A.himp c c) (A.sInf ((A.himp a) '' B)))
    (A.himp_mono_right hsub)

/-- In any `ArrowStructure` satisfying `a → ⨅ B = ⨅ b ∈ B, a → b`, every upward-closed set
containing `kComb` and `sComb` and closed under modus ponens also contains `aComb`. -/
theorem aComb_mem_of_himp_sInf (A : ArrowStructure.{u}) (S : Set A.carrier)
    (hup : ∀ ⦃a b : A.carrier⦄, a ∈ S → A.le a b → b ∈ S)
    (hmp : ∀ ⦃a b : A.carrier⦄, A.himp a b ∈ S → a ∈ S → b ∈ S)
    (hk : A.kComb ∈ S) (hs : A.sComb ∈ S)
    (hhimp : ∀ (a : A.carrier) (B : Set A.carrier),
      A.himp a (A.sInf B) = A.sInf ((A.himp a) '' B)) : A.aComb ∈ S :=
  hup (unrestrictedAComb_mem_of_himp_sInf A S hup hmp hk hs hhimp) A.unrestrictedAComb_le_aComb

end ImplicativeSep
end ArrowAlgebra

/-! ### Implicative structures, implicative algebras, and locales -/

/-- An implicative structure: an arrow structure satisfying `a → ⨅ B = ⨅ b ∈ B, (a → b)`. -/
structure ImplicativeStructure extends ArrowStructure.{u} where
  /-- Continuity of implication into arbitrary infima. -/
  himp_sInf' : ∀ (a : carrier) (B : Set carrier),
    himp a (completeLattice.sInf B) = completeLattice.sInf ((himp a) '' B)

namespace ImplicativeStructure

section Basic
variable (I : ImplicativeStructure.{u})

theorem himp_sInf (a : I.carrier) (B : Set I.carrier) :
    I.himp a (I.sInf B) = I.sInf ((I.himp a) '' B) := I.himp_sInf' a B

theorem himp_iInf {ι : Sort*} (a : I.carrier) (f : ι → I.carrier) :
    I.himp a (I.iInf f) = I.iInf fun i ↦ I.himp a (f i) := by
  rw [I.toArrowStructure.iInf_eq_sInf, I.toArrowStructure.iInf_eq_sInf, I.himp_sInf]
  congr 1; ext x; simp

/-- A separator on an implicative structure `I`: upward-closed, closed under modus ponens,
and containing `kComb` and `sComb`. -/
def IsImplicativeSeparator (S : Set I.carrier) : Prop :=
  (∀ ⦃a b : I.carrier⦄, a ∈ S → I.le a b → b ∈ S) ∧
    (∀ ⦃a b : I.carrier⦄, I.himp a b ∈ S → a ∈ S → b ∈ S) ∧
      I.kComb ∈ S ∧ I.sComb ∈ S

lemma isImplicativeSeparator_def (S : Set I.carrier) :
    I.IsImplicativeSeparator S =
      ((∀ ⦃a b : I.carrier⦄, a ∈ S → I.le a b → b ∈ S) ∧
        (∀ ⦃a b : I.carrier⦄, I.himp a b ∈ S → a ∈ S → b ∈ S) ∧
          I.kComb ∈ S ∧ I.sComb ∈ S) := by rfl

@[simp, grind =] theorem isImplicativeSeparator_iff {S : Set I.carrier} :
    I.IsImplicativeSeparator S ↔
      (∀ ⦃a b : I.carrier⦄, a ∈ S → I.le a b → b ∈ S) ∧
        (∀ ⦃a b : I.carrier⦄, I.himp a b ∈ S → a ∈ S → b ∈ S) ∧
          I.kComb ∈ S ∧ I.sComb ∈ S := by rfl

/-- Every implicative separator is also an arrow-structure separator (`aComb ∈ S`). -/
theorem IsImplicativeSeparator.isSeparator {S : Set I.carrier}
    (hS : I.IsImplicativeSeparator S) : I.toArrowStructure.IsSeparator S :=
  ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2,
    ArrowAlgebra.aComb_mem_of_himp_sInf I.toArrowStructure S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2
      I.himp_sInf⟩

end Basic

/-- Any locale (Mathlib `Order.Frame`) induces an `ImplicativeStructure`. -/
@[expose] def ofFrame (L : Type u) [Order.Frame L] : ImplicativeStructure.{u} where
  carrier := L
  completeLattice := inferInstance
  himp a b := a ⇨ b
  himp_anti_left' {_ _ _} h := himp_le_himp_right h
  himp_mono_right' {_ _ _} h := himp_le_himp_left h
  himp_sInf' a B := by
    apply _root_.le_antisymm
    · refine _root_.le_sInf ?_; rintro _ ⟨b, hb, rfl⟩
      exact himp_le_himp_left (_root_.sInf_le hb)
    · rw [le_himp_iff, _root_.le_sInf_iff]
      intro b hb
      exact le_himp_iff.mp (_root_.sInf_le ⟨b, hb, rfl⟩)

@[simp, grind =] theorem ofFrame_le_iff (L : Type u) [Order.Frame L] {a b : L} :
    (ofFrame L).le a b ↔ a ≤ b := by rfl

@[simp, grind =] theorem ofFrame_himp (L : Type u) [Order.Frame L] (a b : L) :
    (ofFrame L).himp a b = a ⇨ b := by rfl

end ImplicativeStructure

/-- An implicative algebra: an implicative structure equipped with an implicative separator. -/
structure ImplicativeAlgebra extends ImplicativeStructure.{u} where
  /-- Distinguished separator subset of `carrier`. -/
  sep : Set carrier
  /-- Proof that `sep` is an implicative separator. -/
  isImplicativeSeparator' : toImplicativeStructure.IsImplicativeSeparator sep

namespace ImplicativeAlgebra

section Basic
variable (I : ImplicativeAlgebra.{u})

theorem isImplicativeSeparator : I.toImplicativeStructure.IsImplicativeSeparator I.sep :=
  I.isImplicativeSeparator'

/-- Coerce an `ImplicativeAlgebra` to an `ArrowAlgebra`. -/
@[expose] def toArrowAlgebra : ArrowAlgebra.{u} where
  toArrowStructure := I.toArrowStructure
  sep := I.sep
  isSeparator' := I.isImplicativeSeparator.isSeparator

@[simp, grind =] theorem toArrowAlgebra_carrier :
    I.toArrowAlgebra.carrier = I.carrier := by rfl

@[simp, grind =] theorem toArrowAlgebra_sep :
    I.toArrowAlgebra.sep = I.sep := by rfl

@[simp, grind =] theorem toArrowAlgebra_le_iff {a b : I.carrier} :
    I.toArrowAlgebra.le a b ↔ I.le a b := by rfl

@[simp, grind =] theorem toArrowAlgebra_himp (a b : I.carrier) :
    I.toArrowAlgebra.himp a b = I.himp a b := by rfl

/-- Every implicative algebra yields a strong arrow algebra. -/
theorem isStrong : I.toArrowAlgebra.IsStrong := by
  rw [ArrowAlgebra.isStrong_iff]
  exact ArrowAlgebra.unrestrictedAComb_mem_of_himp_sInf I.toArrowStructure I.sep
    I.isImplicativeSeparator.1 I.isImplicativeSeparator.2.1
    I.isImplicativeSeparator.2.2.1 I.isImplicativeSeparator.2.2.2 I.himp_sInf

/-- For an `ImplicativeAlgebra`, `S^J` IS a separator on `A^J`. -/
theorem isSeparator_piUniformSep (J : Type w) :
    (I.toArrowStructure.pi J).IsSeparator (I.toArrowAlgebra.piUniformSep J) :=
  I.isStrong.isSeparator_piUniformSep J

end Basic

/-- Any order filter `F : Order.PFilter L` on a locale `L` equips `L` with an
`ImplicativeAlgebra` (Section 2.2.1). -/
@[expose] def ofFramePFilter (L : Type u) [Order.Frame L] (F : Order.PFilter L) :
    ImplicativeAlgebra.{u} where
  toImplicativeStructure := ImplicativeStructure.ofFrame L
  sep := (F : Set L)
  isImplicativeSeparator' := by
    refine ⟨fun (a b : L) ha hab ↦ F.mem_of_le hab ha, fun {a b : L} hab ha ↦ ?_, ?_, ?_⟩
    · have hle : a ⊓ (a ⇨ b) ≤ b := inf_himp_le
      exact F.mem_of_le hle (F.inf_mem ha hab)
    · have hk : (ImplicativeStructure.ofFrame L).kComb = (⊤ : L) := by
        apply (ImplicativeStructure.ofFrame L).le_antisymm
          ((ImplicativeStructure.ofFrame L).le_top _)
        rw [ArrowStructure.kComb_def]
        refine (ImplicativeStructure.ofFrame L).le_iInf fun (a : L) ↦
          (ImplicativeStructure.ofFrame L).le_iInf fun (b : L) ↦ ?_
        change (⊤ : L) ≤ a ⇨ (b ⇨ a)
        rw [le_himp_iff, top_inf_eq, le_himp_iff]
        exact inf_le_left
      rw [hk]; exact F.top_mem
    · have hs : (ImplicativeStructure.ofFrame L).sComb = (⊤ : L) := by
        apply (ImplicativeStructure.ofFrame L).le_antisymm
          ((ImplicativeStructure.ofFrame L).le_top _)
        rw [ArrowStructure.sComb_def]
        refine (ImplicativeStructure.ofFrame L).le_iInf fun (a : L) ↦
          (ImplicativeStructure.ofFrame L).le_iInf fun (b : L) ↦
            (ImplicativeStructure.ofFrame L).le_iInf fun (c : L) ↦ ?_
        change (⊤ : L) ≤ (a ⇨ b ⇨ c) ⇨ (a ⇨ b) ⇨ (a ⇨ c)
        simp only [le_himp_iff, top_inf_eq]
        calc ((a ⇨ b ⇨ c) ⊓ (a ⇨ b)) ⊓ a
            = ((a ⇨ b ⇨ c) ⊓ a) ⊓ ((a ⇨ b) ⊓ a) := by ac_rfl
          _ ≤ (b ⇨ c) ⊓ b := inf_le_inf himp_inf_le himp_inf_le
          _ ≤ c := himp_inf_le
      rw [hs]; exact F.top_mem

/-- Canonical `{⊤}` separator on a locale `L` as an `ImplicativeAlgebra`. -/
@[expose] def ofFrameTop (L : Type u) [Order.Frame L] : ImplicativeAlgebra.{u} :=
  ofFramePFilter L ⊤

/-- Non-vacuity witness: `Prop` carries a nontrivial `ImplicativeAlgebra` (and hence
`ArrowAlgebra`). -/
theorem exists_nontrivial_implicativeAlgebra :
    ∃ I : ImplicativeAlgebra.{0}, Nontrivial I.carrier :=
  ⟨ofFrameTop Prop, show Nontrivial Prop from inferInstance⟩

/-- Non-vacuity witness: `(ofFrameTop Prop).toArrowAlgebra` is a nontrivial strong arrow
algebra. -/
theorem exists_nontrivial_strong_arrowAlgebra :
    ∃ A : ArrowAlgebra.{0}, A.IsStrong ∧ Nontrivial A.carrier :=
  ⟨(ofFrameTop Prop).toArrowAlgebra, (ofFrameTop Prop).isStrong,
    show Nontrivial Prop from inferInstance⟩

end ImplicativeAlgebra

end Papers.arxiv_2308_14096
