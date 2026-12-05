module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pym, Eike Ritter, Edmund Robinson,
   "Categorical Proof-Theoretic Semantics", arXiv:2302.09031, https://arxiv.org/abs/2302.09031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09031.WorldCategory

/-!
# Disjunction Elimination Support and Presheaf Soundness

Formalization of Section 4 (lines 1329–1427) of Pym, Ritter, and Robinson, *Categorical
Proof-Theoretic Semantics* (`arXiv:2302.09031`), under standard Lean axioms:

1. **Disjunction introduction and elimination support** (`\label{def:supports-disjunction}`,
   L1329–1399):
   - Canonical disjunction introduction morphisms `sandqvistOrInl` and `sandqvistOrInr`.
   - `SupportsDisjunction` for a binary presheaf constructor `σ` and target presheaf `X`, closed
     under terminal objects, binary products, exponentials (`Functor.functorHom`), and arbitrary
     indexed products (`presheafPiObj` and `forallAtoms`).
2. **Sandqvist constructor soundness and failure on `0`** (`\label{lemma:alg-sound}`, L1401–1424):
   - `supportsDisjunction_semObj` showing `sandqvistOr semAtom` supports disjunction elimination
     for `semObj φ` for every formula `φ : IntFormula A`.
   - `not_supportsDisjunction_initialPresheaf` showing the initial presheaf `0` does not support
     disjunction elimination for `sandqvistOr semAtom`.
   - Inductive natural transformation `presheafSoundSem : NJDeriv L φ → (semList L ⟶ semObj φ)`
     via `SupportsDisjunction` and soundness `presheaf_soundness`.

## Main declarations

- `forallAtomsProj`, `forallAtomsLift`, `sandqvistOrInl`, `sandqvistOrInr`: presheaf disjunction
  combinators and Sandqvist introduction maps.
- `SupportsDisjunction`, `supportsDisjunction_terminal`, `supportsDisjunction_tensor`,
  `supportsDisjunction_functorHom`, `supportsDisjunction_presheafPiObj`,
  `supportsDisjunction_forallAtoms`: closure of disjunction elimination support.
- `sandqvistOrElimAt`, `supportsDisjunction_sandqvistOr_at`, `supportsDisjunction_semObj`,
  `initialPresheaf`, `not_supportsDisjunction_initialPresheaf`, `presheafSoundSem`,
  `catValidList_of_njDeriv_via_supportsDisjunction`, `presheaf_soundness`: Sandqvist constructor
  soundness and natural-deduction interpretation.

## Source correspondence

- `sn-cpts.tex` (`\label{def:supports-disjunction}`, L1359–1362):
  `SupportsDisjunction`.
- `sn-cpts.tex` (`\label{lem:disjunction-support-closure}`,
  L1366–1399): `supportsDisjunction_terminal`, `supportsDisjunction_tensor`,
  `supportsDisjunction_functorHom`, `supportsDisjunction_presheafPiObj`,
  `supportsDisjunction_forallAtoms`.
- `sn-cpts.tex` (`\label{lemma:alg-sound}`, L1401–1415):
  `supportsDisjunction_semObj`.
- `sn-cpts.tex` (`\label{prop:presheaf-sound}`, L1422–1424):
  `presheafSoundSem`, `presheaf_soundness`.
-/

public section

namespace Papers.arxiv_2302_09031

open CategoryTheory MonoidalCategory Opposite

universe u v

/-! ### Disjunction Introduction and Disjunction Elimination Support (L1329–1399) -/

section DisjunctionSupport

/-- Canonical projection `forallAtoms K ⟶ K p` onto the `p`-th component. -/
def forallAtomsProj {W : Type u} [Category.{u} W] {A : Type u}
    (K : A → (Wᵒᵖ ⥤ Type u)) (p : A) : forallAtoms K ⟶ K p where
  app X := ↾fun (s : (forallAtoms K).obj X) ↦ s p
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

@[simp]
lemma forallAtomsProj_app_apply {W : Type u} [Category.{u} W] {A : Type u}
    (K : A → (Wᵒᵖ ⥤ Type u)) (p : A) (X : Wᵒᵖ) (s : ∀ a : A, (K a).obj X) :
    dsimp% (forallAtomsProj K p).app X s = s p := by
  rfl

/-- Universal pairing into `forallAtoms K` from a family of morphisms `∀ p : A, H ⟶ K p`. -/
def forallAtomsLift {W : Type u} [Category.{u} W] {A : Type u}
    {H : Wᵒᵖ ⥤ Type u} {K : A → (Wᵒᵖ ⥤ Type u)}
    (f : ∀ p : A, H ⟶ K p) : H ⟶ forallAtoms K where
  app X := ↾fun (x : H.obj X) (p : A) ↦ (f p).app X x
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦ funext fun p ↦
    NatTrans.naturality_apply (f p) g x

@[simp]
lemma forallAtomsLift_app_apply {W : Type u} [Category.{u} W] {A : Type u}
    {H : Wᵒᵖ ⥤ Type u} {K : A → (Wᵒᵖ ⥤ Type u)}
    (f : ∀ p : A, H ⟶ K p) (X : Wᵒᵖ) (x : H.obj X) (p : A) :
    dsimp% (forallAtomsLift f).app X x p = (f p).app X x := by
  rfl

/-- Left disjunction introduction morphism `F ⟶ sandqvistOr At F G` (L1329–1331). -/
def sandqvistOrInl {W : Type u} [Category.{u} W] {A : Type u}
    (At : A → (Wᵒᵖ ⥤ Type u)) (F G : Wᵒᵖ ⥤ Type u) :
    F ⟶ sandqvistOr At F G :=
  forallAtomsLift fun p ↦
    MonoidalClosed.curry <| MonoidalClosed.curry <|
      CartesianMonoidalCategory.snd _ _ ≫ (β_ (F.functorHom (At p)) F).hom ≫
        (ihom.ev F).app (At p)

/-- Right disjunction introduction morphism `G ⟶ sandqvistOr At F G` (L1329–1332). -/
def sandqvistOrInr {W : Type u} [Category.{u} W] {A : Type u}
    (At : A → (Wᵒᵖ ⥤ Type u)) (F G : Wᵒᵖ ⥤ Type u) :
    G ⟶ sandqvistOr At F G :=
  forallAtomsLift fun p ↦
    MonoidalClosed.curry <| MonoidalClosed.curry <|
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _)
        (CartesianMonoidalCategory.fst _ _) ≫
        (ihom.ev G).app (At p)

/-- A binary presheaf constructor `σ` supports disjunction elimination for `X`
(`\label{def:supports-disjunction}`, L1359–1362) if for every pair of presheaves `F, G` there is
a natural transformation `σ F G ⊗ (F.functorHom X ⊗ G.functorHom X) ⟶ X`. -/
def SupportsDisjunction {C : Type u} [Category.{v} C]
    (σ : (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)))
    (X : Cᵒᵖ ⥤ Type (max u v)) : Prop :=
  ∀ F G : Cᵒᵖ ⥤ Type (max u v),
    Nonempty (σ F G ⊗ F.functorHom X ⊗ G.functorHom X ⟶ X)

lemma supportsDisjunction_def {C : Type u} [Category.{v} C]
    (σ : (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)))
    (X : Cᵒᵖ ⥤ Type (max u v)) :
    SupportsDisjunction σ X =
      ∀ F G : Cᵒᵖ ⥤ Type (max u v),
        Nonempty (σ F G ⊗ F.functorHom X ⊗ G.functorHom X ⟶ X) := by
  rfl

@[simp, grind =]
lemma supportsDisjunction_iff {C : Type u} [Category.{v} C]
    {σ : (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v))}
    {X : Cᵒᵖ ⥤ Type (max u v)} :
    SupportsDisjunction σ X ↔
      ∀ F G : Cᵒᵖ ⥤ Type (max u v),
        Nonempty (σ F G ⊗ F.functorHom X ⊗ G.functorHom X ⟶ X) := by
  rfl

/-- Closure property 1 (`\label{lem:disjunction-support-closure}`(1), L1368): every constructor
`σ` supports disjunction elimination for the terminal presheaf `𝟙_`. -/
theorem supportsDisjunction_unit {C : Type u} [Category.{v} C]
    (σ : (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v))) :
    SupportsDisjunction σ (𝟙_ (Cᵒᵖ ⥤ Type (max u v))) :=
  fun _ _ ↦ ⟨CartesianMonoidalCategory.toUnit _⟩

/-- Closure property 2 (`\label{lem:disjunction-support-closure}`(2), L1369): if `σ` supports
disjunction elimination for `X₀` and `X₁`, then `σ` supports disjunction elimination for
`X₀ ⊗ X₁`. -/
theorem supportsDisjunction_tensor {C : Type u} [Category.{v} C]
    {σ : (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v))}
    {X₀ X₁ : Cᵒᵖ ⥤ Type (max u v)}
    (h₀ : SupportsDisjunction σ X₀) (h₁ : SupportsDisjunction σ X₁) :
    SupportsDisjunction σ (X₀ ⊗ X₁) := by
  intro F G
  obtain ⟨e₀⟩ := h₀ F G
  obtain ⟨e₁⟩ := h₁ F G
  let p₀ : σ F G ⊗ F.functorHom (X₀ ⊗ X₁) ⊗ G.functorHom (X₀ ⊗ X₁) ⟶ X₀ :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫
          (ihom F).map (CartesianMonoidalCategory.fst X₀ X₁))
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
          (ihom G).map (CartesianMonoidalCategory.fst X₀ X₁))) ≫ e₀
  let p₁ : σ F G ⊗ F.functorHom (X₀ ⊗ X₁) ⊗ G.functorHom (X₀ ⊗ X₁) ⟶ X₁ :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫
          (ihom F).map (CartesianMonoidalCategory.snd X₀ X₁))
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
          (ihom G).map (CartesianMonoidalCategory.snd X₀ X₁))) ≫ e₁
  exact ⟨CartesianMonoidalCategory.lift p₀ p₁⟩

private def flipFunctorHom {C : Type u} [Category.{v} C]
    (D F X : Cᵒᵖ ⥤ Type (max u v)) :
    D ⊗ F.functorHom (D.functorHom X) ⟶ F.functorHom X :=
  MonoidalClosed.curry <|
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst _ _)
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫
        (ihom.ev F).app (D.functorHom X)) ≫
      (ihom.ev D).app X

/-- Closure property 3 (`\label{lem:disjunction-support-closure}`(3), L1370): if `σ` supports
disjunction elimination for `X`, then `σ` supports disjunction elimination for `D.functorHom X`. -/
theorem supportsDisjunction_functorHom {C : Type u} [Category.{v} C]
    {σ : (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v))}
    (D : Cᵒᵖ ⥤ Type (max u v)) {X : Cᵒᵖ ⥤ Type (max u v)}
    (hX : SupportsDisjunction σ X) :
    SupportsDisjunction σ (D.functorHom X) := by
  intro F G
  obtain ⟨e⟩ := hX F G
  let dMap : D ⊗ (σ F G ⊗ F.functorHom (D.functorHom X) ⊗ G.functorHom (D.functorHom X)) ⟶
      σ F G ⊗ F.functorHom X ⊗ G.functorHom X :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst _ _)
          (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
            CartesianMonoidalCategory.fst _ _) ≫ flipFunctorHom D F X)
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst _ _)
          (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
            CartesianMonoidalCategory.snd _ _) ≫ flipFunctorHom D G X))
  exact ⟨MonoidalClosed.curry (dMap ≫ e)⟩

/-- Pointwise arbitrary product presheaf $\prod_{i : \iota} K_i$ in `Cᵒᵖ ⥤ Type (max u v)`. -/
def presheafPiObj {C : Type u} [Category.{v} C] {ι : Type (max u v)}
    (K : ι → (Cᵒᵖ ⥤ Type (max u v))) : Cᵒᵖ ⥤ Type (max u v) where
  obj X := ∀ i : ι, (K i).obj X
  map f := ↾fun s i ↦ (K i).map f (s i)
  map_id _ := by ext s i; simp
  map_comp _ _ := by ext s i; simp

lemma presheafPiObj_def {C : Type u} [Category.{v} C] {ι : Type (max u v)}
    (K : ι → (Cᵒᵖ ⥤ Type (max u v))) :
    (presheafPiObj K).obj = fun X ↦ ∀ i : ι, (K i).obj X := by
  rfl

/-- Closure property 4 (`\label{lem:disjunction-support-closure}`(4), L1371): if `σ` supports
disjunction elimination for every `K i`, then `σ` supports disjunction elimination for
`presheafPiObj K`. -/
theorem supportsDisjunction_presheafPiObj {C : Type u} [Category.{v} C] {ι : Type (max u v)}
    {σ : (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v)) → (Cᵒᵖ ⥤ Type (max u v))}
    {K : ι → (Cᵒᵖ ⥤ Type (max u v))}
    (hK : ∀ i : ι, SupportsDisjunction σ (K i)) :
    SupportsDisjunction σ (presheafPiObj K) := by
  classical
  intro F G
  let e : ∀ i : ι, σ F G ⊗ F.functorHom (K i) ⊗ G.functorHom (K i) ⟶ K i :=
    fun i ↦ Classical.choice (hK i F G)
  let proj : ∀ i : ι, presheafPiObj K ⟶ K i := fun i ↦
    { app := fun X ↦ ↾fun (s : (presheafPiObj K).obj X) ↦ s i
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  let compMap : ∀ i : ι,
      σ F G ⊗ F.functorHom (presheafPiObj K) ⊗ G.functorHom (presheafPiObj K) ⟶ K i := fun i ↦
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫
          (ihom F).map (proj i))
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
          (ihom G).map (proj i))) ≫ e i
  exact ⟨{ app := fun X ↦ ↾fun x i ↦ (compMap i).app X x
           naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦
             NatTrans.naturality_apply (compMap i) g x }⟩

/-- Specialization of `\label{lem:disjunction-support-closure}`(4) to `forallAtoms K`. -/
theorem supportsDisjunction_forallAtoms {W : Type u} [Category.{u} W] {A : Type u}
    {σ : (Wᵒᵖ ⥤ Type u) → (Wᵒᵖ ⥤ Type u) → (Wᵒᵖ ⥤ Type u)}
    {K : A → (Wᵒᵖ ⥤ Type u)} (hK : ∀ p : A, SupportsDisjunction.{u, u} σ (K p)) :
    SupportsDisjunction.{u, u} σ (forallAtoms K) := by
  classical
  intro F G
  refine ⟨forallAtomsLift fun p ↦ ?_⟩
  let ep := Classical.choice (hK p F G)
  exact CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫
        (ihom F).map (forallAtomsProj K p))
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
        (ihom G).map (forallAtomsProj K p))) ≫ ep

end DisjunctionSupport

/-! ### Sandqvist Constructor Soundness, Failure on `0`, and NJ Soundness (L1401–1424) -/

section SandqvistSoundness

variable {A : Type u}

/-- Explicit elimination morphism for `sandqvistOr At` at an atomic target `At q` (L1408–1413). -/
def sandqvistOrElimAt {W : Type u} [Category.{u} W]
    (At : A → (Wᵒᵖ ⥤ Type u)) (q : A) (F G : Wᵒᵖ ⥤ Type u) :
    sandqvistOr At F G ⊗ F.functorHom (At q) ⊗ G.functorHom (At q) ⟶ At q :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _)
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.fst _ _ ≫ forallAtomsProj _ q) ≫
      (ihom.ev (F.functorHom (At q))).app ((G.functorHom (At q)).functorHom (At q))) ≫
    (ihom.ev (G.functorHom (At q))).app (At q)

/-- `sandqvistOr At` supports disjunction elimination for every atomic object `At q`. -/
theorem supportsDisjunction_sandqvistOr_at {W : Type u} [Category.{u} W]
    (At : A → (Wᵒᵖ ⥤ Type u)) (q : A) :
    SupportsDisjunction.{u, u} (sandqvistOr At) (At q) :=
  fun F G ↦ ⟨sandqvistOrElimAt At q F G⟩

/-- Lemma `\label{lemma:alg-sound}` (L1401–1415): Sandqvist's disjunction constructor
`sandqvistOr semAtom` supports disjunction elimination for `semObj φ` for every formula
`φ : IntFormula A`. -/
theorem supportsDisjunction_semObj :
    ∀ φ : IntFormula A, SupportsDisjunction.{u, u} (sandqvistOr semAtom) (semObj φ)
  | .var q => supportsDisjunction_sandqvistOr_at semAtom q
  | .bot => supportsDisjunction_forallAtoms fun p ↦ supportsDisjunction_sandqvistOr_at semAtom p
  | .and φ ψ =>
      supportsDisjunction_tensor.{u, u}
        (supportsDisjunction_semObj φ) (supportsDisjunction_semObj ψ)
  | .imp φ ψ =>
      supportsDisjunction_functorHom.{u, u} (semObj φ) (supportsDisjunction_semObj ψ)
  | .or φ ψ =>
      supportsDisjunction_forallAtoms fun p ↦
        supportsDisjunction_functorHom.{u, u} ((semObj φ).functorHom (semAtom p))
          (supportsDisjunction_functorHom.{u, u} ((semObj ψ).functorHom (semAtom p))
            (supportsDisjunction_sandqvistOr_at semAtom p))

/-- The initial presheaf `0 : Cᵒᵖ ⥤ Type (max u v)`, taking constant value `PEmpty` (L1417). -/
def initialPresheaf (C : Type u) [Category.{v} C] : Cᵒᵖ ⥤ Type (max u v) :=
  (Functor.const Cᵒᵖ).obj PEmpty

lemma initialPresheaf_def (C : Type u) [Category.{v} C] :
    initialPresheaf C = (Functor.const Cᵒᵖ).obj PEmpty := by
  rfl

@[simp]
lemma initialPresheaf_obj (C : Type u) [Category.{v} C] (X : Cᵒᵖ) :
    (initialPresheaf C).obj X = PEmpty := by
  rfl

/-- Negative check (L1417–1419): the initial presheaf `0` does not support disjunction elimination
for `sandqvistOr semAtom`, since `(sandqvistOr semAtom 0 0)` is inhabited over `Set.univ` while `0`
is empty everywhere. -/
theorem not_supportsDisjunction_initialPresheaf :
    ¬ SupportsDisjunction.{u, u} (sandqvistOr (semAtom (A := A)))
        (initialPresheaf (BaseCtx A)) := by
  intro h0
  let Z : (BaseCtx A)ᵒᵖ ⥤ Type u := initialPresheaf (BaseCtx A)
  obtain ⟨η⟩ := h0 Z Z
  let w₀ : (BaseCtx A)ᵒᵖ := op ⟨(Set.univ : Base A), []⟩
  let idZ : (Z.functorHom Z).obj w₀ :=
    { app := fun _ _ ↦ ↾PEmpty.elim
      naturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ PEmpty.elim x }
  let s₀ : (sandqvistOr semAtom Z Z).obj w₀ := fun p ↦
    { app := fun w₁ f₁ ↦ ↾fun _ ↦
        { app := fun w₂ f₂ ↦ ↾fun _ ↦
            BaseDeriv.app0 ⟨[], p⟩ (f₂.unop.le_base (f₁.unop.le_base (Set.mem_univ _))) rfl
          naturality := fun {w₂ w₃} g _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
            change BaseDeriv.app ⟨[], p⟩ _ _ = BaseDeriv.app ⟨[], p⟩ _ _
            exact congrArg (BaseDeriv.app ⟨[], p⟩ _) (funext fun i ↦ Fin.elim0 (by simpa using i)) }
      naturality := fun {w₁ w₁'} g₁ f₁ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Functor.HomObj.ext (funext fun w₂ ↦ funext fun f₂ ↦
          ConcreteCategory.hom_ext _ _ fun _ ↦ by
            change BaseDeriv.app ⟨[], p⟩ _ _ = BaseDeriv.app ⟨[], p⟩ _ _
            refine congrArg (BaseDeriv.app ⟨[], p⟩ _) ?_
            exact funext fun i ↦ Fin.elim0 (by simpa using i)) }
  exact PEmpty.elim (η.app w₀ (s₀, (idZ, idZ)))

private def semBotElimTo : ∀ φ : IntFormula A, semObj (IntFormula.bot : IntFormula A) ⟶ semObj φ
  | .var p => forallAtomsProj semAtom p
  | .bot => 𝟙 _
  | .and φ ψ => CartesianMonoidalCategory.lift (semBotElimTo φ) (semBotElimTo ψ)
  | .imp _ ψ => MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _ ≫ semBotElimTo ψ)
  | .or _ _ =>
      forallAtomsLift fun p ↦
        MonoidalClosed.curry <| MonoidalClosed.curry <|
          CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
            forallAtomsProj semAtom p

private noncomputable def semListProj :
    ∀ {L : List (IntFormula A)} {φ : IntFormula A}, φ ∈ L → (semList L ⟶ semObj φ)
  | [], _, h => nomatch h
  | ψ :: L, φ, h => by
      classical
      exact if hφ : φ = ψ then
        hφ ▸ CartesianMonoidalCategory.fst (semObj ψ) (semList L)
      else
        CartesianMonoidalCategory.snd (semObj ψ) (semList L) ≫
          semListProj ((List.mem_cons.mp h).resolve_left hφ)

/-- Proposition `\label{prop:presheaf-sound}` (L1422–1424): inductive interpretation of natural
deduction derivations `NJDeriv L φ` as morphisms `semList L ⟶ semObj φ` in the presheaf topos via
`supportsDisjunction_semObj`. -/
noncomputable def presheafSoundSem :
    ∀ {L : List (IntFormula A)} {φ : IntFormula A}, NJDeriv L φ → (semList L ⟶ semObj φ)
  | _, _, .hyp h => semListProj h
  | _, φ, .botE d => presheafSoundSem d ≫ semBotElimTo φ
  | _, _, .andI d₁ d₂ =>
      CartesianMonoidalCategory.lift (presheafSoundSem d₁) (presheafSoundSem d₂)
  | _, _, .andEL d => presheafSoundSem d ≫ CartesianMonoidalCategory.fst _ _
  | _, _, .andER d => presheafSoundSem d ≫ CartesianMonoidalCategory.snd _ _
  | _, _, .orIL d => presheafSoundSem d ≫ sandqvistOrInl semAtom _ _
  | _, _, .orIR d => presheafSoundSem d ≫ sandqvistOrInr semAtom _ _
  | _, χ, .orE d d₁ d₂ =>
      CartesianMonoidalCategory.lift (presheafSoundSem d)
        (CartesianMonoidalCategory.lift
          (MonoidalClosed.curry (presheafSoundSem d₁))
          (MonoidalClosed.curry (presheafSoundSem d₂))) ≫
        Classical.choice (supportsDisjunction_semObj χ _ _)
  | _, _, .impI d => MonoidalClosed.curry (presheafSoundSem d)
  | _, _, .impE d₁ d₂ =>
      CartesianMonoidalCategory.lift (presheafSoundSem d₁) (presheafSoundSem d₂) ≫
        (ihom.ev _).app _

/-- List-context categorical soundness from `presheafSoundSem`. -/
theorem catValidList_of_njDeriv_via_supportsDisjunction {L : List (IntFormula A)}
    {φ : IntFormula A} (d : NJDeriv L φ) : CatValidList L φ :=
  ⟨presheafSoundSem d⟩

/-- Set-context categorical soundness: `NJProvable Γ φ` implies
`CatValid Γ φ`. -/
theorem presheaf_soundness {Γ : Set (IntFormula A)} {φ : IntFormula A}
    (h : NJProvable Γ φ) : CatValid Γ φ := by
  rcases h with ⟨L, hL, ⟨d⟩⟩
  exact ⟨semSetToSemList hL ≫ presheafSoundSem d⟩

end SandqvistSoundness

end Papers.arxiv_2302_09031
