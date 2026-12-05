module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.ModelTheory.Basic
public import Papers.arxiv_2308_04910.Algebra

/-!
# Semiring Semantics for First-Order Logic

Relational vocabularies and instantiated literals, semiring interpretations, negation-normal-form
first-order formulas, finitary and infinitary valuations, the fundamental homomorphism property,
local and global isomorphisms, elementary equivalence, `m`-equivalence, and one-sided logical
preorders from Section 2 (together with core one-sided order definitions from Section 5.1) of
Brinke, Grädel, and Mrkonjić, *Ehrenfeucht–Fraïssé Games in Semiring Semantics*
(`arXiv:2308.04910v1`).

## Main declarations

* `Papers.arxiv_2308_04910.InstLiteral`, `Interp`, `Interp.IsModelDefining`: instantiated
  relational literals `Lit_A(τ)` and `S`-interpretations `π : Lit_A(τ) → S`.
* `Papers.arxiv_2308_04910.unaryLang`, `twoUnaryLang`, `binaryLang`: concrete relational
  vocabularies `{R}`, `{R₁, R₂}`, and `{E}` used across Sections 3–5.
* `Papers.arxiv_2308_04910.NNFFormula`, `Interp.evalFin`, `Interp.eval`: first-order formulas in
  negation normal form, quantifier rank `qr`, and finitary/infinitary semiring valuations.
* `Papers.arxiv_2308_04910.Interp.evalFin_comp`, `Interp.eval_comp`: Lemma (Fundamental
  Property) of Section 2.
* `Papers.arxiv_2308_04910.Interp.Iso`, `Interp.LocalIso`, `Interp.ElemEquivFin`,
  `Interp.RankEquivFin`, `Interp.ElemEquiv`, `Interp.RankEquiv`, `Interp.LocalLE`,
  `Interp.RankLEFin`, `Interp.RankLE`: isomorphism, local isomorphism, elementary and
  `m`-equivalence, and one-sided preorders.

## Source correspondence

* Section 2 (`sect:defs`, `BrinkeGraedelMrkonjic.tex` L600–629): Instantiated literals `Lit_A(τ)`,
  `S`-interpretations, model-defining interpretations, NNF valuation, Lemma (Fundamental Property),
  Isomorphism, Local isomorphism, Elementary equivalence, and `m`-equivalence.
* Section 4 (`BrinkeGraedelMrkonjic.tex` L1128–1132): Infinitary quantifier semantics.
* Section 5.1 (`BrinkeGraedelMrkonjic.tex` L1545–1549): One-sided literal and rank preorders.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2308_04910

open FirstOrder

universe u v w w' w'' s t

/-! ### Relational vocabularies, instantiated literals, and concrete signatures -/

/-- An instantiated relational literal `R ā` (`pos = true`) or `¬ R ā` (`pos = false`) over a
vocabulary `L` and universe `A`, representing `Lit_A(τ)` (`BrinkeGraedelMrkonjic.tex` L600). -/
@[ext]
structure InstLiteral (L : Language.{u, v}) (A : Type w) where
  /-- Arity of the relation symbol. -/
  arity : ℕ
  /-- Relation symbol `R ∈ τ`. -/
  rel : L.Relations arity
  /-- Polarity: `true` for `R ā`, `false` for `¬ R ā`. -/
  pos : Bool
  /-- Instantiated tuple `ā`. -/
  args : Fin arity → A

/-- Complementary literal `L̄` obtained by flipping polarity. -/
@[expose]
def InstLiteral.neg {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) : InstLiteral L A :=
  { l with pos := !l.pos }

@[simp]
theorem InstLiteral.neg_arity {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) :
    l.neg.arity = l.arity := by rfl

@[simp]
theorem InstLiteral.neg_rel {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) :
    l.neg.rel = l.rel := by rfl

@[simp]
theorem InstLiteral.neg_pos {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) :
    l.neg.pos = !l.pos := by rfl

@[simp]
theorem InstLiteral.neg_args {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) :
    l.neg.args = l.args := by rfl

@[simp]
theorem InstLiteral.neg_neg {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) :
    l.neg.neg = l := by
  cases l
  simp [InstLiteral.neg]

theorem InstLiteral.neg_ne_self {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) :
    l.neg ≠ l := by
  intro h
  have hp := congrArg InstLiteral.pos h
  cases l.pos <;> simp [InstLiteral.neg] at hp

/-- Image `σ(L)` of an instantiated literal under a map `σ : A → B` (`BrinkeGraedelMrkonjic.tex`
L617). -/
@[expose]
def InstLiteral.map {L : Language.{u, v}} {A : Type w} {B : Type w'} (σ : A → B)
    (l : InstLiteral L A) : InstLiteral L B where
  arity := l.arity
  rel := l.rel
  pos := l.pos
  args := σ ∘ l.args

@[simp]
theorem InstLiteral.map_id {L : Language.{u, v}} {A : Type w} (l : InstLiteral L A) :
    l.map id = l := by rfl

@[simp]
theorem InstLiteral.map_comp {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}
    (τ : B → C) (σ : A → B) (l : InstLiteral L A) :
    (l.map σ).map τ = l.map (τ ∘ σ) := by rfl

@[simp]
theorem InstLiteral.map_neg {L : Language.{u, v}} {A : Type w} {B : Type w'} (σ : A → B)
    (l : InstLiteral L A) : (l.neg).map σ = (l.map σ).neg := by rfl

instance instFiniteInstLiteral (L : Language.{u, v}) [Finite (Σ k, L.Relations k)] (A : Type w)
    [Finite A] : Finite (InstLiteral L A) := by
  cases nonempty_fintype (Σ k, L.Relations k)
  cases nonempty_fintype A
  refine Finite.of_equiv (Σ r : Σ k, L.Relations k, Bool × (Fin r.1 → A)) ?_
  exact
    { toFun := fun ⟨⟨k, R⟩, p, a⟩ ↦ ⟨k, R, p, a⟩
      invFun := fun ⟨k, R, p, a⟩ ↦ ⟨⟨k, R⟩, p, a⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Relational vocabulary `τ = {R}` with a single unary relation symbol. -/
def unaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

instance instIsRelationalUnaryLang : unaryLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyZeroUnaryLang : IsEmpty (unaryLang.Relations 0) :=
  inferInstanceAs (IsEmpty Empty)

instance instFiniteRelationsUnaryLang : Finite (Σ k, unaryLang.Relations k) := by
  refine Finite.of_equiv Unit ?_
  exact
    { toFun := fun _ ↦ ⟨1, ()⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, r⟩ ↦ by
        match k, r with
        | 1, () => rfl }

/-- Relational vocabulary `τ = {R₁, R₂}` with two unary relation symbols (`Bool`). -/
def twoUnaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Bool
    | _ => Empty

instance instIsRelationalTwoUnaryLang : twoUnaryLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyZeroTwoUnaryLang : IsEmpty (twoUnaryLang.Relations 0) :=
  inferInstanceAs (IsEmpty Empty)

instance instFiniteRelationsTwoUnaryLang : Finite (Σ k, twoUnaryLang.Relations k) := by
  refine Finite.of_equiv Bool ?_
  exact
    { toFun := fun b ↦ ⟨1, b⟩
      invFun := fun ⟨k, r⟩ ↦
        match k, r with
        | 1, b => b
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, r⟩ ↦ by
        match k, r with
        | 1, _ => rfl }

/-- Relational vocabulary `τ = {E}` with a single binary relation symbol. -/
def binaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

instance instIsRelationalBinaryLang : binaryLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyZeroBinaryLang : IsEmpty (binaryLang.Relations 0) :=
  inferInstanceAs (IsEmpty Empty)

instance instFiniteRelationsBinaryLang : Finite (Σ k, binaryLang.Relations k) := by
  refine Finite.of_equiv Unit ?_
  exact
    { toFun := fun _ ↦ ⟨2, ()⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, r⟩ ↦ by
        match k, r with
        | 2, () => rfl }

/-! ### Semiring interpretations, NNF formulas, valuations, and equivalences -/

/-- An `S`-interpretation `π : Lit_A(τ) → S` (`BrinkeGraedelMrkonjic.tex` L602–604). -/
@[ext]
structure Interp (L : Language.{u, v}) (A : Type w) (S : Type s) where
  /-- Valuation of instantiated relational literals. -/
  val : InstLiteral L A → S

instance instFunLikeInterp (L : Language.{u, v}) (A : Type w) (S : Type s) :
    FunLike (Interp L A S) (InstLiteral L A) S where
  coe := Interp.val
  coe_injective _ _ h := Interp.ext h

@[simp]
theorem Interp.mk_apply {L : Language.{u, v}} {A : Type w} {S : Type s}
    (f : InstLiteral L A → S) (l : InstLiteral L A) : (Interp.mk f) l = f l := by rfl

/-- An `S`-interpretation `π` is model-defining if for every complementary pair `(l, l.neg)`
exactly one of `π l` and `π l.neg` is `0` (`BrinkeGraedelMrkonjic.tex` L603–604). -/
def Interp.IsModelDefining {L : Language.{u, v}} {A : Type w} {S : Type s} [Zero S]
    (π : Interp L A S) : Prop :=
  ∀ l : InstLiteral L A, π l = 0 ↔ π l.neg ≠ 0

theorem Interp.isModelDefining_def {L : Language.{u, v}} {A : Type w} {S : Type s} [Zero S]
    (π : Interp L A S) :
    π.IsModelDefining = ∀ l : InstLiteral L A, π l = 0 ↔ π l.neg ≠ 0 := by rfl

@[simp]
theorem Interp.isModelDefining_iff {L : Language.{u, v}} {A : Type w} {S : Type s} [Zero S]
    {π : Interp L A S} :
    π.IsModelDefining ↔ ∀ l : InstLiteral L A, π l = 0 ↔ π l.neg ≠ 0 := by rfl

/-- Composition `h ∘ π` of an `S`-interpretation with a map `h : S → T`. -/
def Interp.mapVal {L : Language.{u, v}} {A : Type w} {S : Type s} {T : Type t}
    (h : S → T) (π : Interp L A S) : Interp L A T where
  val l := h (π l)

@[simp]
theorem Interp.mapVal_apply {L : Language.{u, v}} {A : Type w} {S : Type s} {T : Type t}
    (h : S → T) (π : Interp L A S) (l : InstLiteral L A) :
    π.mapVal h l = h (π l) := by rfl

/-- Induced subinterpretation on a subset `U : Set A`. -/
def Interp.restrict {L : Language.{u, v}} {A : Type w} {S : Type s}
    (π : Interp L A S) (U : Set A) : Interp L U S where
  val l := π (l.map Subtype.val)

@[simp]
theorem Interp.restrict_apply {L : Language.{u, v}} {A : Type w} {S : Type s}
    (π : Interp L A S) (U : Set A) (l : InstLiteral L U) :
    π.restrict U l = π (l.map Subtype.val) := by rfl

/-- First-order formulas in negation normal form over a relational vocabulary `L` with `n` free
variables (`BrinkeGraedelMrkonjic.tex` L606–610). -/
inductive NNFFormula (L : Language.{u, v}) : ℕ → Type (max u v) where
  /-- Truth constant `⊤` (empty conjunction). -/
  | verum {n : ℕ} : NNFFormula L n
  /-- Falsity constant `⊥` (empty disjunction). -/
  | falsum {n : ℕ} : NNFFormula L n
  /-- Equality literal `x_i = x_j`. -/
  | eq {n : ℕ} (i j : Fin n) : NNFFormula L n
  /-- Inequality literal `x_i ≠ x_j`. -/
  | ne {n : ℕ} (i j : Fin n) : NNFFormula L n
  /-- Relational literal `R x̄` or `¬ R x̄` in `Lit_n(τ)`. -/
  | lit {n : ℕ} (l : InstLiteral L (Fin n)) : NNFFormula L n
  /-- Disjunction `φ ∨ ψ`. -/
  | disj {n : ℕ} (φ ψ : NNFFormula L n) : NNFFormula L n
  /-- Conjunction `φ ∧ ψ`. -/
  | conj {n : ℕ} (φ ψ : NNFFormula L n) : NNFFormula L n
  /-- Existential quantification `∃ x, φ(x̄, x)`. -/
  | ex {n : ℕ} (φ : NNFFormula L (n + 1)) : NNFFormula L n
  /-- Universal quantification `∀ x, φ(x̄, x)`. -/
  | all {n : ℕ} (φ : NNFFormula L (n + 1)) : NNFFormula L n

/-- Quantifier rank `qr(φ)` of an NNF first-order formula. -/
def NNFFormula.qr {L : Language.{u, v}} : ∀ {n : ℕ}, NNFFormula L n → ℕ
  | _, .verum => 0
  | _, .falsum => 0
  | _, .eq _ _ => 0
  | _, .ne _ _ => 0
  | _, .lit _ => 0
  | _, .disj φ ψ => max φ.qr ψ.qr
  | _, .conj φ ψ => max φ.qr ψ.qr
  | _, .ex φ => φ.qr + 1
  | _, .all φ => φ.qr + 1

@[simp] theorem NNFFormula.qr_verum {L : Language.{u, v}} {n : ℕ} :
    (NNFFormula.verum (L := L) (n := n)).qr = 0 := by rfl
@[simp] theorem NNFFormula.qr_falsum {L : Language.{u, v}} {n : ℕ} :
    (NNFFormula.falsum (L := L) (n := n)).qr = 0 := by rfl
@[simp] theorem NNFFormula.qr_eq {L : Language.{u, v}} {n : ℕ} (i j : Fin n) :
    (NNFFormula.eq (L := L) i j).qr = 0 := by rfl
@[simp] theorem NNFFormula.qr_ne {L : Language.{u, v}} {n : ℕ} (i j : Fin n) :
    (NNFFormula.ne (L := L) i j).qr = 0 := by rfl
@[simp] theorem NNFFormula.qr_lit {L : Language.{u, v}} {n : ℕ} (l : InstLiteral L (Fin n)) :
    (NNFFormula.lit l).qr = 0 := by rfl
@[simp] theorem NNFFormula.qr_disj {L : Language.{u, v}} {n : ℕ} (φ ψ : NNFFormula L n) :
    (φ.disj ψ).qr = max φ.qr ψ.qr := by rfl
@[simp] theorem NNFFormula.qr_conj {L : Language.{u, v}} {n : ℕ} (φ ψ : NNFFormula L n) :
    (φ.conj ψ).qr = max φ.qr ψ.qr := by rfl
@[simp] theorem NNFFormula.qr_ex {L : Language.{u, v}} {n : ℕ} (φ : NNFFormula L (n + 1)) :
    φ.ex.qr = φ.qr + 1 := by rfl
@[simp] theorem NNFFormula.qr_all {L : Language.{u, v}} {n : ℕ} (φ : NNFFormula L (n + 1)) :
    φ.all.qr = φ.qr + 1 := by rfl

/-- De Morgan negation in negation normal form. -/
def NNFFormula.neg {L : Language.{u, v}} : ∀ {n : ℕ}, NNFFormula L n → NNFFormula L n
  | _, .verum => .falsum
  | _, .falsum => .verum
  | _, .eq i j => .ne i j
  | _, .ne i j => .eq i j
  | _, .lit l => .lit l.neg
  | _, .disj φ ψ => .conj φ.neg ψ.neg
  | _, .conj φ ψ => .disj φ.neg ψ.neg
  | _, .ex φ => .all φ.neg
  | _, .all φ => .ex φ.neg

@[simp]
theorem NNFFormula.qr_neg {L : Language.{u, v}} {n : ℕ} (φ : NNFFormula L n) :
    φ.neg.qr = φ.qr := by
  induction φ <;> simp [NNFFormula.neg, *]

/-- Finitary semiring valuation `π⟦φ(ā)⟧` on a finite universe `A` (`BrinkeGraedelMrkonjic.tex`
L606–610). -/
noncomputable def Interp.evalFin {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) : ∀ {n : ℕ}, NNFFormula L n → (Fin n → A) → S
  | _, .verum, _ => 1
  | _, .falsum, _ => 0
  | _, .eq i j, a => @ite _ (a i = a j) (Classical.propDecidable _) 1 0
  | _, .ne i j, a => @ite _ (a i ≠ a j) (Classical.propDecidable _) 1 0
  | _, .lit l, a => π (l.map a)
  | _, .disj φ ψ, a => π.evalFin φ a + π.evalFin ψ a
  | _, .conj φ ψ, a => π.evalFin φ a * π.evalFin ψ a
  | _, .ex φ, a => ∑ x : A, π.evalFin φ (Fin.snoc a x)
  | _, .all φ, a => ∏ x : A, π.evalFin φ (Fin.snoc a x)

@[simp] theorem Interp.evalFin_verum {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (a : Fin n → A) :
    π.evalFin .verum a = 1 := by rfl
@[simp] theorem Interp.evalFin_falsum {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (a : Fin n → A) :
    π.evalFin .falsum a = 0 := by rfl
@[simp] theorem Interp.evalFin_eq {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (i j : Fin n) (a : Fin n → A) :
    π.evalFin (.eq i j) a = @ite _ (a i = a j) (Classical.propDecidable _) 1 0 := by rfl
@[simp] theorem Interp.evalFin_ne {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (i j : Fin n) (a : Fin n → A) :
    π.evalFin (.ne i j) a = @ite _ (a i ≠ a j) (Classical.propDecidable _) 1 0 := by rfl
@[simp] theorem Interp.evalFin_lit {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (l : InstLiteral L (Fin n)) (a : Fin n → A) :
    π.evalFin (.lit l) a = π (l.map a) := by rfl
@[simp] theorem Interp.evalFin_disj {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (φ ψ : NNFFormula L n) (a : Fin n → A) :
    π.evalFin (.disj φ ψ) a = π.evalFin φ a + π.evalFin ψ a := by rfl
@[simp] theorem Interp.evalFin_conj {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (φ ψ : NNFFormula L n) (a : Fin n → A) :
    π.evalFin (.conj φ ψ) a = π.evalFin φ a * π.evalFin ψ a := by rfl
@[simp] theorem Interp.evalFin_ex {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (φ : NNFFormula L (n + 1)) (a : Fin n → A) :
    π.evalFin (.ex φ) a = ∑ x : A, π.evalFin φ (Fin.snoc a x) := by rfl
@[simp] theorem Interp.evalFin_all {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (π : Interp L A S) {n : ℕ} (φ : NNFFormula L (n + 1)) (a : Fin n → A) :
    π.evalFin (.all φ) a = ∏ x : A, π.evalFin φ (Fin.snoc a x) := by rfl

/-- Infinitary semiring valuation `π⟦φ(ā)⟧` over an arbitrary (possibly infinite) universe `A`
(`BrinkeGraedelMrkonjic.tex` L606–610 and L1128–1132). -/
noncomputable def Interp.eval {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) : ∀ {n : ℕ}, NNFFormula L n → (Fin n → A) → S
  | _, .verum, _ => 1
  | _, .falsum, _ => 0
  | _, .eq i j, a => @ite _ (a i = a j) (Classical.propDecidable _) 1 0
  | _, .ne i j, a => @ite _ (a i ≠ a j) (Classical.propDecidable _) 1 0
  | _, .lit l, a => π (l.map a)
  | _, .disj φ ψ, a => π.eval φ a + π.eval ψ a
  | _, .conj φ ψ, a => π.eval φ a * π.eval ψ a
  | _, .ex φ, a => isum fun x : A ↦ π.eval φ (Fin.snoc a x)
  | _, .all φ, a => iprod fun x : A ↦ π.eval φ (Fin.snoc a x)

@[simp] theorem Interp.eval_verum {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (a : Fin n → A) :
    π.eval .verum a = 1 := by rfl
@[simp] theorem Interp.eval_falsum {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (a : Fin n → A) :
    π.eval .falsum a = 0 := by rfl
@[simp] theorem Interp.eval_eq {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (i j : Fin n) (a : Fin n → A) :
    π.eval (.eq i j) a = @ite _ (a i = a j) (Classical.propDecidable _) 1 0 := by rfl
@[simp] theorem Interp.eval_ne {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (i j : Fin n) (a : Fin n → A) :
    π.eval (.ne i j) a = @ite _ (a i ≠ a j) (Classical.propDecidable _) 1 0 := by rfl
@[simp] theorem Interp.eval_lit {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (l : InstLiteral L (Fin n))
    (a : Fin n → A) : π.eval (.lit l) a = π (l.map a) := by rfl
@[simp] theorem Interp.eval_disj {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (φ ψ : NNFFormula L n) (a : Fin n → A) :
    π.eval (.disj φ ψ) a = π.eval φ a + π.eval ψ a := by rfl
@[simp] theorem Interp.eval_conj {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (φ ψ : NNFFormula L n) (a : Fin n → A) :
    π.eval (.conj φ ψ) a = π.eval φ a * π.eval ψ a := by rfl
@[simp] theorem Interp.eval_ex {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (φ : NNFFormula L (n + 1)) (a : Fin n → A) :
    π.eval (.ex φ) a = isum fun x : A ↦ π.eval φ (Fin.snoc a x) := by rfl
@[simp] theorem Interp.eval_all {L : Language.{u, v}} {A : Type w} {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (φ : NNFFormula L (n + 1)) (a : Fin n → A) :
    π.eval (.all φ) a = iprod fun x : A ↦ π.eval φ (Fin.snoc a x) := by rfl

/-- On finite universes, `eval` coincides with `evalFin`. -/
theorem Interp.eval_eq_evalFin {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    [InfinitarySemiring S] (π : Interp L A S) {n : ℕ} (φ : NNFFormula L n) (a : Fin n → A) :
    π.eval φ a = π.evalFin φ a := by
  induction φ with
  | verum | falsum | eq _ _ | ne _ _ | lit _ => rfl
  | disj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex φ ih => simp [ih]
  | all φ ih => simp [ih]

/-- **Lemma (Fundamental Property)**, finitary version (`BrinkeGraedelMrkonjic.tex` L612–615):
for any finite universe `A` and semiring homomorphism `h : S →+* T`,
`h (π⟦φ(ā)⟧) = (h ∘ π)⟦φ(ā)⟧`. -/
theorem Interp.evalFin_comp {L : Language.{u, v}} {A : Type w} [Fintype A] {S : Type s}
    {T : Type t} [CommSemiring S] [CommSemiring T] (h : S →+* T) (π : Interp L A S)
    {n : ℕ} (φ : NNFFormula L n) (a : Fin n → A) :
    h (π.evalFin φ a) = (π.mapVal h).evalFin φ a := by
  induction φ with
  | verum => simp
  | falsum => simp
  | eq i j =>
    classical
    by_cases hij : a i = a j <;> simp [hij]
  | ne i j =>
    classical
    by_cases hij : a i = a j <;> simp [hij]
  | lit _ => rfl
  | disj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex φ ih => simp [map_sum, ih]
  | all φ ih => simp [map_prod, ih]

/-- **Lemma (Fundamental Property)**, infinitary version (`BrinkeGraedelMrkonjic.tex` L612–615,
L1489): for any infinitary semiring homomorphism `h : InfinitaryHom S T`,
`h (π⟦φ(ā)⟧) = (h ∘ π)⟦φ(ā)⟧`. -/
theorem Interp.eval_comp {L : Language.{u, v}} {A : Type w} {S : Type s} {T : Type t}
    [InfinitarySemiring S] [InfinitarySemiring T] (h : InfinitaryHom S T) (π : Interp L A S)
    {n : ℕ} (φ : NNFFormula L n) (a : Fin n → A) :
    h (π.eval φ a) = (π.mapVal h).eval φ a := by
  induction φ with
  | verum => simp
  | falsum => simp
  | eq i j =>
    classical
    by_cases hij : a i = a j <;> simp [hij]
  | ne i j =>
    classical
    by_cases hij : a i = a j <;> simp [hij]
  | lit _ => rfl
  | disj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex φ ih =>
    simp only [Interp.eval_ex, InfinitaryHom.map_isum]
    congr 1
    ext x
    exact ih (Fin.snoc a x)
  | all φ ih =>
    simp only [Interp.eval_all, InfinitaryHom.map_iprod]
    congr 1
    ext x
    exact ih (Fin.snoc a x)

/-! ### Isomorphism, local isomorphism, elementary/`m`-equivalence, and one-sided orders -/

/-- Bundled isomorphism `σ : A ≃ B` between `S`-interpretations `π_A` and `π_B`
(`BrinkeGraedelMrkonjic.tex` L619–621). -/
structure Interp.Iso {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    (πA : Interp L A S) (πB : Interp L B S) where
  /-- Underlying bijection `A ≃ B`. -/
  equiv : A ≃ B
  /-- Preservation of instantiated literal valuations. -/
  map_lit' : ∀ l : InstLiteral L A, πA l = πB (l.map equiv)

/-- Existence of an isomorphism `π_A ≅ π_B`. -/
def Interp.Isomorphic {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    (πA : Interp L A S) (πB : Interp L B S) : Prop :=
  Nonempty (Interp.Iso πA πB)

@[simp]
theorem Interp.isomorphic_iff {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {πA : Interp L A S} {πB : Interp L B S} :
    Interp.Isomorphic πA πB ↔ Nonempty (Interp.Iso πA πB) := by rfl

/-- Local isomorphism `ā ↦ b̄` between `(π_A, ā)` and `(π_B, b̄)` (`BrinkeGraedelMrkonjic.tex`
L620–621): `a_i = a_j ↔ b_i = b_j` (so `a_i ↦ b_i` is a bijection `{a_1,…,a_n} ≃ {b_1,…,b_n}`)
and `π_A(l(ā)) = π_B(l(b̄))` for every `l ∈ Lit_n(τ)`. -/
def Interp.LocalIso {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) : Prop :=
  (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
    ∀ l : InstLiteral L (Fin n), πA (l.map a) = πB (l.map b)

@[simp]
theorem Interp.localIso_iff {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {n : ℕ} {πA : Interp L A S} {a : Fin n → A} {πB : Interp L B S} {b : Fin n → B} :
    Interp.LocalIso πA a πB b ↔
      (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
        ∀ l : InstLiteral L (Fin n), πA (l.map a) = πB (l.map b) := by rfl

/-- `LocalIso` is equivalent to the existence of an `Interp.Iso` between the induced
subinterpretations on `Set.range a` and `Set.range b` sending `a i` to `b i`
(`BrinkeGraedelMrkonjic.tex` L620–621). -/
theorem Interp.localIso_iff_restrict_iso {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    Interp.LocalIso πA a πB b ↔
      ∃ σ : Interp.Iso (πA.restrict (Set.range a)) (πB.restrict (Set.range b)),
        ∀ i : Fin n, (σ.equiv ⟨a i, ⟨i, rfl⟩⟩).1 = b i := by
  constructor
  · rintro ⟨heq, hlit⟩
    classical
    have hidx (x : Set.range a) : ∃ i : Fin n, a i = x.1 := x.2
    choose idx hidx_eq using hidx
    have hidxB (y : Set.range b) : ∃ i : Fin n, b i = y.1 := y.2
    choose idxB hidxB_eq using hidxB
    let e : Set.range a ≃ Set.range b :=
      { toFun := fun x ↦ ⟨b (idx x), ⟨idx x, rfl⟩⟩
        invFun := fun y ↦ ⟨a (idxB y), ⟨idxB y, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hb : b (idxB ⟨b (idx x), ⟨idx x, rfl⟩⟩) = b (idx x) := hidxB_eq _
          exact ((heq _ _).mpr hb).trans (hidx_eq x)
        right_inv := fun y ↦ Subtype.ext <| by
          have ha : a (idx ⟨a (idxB y), ⟨idxB y, rfl⟩⟩) = a (idxB y) := hidx_eq _
          exact ((heq _ _).mp ha).trans (hidxB_eq y) }
    refine ⟨⟨e, fun l ↦ ?_⟩, fun i ↦ ?_⟩
    · simp only [Interp.restrict_apply]
      let l₀ : InstLiteral L (Fin n) := ⟨l.arity, l.rel, l.pos, fun k ↦ idx (l.args k)⟩
      have hl1 : l.map Subtype.val = l₀.map a := by
        ext
        · rfl
        · rfl
        · rfl
        · exact heq_of_eq (funext fun k ↦ (hidx_eq (l.args k)).symm)
      have hl2 : (l.map e).map Subtype.val = l₀.map b := by
        ext <;> rfl
      rw [hl1, hl2]
      exact hlit l₀
    · exact (heq _ i).mp (hidx_eq ⟨a i, ⟨i, rfl⟩⟩)
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i j ↦ ?_, fun l ↦ ?_⟩
    · constructor
      · intro hij
        have h1 : (⟨a i, ⟨i, rfl⟩⟩ : Set.range a) = ⟨a j, ⟨j, rfl⟩⟩ := Subtype.ext hij
        have h2 := congrArg (fun x ↦ (σ.equiv x).1) h1
        exact (hσ i).symm.trans (h2.trans (hσ j))
      · intro hij
        have h1 : σ.equiv ⟨a i, ⟨i, rfl⟩⟩ = σ.equiv ⟨a j, ⟨j, rfl⟩⟩ :=
          Subtype.ext ((hσ i).trans (hij.trans (hσ j).symm))
        exact congrArg Subtype.val (σ.equiv.injective h1)
    · let l' : InstLiteral L (Set.range a) := l.map fun i : Fin n ↦ ⟨a i, ⟨i, rfl⟩⟩
      have h := σ.map_lit' l'
      simp only [Interp.restrict_apply] at h
      have hl1 : l'.map Subtype.val = l.map a := by rfl
      have hl2 : (l'.map σ.equiv).map Subtype.val = l.map b := by
        ext
        · rfl
        · rfl
        · rfl
        · exact heq_of_eq (funext fun k ↦ hσ (l.args k))
      rwa [hl1, hl2] at h

/-- Isomorphisms preserve finitary valuations (`BrinkeGraedelMrkonjic.tex` L627). -/
theorem Interp.Iso.evalFin_eq {L : Language.{u, v}} {A : Type w} {B : Type w'} [Fintype A]
    [Fintype B] {S : Type s} [CommSemiring S] {πA : Interp L A S} {πB : Interp L B S}
    (σ : Interp.Iso πA πB) {n : ℕ} (φ : NNFFormula L n) (a : Fin n → A) :
    πA.evalFin φ a = πB.evalFin φ (σ.equiv ∘ a) := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | eq i j =>
    classical
    simp [σ.equiv.injective.eq_iff]
  | ne i j =>
    classical
    simp [σ.equiv.injective.eq_iff]
  | lit l =>
    simpa [InstLiteral.map_comp] using σ.map_lit' (l.map a)
  | disj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex φ ih =>
    simp only [Interp.evalFin_ex]
    rw [← Equiv.sum_comp σ.equiv]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsnoc : σ.equiv ∘ Fin.snoc a x = Fin.snoc (σ.equiv ∘ a) (σ.equiv x) := by
      ext k
      cases k using Fin.lastCases <;> simp
    rw [ih (Fin.snoc a x), hsnoc]
  | all φ ih =>
    simp only [Interp.evalFin_all]
    rw [← Equiv.prod_comp σ.equiv]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hsnoc : σ.equiv ∘ Fin.snoc a x = Fin.snoc (σ.equiv ∘ a) (σ.equiv x) := by
      ext k
      cases k using Fin.lastCases <;> simp
    rw [ih (Fin.snoc a x), hsnoc]

/-- Isomorphisms preserve infinitary valuations (`BrinkeGraedelMrkonjic.tex` L627). -/
theorem Interp.Iso.eval_eq {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    [InfinitarySemiring S] {πA : Interp L A S} {πB : Interp L B S}
    (σ : Interp.Iso πA πB) {n : ℕ} (φ : NNFFormula L n) (a : Fin n → A) :
    πA.eval φ a = πB.eval φ (σ.equiv ∘ a) := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | eq i j =>
    classical
    simp [σ.equiv.injective.eq_iff]
  | ne i j =>
    classical
    simp [σ.equiv.injective.eq_iff]
  | lit l =>
    simpa [InstLiteral.map_comp] using σ.map_lit' (l.map a)
  | disj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex φ ih =>
    simp only [Interp.eval_ex]
    rw [← isum_comp_equiv σ.equiv]
    congr 1
    ext x
    have hsnoc : σ.equiv ∘ Fin.snoc a x = Fin.snoc (σ.equiv ∘ a) (σ.equiv x) := by
      ext k
      cases k using Fin.lastCases <;> simp
    simp only [Function.comp_apply]
    rw [ih (Fin.snoc a x), hsnoc]
  | all φ ih =>
    simp only [Interp.eval_all]
    rw [← iprod_comp_equiv σ.equiv]
    congr 1
    ext x
    have hsnoc : σ.equiv ∘ Fin.snoc a x = Fin.snoc (σ.equiv ∘ a) (σ.equiv x) := by
      ext k
      cases k using Fin.lastCases <;> simp
    simp only [Function.comp_apply]
    rw [ih (Fin.snoc a x), hsnoc]

/-- Elementary equivalence `(π_A, ā) ≡ (π_B, b̄)` on finite universes (`BrinkeGraedelMrkonjic.tex`
L623–625). -/
def Interp.ElemEquivFin {L : Language.{u, v}} {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    {S : Type s} [CommSemiring S] {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L n, πA.evalFin φ a = πB.evalFin φ b

theorem Interp.elemEquivFin_def {L : Language.{u, v}} {A : Type w} {B : Type w'} [Fintype A]
    [Fintype B] {S : Type s} [CommSemiring S] {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) :
    Interp.ElemEquivFin πA a πB b = ∀ φ : NNFFormula L n, πA.evalFin φ a = πB.evalFin φ b := by rfl

/-- `m`-equivalence `(π_A, ā) ≡_m (π_B, b̄)` on finite universes (`BrinkeGraedelMrkonjic.tex`
L624–625). -/
def Interp.RankEquivFin {L : Language.{u, v}} {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    {S : Type s} [CommSemiring S] (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.evalFin φ a = πB.evalFin φ b

theorem Interp.rankEquivFin_def {L : Language.{u, v}} {A : Type w} {B : Type w'} [Fintype A]
    [Fintype B] {S : Type s} [CommSemiring S] (m : ℕ) {n : ℕ} (πA : Interp L A S)
    (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    Interp.RankEquivFin m πA a πB b =
      ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.evalFin φ a = πB.evalFin φ b := by rfl

/-- Elementary equivalence `(π_A, ā) ≡ (π_B, b̄)` over arbitrary universes
(`BrinkeGraedelMrkonjic.tex` L623–625). -/
def Interp.ElemEquiv {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    [InfinitarySemiring S] {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L n, πA.eval φ a = πB.eval φ b

theorem Interp.elemEquiv_def {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    [InfinitarySemiring S] {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) :
    Interp.ElemEquiv πA a πB b = ∀ φ : NNFFormula L n, πA.eval φ a = πB.eval φ b := by rfl

/-- `m`-equivalence `(π_A, ā) ≡_m (π_B, b̄)` over arbitrary universes (`BrinkeGraedelMrkonjic.tex`
L624–625). -/
def Interp.RankEquiv {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    [InfinitarySemiring S] (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.eval φ a = πB.eval φ b

theorem Interp.rankEquiv_def {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    [InfinitarySemiring S] (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) :
    Interp.RankEquiv m πA a πB b =
      ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.eval φ a = πB.eval φ b := by rfl

theorem Interp.elemEquiv_iff_forall_rankEquiv {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} [InfinitarySemiring S] {n : ℕ} {πA : Interp L A S} {a : Fin n → A}
    {πB : Interp L B S} {b : Fin n → B} :
    Interp.ElemEquiv πA a πB b ↔ ∀ m : ℕ, Interp.RankEquiv m πA a πB b :=
  ⟨fun h _ φ _ ↦ h φ, fun h φ ↦ h φ.qr φ le_rfl⟩

@[simp]
theorem Interp.rankEquiv_eq_rankEquivFin {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [Fintype A] [Fintype B] {S : Type s} [InfinitarySemiring S] (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    Interp.RankEquiv m πA a πB b ↔ Interp.RankEquivFin m πA a πB b := by
  simp only [Interp.RankEquiv, Interp.RankEquivFin, Interp.eval_eq_evalFin]

@[simp]
theorem Interp.elemEquiv_eq_elemEquivFin {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [Fintype A] [Fintype B] {S : Type s} [InfinitarySemiring S] {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    Interp.ElemEquiv πA a πB b ↔ Interp.ElemEquivFin πA a πB b := by
  simp only [Interp.ElemEquiv, Interp.ElemEquivFin, Interp.eval_eq_evalFin]

/-- Isomorphic `S`-interpretations are elementarily equivalent (`BrinkeGraedelMrkonjic.tex` L627).
-/
theorem Interp.Isomorphic.elemEquiv {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} [InfinitarySemiring S] {πA : Interp L A S} {πB : Interp L B S}
    (h : Interp.Isomorphic πA πB) :
    Interp.ElemEquiv πA (Fin.elim0 : Fin 0 → A) πB (Fin.elim0 : Fin 0 → B) := by
  obtain ⟨σ⟩ := h
  intro φ
  have heq : (σ.equiv ∘ (Fin.elim0 : Fin 0 → A)) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [σ.eval_eq φ Fin.elim0, heq]

/-- Isomorphic finite `S`-interpretations are elementarily equivalent (`BrinkeGraedelMrkonjic.tex`
L627). -/
theorem Interp.Isomorphic.elemEquivFin {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [Fintype A] [Fintype B] {S : Type s} [CommSemiring S] {πA : Interp L A S} {πB : Interp L B S}
    (h : Interp.Isomorphic πA πB) :
    Interp.ElemEquivFin πA (Fin.elim0 : Fin 0 → A) πB (Fin.elim0 : Fin 0 → B) := by
  obtain ⟨σ⟩ := h
  intro φ
  have heq : (σ.equiv ∘ (Fin.elim0 : Fin 0 → A)) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [σ.evalFin_eq φ Fin.elim0, heq]

/-- One-sided literal inequality `(π_A, ā) ≤ (π_B, b̄)` (`BrinkeGraedelMrkonjic.tex` L1547):
equality/inequality literals hold (`a_i = a_j ↔ b_i = b_j`) and `π_A(l(ā)) ≤ π_B(l(b̄))` for every
`l ∈ Lit_n(τ)`. -/
def Interp.LocalLE {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s} [LE S]
    {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) : Prop :=
  (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
    ∀ l : InstLiteral L (Fin n), πA (l.map a) ≤ πB (l.map b)

@[simp]
theorem Interp.localLE_iff {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s} [LE S]
    {n : ℕ} {πA : Interp L A S} {a : Fin n → A} {πB : Interp L B S} {b : Fin n → B} :
    Interp.LocalLE πA a πB b ↔
      (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
        ∀ l : InstLiteral L (Fin n), πA (l.map a) ≤ πB (l.map b) := by rfl

/-- One-sided `m`-preorder `(π_A, ā) ⪯_m (π_B, b̄)` on finite universes
(`BrinkeGraedelMrkonjic.tex` L1548). -/
def Interp.RankLEFin {L : Language.{u, v}} {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    {S : Type s} [CommSemiring S] [LE S] (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.evalFin φ a ≤ πB.evalFin φ b

theorem Interp.rankLEFin_def {L : Language.{u, v}} {A : Type w} {B : Type w'} [Fintype A]
    [Fintype B] {S : Type s} [CommSemiring S] [LE S] (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    Interp.RankLEFin m πA a πB b =
      ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.evalFin φ a ≤ πB.evalFin φ b := by rfl

/-- One-sided `m`-preorder `(π_A, ā) ⪯_m (π_B, b̄)` over arbitrary universes
(`BrinkeGraedelMrkonjic.tex` L1548). -/
def Interp.RankLE {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    [InfinitarySemiring S] (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.eval φ a ≤ πB.eval φ b

theorem Interp.rankLE_def {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    [InfinitarySemiring S] (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    Interp.RankLE m πA a πB b =
      ∀ φ : NNFFormula L n, φ.qr ≤ m → πA.eval φ a ≤ πB.eval φ b := by rfl

@[simp]
theorem Interp.rankLE_eq_rankLEFin {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [Fintype A] [Fintype B] {S : Type s} [InfinitarySemiring S] (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    Interp.RankLE m πA a πB b ↔ Interp.RankLEFin m πA a πB b := by
  simp only [Interp.RankLE, Interp.RankLEFin, Interp.eval_eq_evalFin]

end Papers.arxiv_2308_04910
