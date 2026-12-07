module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero,
"An alternative definition of tense operators on residuated lattices",
arXiv:2312.10876 (v1), https://arxiv.org/abs/2312.10876.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Papers.arxiv_2312_10876.KalmanEquivalence

/-!
# First-Order Languages and Varieties of Tense Algebras

This module formalizes the first-order algebraic languages `tDRLLang` (`∧, ∨, *, ⇒, G, F, H, P,
~, c, 0, 1`) and `tICRLLang` (`∧, ∨, *, →, G, F, H, P, 0, 1`), the model classes `tDRLClass` and
`tICRLClass` in `Set (Bundled L.Structure)` (proved to be equational varieties
`FirstOrder.Language.IsEquationalVariety`), and the homomorphism/isomorphism equivalences for
Section 7 of Calomino, Pelaitay, and Zuluaga Botero,
*An alternative definition of tense operators on residuated lattices* (`arXiv:2312.10876v1`).

## Main declarations

- `tDRLLang`, `tICRLLang`: first-order algebraic languages of tense DRL-algebras and tense
  ICRDL-algebras.
- `instTDRLStructureOfAlgebra`, `instTICRLStructureOfAlgebra`, `tenseDRLHomEquiv`,
  `tenseICRDLHomEquiv`, `TenseICRDLEquiv`.
- `tDRLClass`, `tICRLClass`, `isEquationalVariety_tDRLClass`, `isEquationalVariety_tICRLClass`.
- `tenseDRLAlgebraOfModels`, `strongTenseICRDLAlgebraOfModels`, `quotientStrongTenseICRDLAlgebra`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 7
(lines 853–860, 1018–1034).
-/

public section

namespace Papers.arxiv_2312_10876

open FirstOrder FirstOrder.Language CategoryTheory

universe u v

/-! ### First-Order Algebraic Languages `tDRLLang` and `tICRLLang` -/

/-- Nullary function symbols `c, 0, 1` of the language `L_{tDRL}`. -/
inductive TDRLConst : Type
  | center | bot | top
  deriving DecidableEq

/-- Unary function symbols `G, F, H, P, ~` of `L_{tDRL}`. -/
inductive TDRLUnary : Type
  | G | F | H | P | inv
  deriving DecidableEq

/-- Binary function symbols `∧, ∨, *, ⇒` of `L_{tDRL}`. -/
inductive TDRLBinary : Type
  | inf | sup | mul | himp
  deriving DecidableEq

/-- Function symbols of `tDRLLang` indexed by arity. -/
@[expose]
def TDRLFunctions : ℕ → Type
  | 0 => TDRLConst
  | 1 => TDRLUnary
  | 2 => TDRLBinary
  | _ + 3 => Empty

/-- First-order algebraic language `L_{tDRL}` of tense DRL-algebras (`∧, ∨, *, ⇒, G, F, H, P, ~,
c, 0, 1`). -/
@[expose]
def tDRLLang : Language.{0, 0} where
  Functions := TDRLFunctions
  Relations _ := Empty

/-- `tDRLLang` has no relation symbols (`IsAlgebraic`). -/
instance instIsAlgebraicTDRLLang : tDRLLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Nullary function symbols `0, 1` of the language `L_{tICRL}`. -/
inductive TICRLConst : Type
  | bot | top
  deriving DecidableEq

/-- Unary function symbols `G, F, H, P` of `L_{tICRL}`. -/
inductive TICRLUnary : Type
  | G | F | H | P
  deriving DecidableEq

/-- Binary function symbols `∧, ∨, *, →` of `L_{tICRL}`. -/
inductive TICRLBinary : Type
  | inf | sup | mul | himp
  deriving DecidableEq

/-- Function symbols of `tICRLLang` indexed by arity. -/
@[expose]
def TICRLFunctions : ℕ → Type
  | 0 => TICRLConst
  | 1 => TICRLUnary
  | 2 => TICRLBinary
  | _ + 3 => Empty

/-- First-order algebraic language `L_{tICRL}` of tense ICRDL-algebras (`∧, ∨, *, →, G, F, H, P,
0, 1`). -/
@[expose]
def tICRLLang : Language.{0, 0} where
  Functions := TICRLFunctions
  Relations _ := Empty

/-- `tICRLLang` has no relation symbols (`IsAlgebraic`). -/
instance instIsAlgebraicTICRLLang : tICRLLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-! ### Canonical `Structure` Instances and Homomorphism Equivalences -/

/-- Canonical `tDRLLang.Structure` induced by a `TenseDRLAlgebra`. -/
@[expose, instance_reducible]
def instTDRLStructureOfAlgebra (A : Type u) [TenseDRLAlgebra A] : tDRLLang.Structure A where
  funMap {n} f xs :=
    match n, f with
    | 0, .center => DRLAlgebra.center
    | 0, .bot => ⊥
    | 0, .top => ⊤
    | 1, .G => TenseDRLAlgebra.G (xs 0)
    | 1, .F => TenseDRLAlgebra.F (xs 0)
    | 1, .H => TenseDRLAlgebra.H (xs 0)
    | 1, .P => TenseDRLAlgebra.P (xs 0)
    | 1, .inv => DRLAlgebra.inv (xs 0)
    | 2, .inf => xs 0 ⊓ xs 1
    | 2, .sup => xs 0 ⊔ xs 1
    | 2, .mul => xs 0 * xs 1
    | 2, .himp => xs 0 ⇨ xs 1
    | _ + 3, f => Empty.elim f
  RelMap {_} r _ := Empty.elim r

/-- Canonical `tICRLLang.Structure` induced by a `TenseICRDLAlgebra`. -/
@[expose, instance_reducible]
def instTICRLStructureOfAlgebra (L : Type u) [TenseICRDLAlgebra L] : tICRLLang.Structure L where
  funMap {n} f xs :=
    match n, f with
    | 0, .bot => ⊥
    | 0, .top => ⊤
    | 1, .G => TenseICRDLAlgebra.G (xs 0)
    | 1, .F => TenseICRDLAlgebra.F (xs 0)
    | 1, .H => TenseICRDLAlgebra.H (xs 0)
    | 1, .P => TenseICRDLAlgebra.P (xs 0)
    | 2, .inf => xs 0 ⊓ xs 1
    | 2, .sup => xs 0 ⊔ xs 1
    | 2, .mul => xs 0 * xs 1
    | 2, .himp => xs 0 ⇨ xs 1
    | _ + 3, f => Empty.elim f
  RelMap {_} r _ := Empty.elim r

section HomEquiv

/-- Equivalence between `TenseDRLHom A B` and first-order homomorphisms `A →[tDRLLang] B` when
equipped with matching `tDRLLang.Structure`s. -/
@[expose]
def tenseDRLHomEquivWithStr {A : Type u} {B : Type v}
    [TenseDRLAlgebra A] [TenseDRLAlgebra B]
    [strA : tDRLLang.Structure A] [strB : tDRLLang.Structure B]
    (hA : instTDRLStructureOfAlgebra A = strA) (hB : instTDRLStructureOfAlgebra B = strB) :
    TenseDRLHom A B ≃ (A →[tDRLLang] B) where
  toFun φ :=
    { toFun := φ
      map_fun' {n} f xs := by
        subst hA; subst hB
        cases n with
        | zero =>
          cases f
          · exact φ.map_center
          · exact φ.map_bot
          · exact φ.map_top
        | succ n =>
          cases n with
          | zero =>
            cases f
            · exact φ.map_G (xs 0)
            · exact φ.map_F (xs 0)
            · exact φ.map_H (xs 0)
            · exact φ.map_P (xs 0)
            · exact φ.map_inv (xs 0)
          | succ n =>
            cases n with
            | zero =>
              cases f
              · exact φ.map_inf (xs 0) (xs 1)
              · exact φ.map_sup (xs 0) (xs 1)
              · exact φ.map_mul (xs 0) (xs 1)
              · exact φ.map_himp (xs 0) (xs 1)
            | succ _ => exact Empty.elim f
      map_rel' {_} r _ := Empty.elim r }
  invFun ψ :=
    { toFun := ψ
      map_sup' x y := by
        have hm := ψ.map_fun (n := 2) TDRLBinary.sup ![x, y]; subst hA; subst hB; exact hm
      map_inf' x y := by
        have hm := ψ.map_fun (n := 2) TDRLBinary.inf ![x, y]; subst hA; subst hB; exact hm
      map_mul' x y := by
        have hm := ψ.map_fun (n := 2) TDRLBinary.mul ![x, y]; subst hA; subst hB; exact hm
      map_inv' x := by
        have hm := ψ.map_fun (n := 1) TDRLUnary.inv ![x]; subst hA; subst hB; exact hm
      map_center' := by
        have hm := ψ.map_fun (n := 0) TDRLConst.center ![]; subst hA; subst hB; exact hm
      map_bot' := by
        have hm := ψ.map_fun (n := 0) TDRLConst.bot ![]; subst hA; subst hB; exact hm
      map_top' := by
        have hm := ψ.map_fun (n := 0) TDRLConst.top ![]; subst hA; subst hB; exact hm
      map_G' x := by
        have hm := ψ.map_fun (n := 1) TDRLUnary.G ![x]; subst hA; subst hB; exact hm
      map_H' x := by
        have hm := ψ.map_fun (n := 1) TDRLUnary.H ![x]; subst hA; subst hB; exact hm }
  left_inv φ := TenseDRLHom.ext fun _ ↦ rfl
  right_inv ψ := Hom.ext fun _ ↦ rfl

/-- Equivalence between `TenseDRLHom A B` and first-order homomorphisms `A →[tDRLLang] B` for
canonical `instTDRLStructureOfAlgebra` instances. -/
@[expose]
def tenseDRLHomEquiv (A : Type u) (B : Type v) [TenseDRLAlgebra A] [TenseDRLAlgebra B] :
    let _ := instTDRLStructureOfAlgebra A
    let _ := instTDRLStructureOfAlgebra B
    TenseDRLHom A B ≃ (A →[tDRLLang] B) :=
  let _ := instTDRLStructureOfAlgebra A
  let _ := instTDRLStructureOfAlgebra B
  tenseDRLHomEquivWithStr rfl rfl

/-- Equivalence between `TenseICRDLHom L M` and first-order homomorphisms `L →[tICRLLang] M` when
equipped with matching `tICRLLang.Structure`s. -/
@[expose]
def tenseICRDLHomEquivWithStr {L : Type u} {M : Type v}
    [TenseICRDLAlgebra L] [TenseICRDLAlgebra M]
    [strL : tICRLLang.Structure L] [strM : tICRLLang.Structure M]
    (hL : instTICRLStructureOfAlgebra L = strL) (hM : instTICRLStructureOfAlgebra M = strM) :
    TenseICRDLHom L M ≃ (L →[tICRLLang] M) where
  toFun φ :=
    { toFun := φ
      map_fun' {n} f xs := by
        subst hL; subst hM
        cases n with
        | zero =>
          cases f
          · exact φ.map_bot
          · exact φ.map_top
        | succ n =>
          cases n with
          | zero =>
            cases f
            · exact φ.map_G (xs 0)
            · exact φ.map_F (xs 0)
            · exact φ.map_H (xs 0)
            · exact φ.map_P (xs 0)
          | succ n =>
            cases n with
            | zero =>
              cases f
              · exact φ.map_inf (xs 0) (xs 1)
              · exact φ.map_sup (xs 0) (xs 1)
              · exact φ.map_mul (xs 0) (xs 1)
              · exact φ.map_himp (xs 0) (xs 1)
            | succ _ => exact Empty.elim f
      map_rel' {_} r _ := Empty.elim r }
  invFun ψ :=
    { toFun := ψ
      map_sup' x y := by
        have hm := ψ.map_fun (n := 2) TICRLBinary.sup ![x, y]; subst hL; subst hM; exact hm
      map_inf' x y := by
        have hm := ψ.map_fun (n := 2) TICRLBinary.inf ![x, y]; subst hL; subst hM; exact hm
      map_mul' x y := by
        have hm := ψ.map_fun (n := 2) TICRLBinary.mul ![x, y]; subst hL; subst hM; exact hm
      map_himp' x y := by
        have hm := ψ.map_fun (n := 2) TICRLBinary.himp ![x, y]; subst hL; subst hM; exact hm
      map_bot' := by
        have hm := ψ.map_fun (n := 0) TICRLConst.bot ![]; subst hL; subst hM; exact hm
      map_top' := by
        have hm := ψ.map_fun (n := 0) TICRLConst.top ![]; subst hL; subst hM; exact hm
      map_G' x := by
        have hm := ψ.map_fun (n := 1) TICRLUnary.G ![x]; subst hL; subst hM; exact hm
      map_H' x := by
        have hm := ψ.map_fun (n := 1) TICRLUnary.H ![x]; subst hL; subst hM; exact hm
      map_F' x := by
        have hm := ψ.map_fun (n := 1) TICRLUnary.F ![x]; subst hL; subst hM; exact hm
      map_P' x := by
        have hm := ψ.map_fun (n := 1) TICRLUnary.P ![x]; subst hL; subst hM; exact hm }
  left_inv φ := TenseICRDLHom.ext fun _ ↦ rfl
  right_inv ψ := Hom.ext fun _ ↦ rfl

/-- Equivalence between `TenseICRDLHom L M` and first-order homomorphisms `L →[tICRLLang] M` for
canonical `instTICRLStructureOfAlgebra` instances. -/
@[expose]
def tenseICRDLHomEquiv (L : Type u) (M : Type v) [TenseICRDLAlgebra L] [TenseICRDLAlgebra M] :
    let _ := instTICRLStructureOfAlgebra L
    let _ := instTICRLStructureOfAlgebra M
    TenseICRDLHom L M ≃ (L →[tICRLLang] M) :=
  let _ := instTICRLStructureOfAlgebra L
  let _ := instTICRLStructureOfAlgebra M
  tenseICRDLHomEquivWithStr rfl rfl

end HomEquiv

/-- Bundled isomorphism of tense ICRDL-algebras. -/
structure TenseICRDLEquiv (L : Type u) (M : Type v) [TenseICRDLAlgebra L] [TenseICRDLAlgebra M]
    extends L ≃ M where
  /-- Forward map is a `TenseICRDLHom`. -/
  toHom : TenseICRDLHom L M
  /-- Agreement of underlying map. -/
  toHom_eq : ∀ x, toHom x = toEquiv x

namespace TenseICRDLEquiv

/-- Inverse of a `TenseICRDLEquiv` as a `TenseICRDLHom`. -/
@[expose]
def invHom {L : Type u} {M : Type v} [TenseICRDLAlgebra L] [TenseICRDLAlgebra M]
    (e : TenseICRDLEquiv L M) : TenseICRDLHom M L where
  toFun := e.symm
  map_sup' x y := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_sup, e.toHom_eq, e.toHom_eq,
      e.apply_symm_apply, e.apply_symm_apply])
  map_inf' x y := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_inf, e.toHom_eq, e.toHom_eq,
      e.apply_symm_apply, e.apply_symm_apply])
  map_mul' x y := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_mul, e.toHom_eq, e.toHom_eq,
      e.apply_symm_apply, e.apply_symm_apply])
  map_himp' x y := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_himp, e.toHom_eq, e.toHom_eq,
      e.apply_symm_apply, e.apply_symm_apply])
  map_bot' := e.injective (by rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_bot])
  map_top' := e.injective (by rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_top])
  map_G' x := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_G, e.toHom_eq, e.apply_symm_apply])
  map_H' x := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_H, e.toHom_eq, e.apply_symm_apply])
  map_F' x := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_F, e.toHom_eq, e.apply_symm_apply])
  map_P' x := e.injective (by
    rw [e.apply_symm_apply, ← e.toHom_eq, e.toHom.map_P, e.toHom_eq, e.apply_symm_apply])

/-- Construct a `TenseICRDLEquiv` from a first-order isomorphism `L ≃[tICRLLang] M` when equipped
with matching `tICRLLang.Structure`s. -/
@[expose]
def ofLangEquiv {L : Type u} {M : Type v} [TenseICRDLAlgebra L] [TenseICRDLAlgebra M]
    [strL : tICRLLang.Structure L] [strM : tICRLLang.Structure M]
    (hL : instTICRLStructureOfAlgebra L = strL) (hM : instTICRLStructureOfAlgebra M = strM)
    (e : L ≃[tICRLLang] M) : TenseICRDLEquiv L M where
  toEquiv := e.toEquiv
  toHom := (tenseICRDLHomEquivWithStr hL hM).symm e.toHom
  toHom_eq _ := rfl

end TenseICRDLEquiv

/-! ### Varieties `tDRLClass` and `tICRLClass` and Algebra Extraction from Structures -/

/-- A `tDRLLang.Structure M` is a tense DRL-model if `M` carries a `TenseDRLAlgebra` inducing the
exact same `tDRLLang.Structure`. -/
@[expose]
def IsTDRLStructure (M : Type u) [str : tDRLLang.Structure M] : Prop :=
  ∃ alg : TenseDRLAlgebra M, @instTDRLStructureOfAlgebra M alg = str

/-- Bundled class of all `tDRLLang`-structures coming from `TenseDRLAlgebra`s in universe `u`. -/
@[expose]
def tDRLClass : Set (Bundled.{u} tDRLLang.Structure) :=
  {A | IsTDRLStructure A}

/-- A `tICRLLang.Structure M` is a strong tense ICRDL-model if `M` carries a
`StrongTenseICRDLAlgebra` inducing the exact same `tICRLLang.Structure`. -/
@[expose]
def IsTICRLStructure (M : Type u) [str : tICRLLang.Structure M] : Prop :=
  ∃ alg : StrongTenseICRDLAlgebra M, @instTICRLStructureOfAlgebra M alg.toTenseICRDLAlgebra = str

/-- Bundled class of all `tICRLLang`-structures coming from `StrongTenseICRDLAlgebra`s in `u`. -/
@[expose]
def tICRLClass : Set (Bundled.{u} tICRLLang.Structure) :=
  {L | IsTICRLStructure L}

lemma mem_tDRLClass (A : Type u) [alg : TenseDRLAlgebra A] :
    @Bundled.of tDRLLang.Structure A (instTDRLStructureOfAlgebra A) ∈ tDRLClass.{u} :=
  ⟨alg, rfl⟩

lemma mem_tICRLClass (L : Type u) [alg : StrongTenseICRDLAlgebra L] :
    @Bundled.of tICRLLang.Structure L (instTICRLStructureOfAlgebra L) ∈ tICRLClass.{u} :=
  ⟨alg, rfl⟩

section TermConstructors

/-- Nullary `center` term in `tDRLLang`. -/
@[expose]
def tdrlCenter {α : Type*} : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 0) TDRLConst.center ![]
/-- Nullary `⊥` term in `tDRLLang`. -/
@[expose]
def tdrlBot {α : Type*} : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 0) TDRLConst.bot ![]
/-- Nullary `⊤` term in `tDRLLang`. -/
@[expose]
def tdrlTop {α : Type*} : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 0) TDRLConst.top ![]
/-- Unary `G` term in `tDRLLang`. -/
@[expose]
def tdrlG {α : Type*} (t : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 1) TDRLUnary.G ![t]
/-- Unary `F` term in `tDRLLang`. -/
@[expose]
def tdrlF {α : Type*} (t : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 1) TDRLUnary.F ![t]
/-- Unary `H` term in `tDRLLang`. -/
@[expose]
def tdrlH {α : Type*} (t : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 1) TDRLUnary.H ![t]
/-- Unary `P` term in `tDRLLang`. -/
@[expose]
def tdrlP {α : Type*} (t : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 1) TDRLUnary.P ![t]
/-- Unary `inv` (`~`) term in `tDRLLang`. -/
@[expose]
def tdrlInv {α : Type*} (t : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 1) TDRLUnary.inv ![t]
/-- Binary `⊓` term in `tDRLLang`. -/
@[expose]
def tdrlInf {α : Type*} (t₁ t₂ : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 2) TDRLBinary.inf ![t₁, t₂]
/-- Binary `⊔` term in `tDRLLang`. -/
@[expose]
def tdrlSup {α : Type*} (t₁ t₂ : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 2) TDRLBinary.sup ![t₁, t₂]
/-- Binary `*` term in `tDRLLang`. -/
@[expose]
def tdrlMul {α : Type*} (t₁ t₂ : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 2) TDRLBinary.mul ![t₁, t₂]
/-- Binary `⇨` (`⇒`) term in `tDRLLang`. -/
@[expose]
def tdrlHimp {α : Type*} (t₁ t₂ : tDRLLang.Term α) : tDRLLang.Term α :=
  Term.func (L := tDRLLang) (l := 2) TDRLBinary.himp ![t₁, t₂]

/-- Nullary `⊥` term in `tICRLLang`. -/
@[expose]
def ticrlBot {α : Type*} : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 0) TICRLConst.bot ![]
/-- Nullary `⊤` term in `tICRLLang`. -/
@[expose]
def ticrlTop {α : Type*} : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 0) TICRLConst.top ![]
/-- Unary `G` term in `tICRLLang`. -/
@[expose]
def ticrlG {α : Type*} (t : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 1) TICRLUnary.G ![t]
/-- Unary `F` term in `tICRLLang`. -/
@[expose]
def ticrlF {α : Type*} (t : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 1) TICRLUnary.F ![t]
/-- Unary `H` term in `tICRLLang`. -/
@[expose]
def ticrlH {α : Type*} (t : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 1) TICRLUnary.H ![t]
/-- Unary `P` term in `tICRLLang`. -/
@[expose]
def ticrlP {α : Type*} (t : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 1) TICRLUnary.P ![t]
/-- Binary `⊓` term in `tICRLLang`. -/
@[expose]
def ticrlInf {α : Type*} (t₁ t₂ : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 2) TICRLBinary.inf ![t₁, t₂]
/-- Binary `⊔` term in `tICRLLang`. -/
@[expose]
def ticrlSup {α : Type*} (t₁ t₂ : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 2) TICRLBinary.sup ![t₁, t₂]
/-- Binary `*` term in `tICRLLang`. -/
@[expose]
def ticrlMul {α : Type*} (t₁ t₂ : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 2) TICRLBinary.mul ![t₁, t₂]
/-- Binary `⇨` term in `tICRLLang`. -/
@[expose]
def ticrlHimp {α : Type*} (t₁ t₂ : tICRLLang.Term α) : tICRLLang.Term α :=
  Term.func (L := tICRLLang) (l := 2) TICRLBinary.himp ![t₁, t₂]

end TermConstructors

section RecoverAlgebra

/-- Any `tDRLLang.Structure M` satisfying the finitary identities of `tDRLClass.{v}` carries a
canonical `TenseDRLAlgebra M` whose induced `tDRLLang.Structure` equals the given one. -/
@[expose, instance_reducible]
def tenseDRLAlgebraOfModels {M : Type u} [str : tDRLLang.Structure M]
    (hM : ∀ e ∈ finEquationalTheory tDRLClass.{v}, SatisfiesEquation M e.2.1 e.2.2) :
    TenseDRLAlgebra M := by
  let infOp (x y : M) : M := Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.inf ![x, y]
  let supOp (x y : M) : M := Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.sup ![x, y]
  let mulOp (x y : M) : M := Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.mul ![x, y]
  let himpOp (x y : M) : M := Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.himp ![x, y]
  let invOp (x : M) : M := Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.inv ![x]
  let GOp (x : M) : M := Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.G ![x]
  let FOp (x : M) : M := Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.F ![x]
  let HOp (x : M) : M := Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.H ![x]
  let POp (x : M) : M := Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.P ![x]
  let cOp : M := Structure.funMap (L := tDRLLang) (n := 0) TDRLConst.center ![]
  let botOp : M := Structure.funMap (L := tDRLLang) (n := 0) TDRLConst.bot ![]
  let topOp : M := Structure.funMap (L := tDRLLang) (n := 0) TDRLConst.top ![]
  have eqv : ∀ {n : ℕ} (t₁ t₂ : tDRLLang.Term (Fin n)),
      (∀ (A : Type v) (algA : TenseDRLAlgebra A) (w : Fin n → A),
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ w t₁ =
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ w t₂) →
      ∀ w : Fin n → M, t₁.realize w = t₂.realize w := by
    intro n t₁ t₂ hA w
    refine hM ⟨n, t₁, t₂⟩ ?_ w
    intro B ⟨algB, hstr⟩ wB
    exact (@Eq.ndrec (tDRLLang.Structure B) (@instTDRLStructureOfAlgebra B algB)
      (fun s ↦ @Term.realize tDRLLang B s _ wB t₁ = @Term.realize tDRLLang B s _ wB t₂)
      (hA B algB wB) B.str hstr)
  let v0 : tDRLLang.Term (Fin 3) := Term.var 0
  let v1 : tDRLLang.Term (Fin 3) := Term.var 1
  let v2 : tDRLLang.Term (Fin 3) := Term.var 2
  have val0 (x y z : M) : (![x, y, z] : Fin 3 → M) 0 = x := rfl
  have val1 (x y z : M) : (![x, y, z] : Fin 3 → M) 1 = y := rfl
  have val2 (x y z : M) : (![x, y, z] : Fin 3 → M) 2 = z := rfl
  have hfun0_c (w : Fin 3 → M) : tdrlCenter.realize w = cOp :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 0) TDRLConst.center) (Subsingleton.elim _ _)
  have hfun0_b (w : Fin 3 → M) : tdrlBot.realize w = botOp :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 0) TDRLConst.bot) (Subsingleton.elim _ _)
  have hfun0_t (w : Fin 3 → M) : tdrlTop.realize w = topOp :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 0) TDRLConst.top) (Subsingleton.elim _ _)
  have hfun1_G (t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlG t).realize w = GOp (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.G)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun1_F (t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlF t).realize w = FOp (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.F)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun1_H (t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlH t).realize w = HOp (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.H)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun1_P (t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlP t).realize w = POp (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.P)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun1_inv (t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlInv t).realize w = invOp (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 1) TDRLUnary.inv)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun2_inf (s t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlInf s t).realize w = infOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.inf)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have hfun2_sup (s t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlSup s t).realize w = supOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.sup)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have hfun2_mul (s t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlMul s t).realize w = mulOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.mul)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have hfun2_himp (s t : tDRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (tdrlHimp s t).realize w = himpOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tDRLLang) (n := 2) TDRLBinary.himp)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have h_sup_idem (x : M) : supOp x x = x := by
    simpa only [hfun2_sup, v0, Term.realize_var, val0] using
      eqv (tdrlSup v0 v0) v0 (fun _ _ _ ↦ sup_idem _) ![x, x, x]
  have h_sup_comm (x y : M) : supOp x y = supOp y x := by
    simpa only [hfun2_sup, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlSup v0 v1) (tdrlSup v1 v0) (fun _ _ _ ↦ sup_comm _ _) ![x, y, x]
  have h_sup_assoc (x y z : M) : supOp (supOp x y) z = supOp x (supOp y z) := by
    simpa only [hfun2_sup, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (tdrlSup (tdrlSup v0 v1) v2) (tdrlSup v0 (tdrlSup v1 v2))
        (fun _ _ _ ↦ sup_assoc _ _ _) ![x, y, z]
  have h_inf_comm (x y : M) : infOp x y = infOp y x := by
    simpa only [hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlInf v0 v1) (tdrlInf v1 v0) (fun _ _ _ ↦ inf_comm _ _) ![x, y, x]
  have h_inf_assoc (x y z : M) : infOp (infOp x y) z = infOp x (infOp y z) := by
    simpa only [hfun2_inf, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (tdrlInf (tdrlInf v0 v1) v2) (tdrlInf v0 (tdrlInf v1 v2))
        (fun _ _ _ ↦ inf_assoc _ _ _) ![x, y, z]
  have h_sup_inf_self (x y : M) : supOp x (infOp x y) = x := by
    simpa only [hfun2_sup, hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlSup v0 (tdrlInf v0 v1)) v0 (fun _ _ _ ↦ sup_inf_self) ![x, y, x]
  have h_inf_sup_self (x y : M) : infOp x (supOp x y) = x := by
    simpa only [hfun2_sup, hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlInf v0 (tdrlSup v0 v1)) v0 (fun _ _ _ ↦ inf_sup_self) ![x, y, x]
  let latM : Lattice M :=
    let _ : Max M := ⟨supOp⟩
    let _ : Min M := ⟨infOp⟩
    Lattice.mk' h_sup_comm h_sup_assoc h_inf_comm h_inf_assoc h_sup_inf_self h_inf_sup_self
  have h_le_iff (x y : M) : @LE.le M latM.toLE x y ↔ supOp x y = y := Iff.rfl
  have h_le_inf_iff (x y : M) : @LE.le M latM.toLE x y ↔ infOp x y = x := by
    rw [h_le_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc infOp x y = infOp x (supOp x y) := congrArg (infOp x) h.symm
        _ = x := h_inf_sup_self x y
    · calc supOp x y = supOp y x := h_sup_comm x y
        _ = supOp y (infOp x y) := congrArg (supOp y) h.symm
        _ = supOp y (infOp y x) := by rw [h_inf_comm x y]
        _ = y := h_sup_inf_self y x
  have h_distrib (x y z : M) : infOp (supOp x y) (supOp x z) = supOp x (infOp y z) := by
    simpa only [hfun2_sup, hfun2_inf, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (tdrlInf (tdrlSup v0 v1) (tdrlSup v0 v2)) (tdrlSup v0 (tdrlInf v1 v2))
        (fun _ _ _ ↦ (sup_inf_left _ _ _).symm) ![x, y, z]
  let dlatM : DistribLattice M :=
    { latM with
      le_sup_inf x y z := by
        change supOp (infOp (supOp x y) (supOp x z)) (supOp x (infOp y z)) =
          supOp x (infOp y z)
        rw [h_distrib]
        exact h_sup_idem _ }
  have h_le_top (x : M) : @LE.le M dlatM.toLE x topOp := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun0_t, v0, Term.realize_var, val0] using
      eqv (tdrlSup v0 tdrlTop) tdrlTop (fun _ _ _ ↦ sup_top_eq _) ![x, x, x]
  have h_bot_le (x : M) : @LE.le M dlatM.toLE botOp x := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun0_b, v0, Term.realize_var, val0] using
      eqv (tdrlSup tdrlBot v0) v0 (fun _ _ _ ↦ bot_sup_eq _) ![x, x, x]
  have h_mul_assoc (x y z : M) : mulOp (mulOp x y) z = mulOp x (mulOp y z) := by
    simpa only [hfun2_mul, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (tdrlMul (tdrlMul v0 v1) v2) (tdrlMul v0 (tdrlMul v1 v2))
        (fun _ _ _ ↦ mul_assoc _ _ _) ![x, y, z]
  have h_one_mul (x : M) : mulOp topOp x = x := by
    simpa only [hfun2_mul, hfun0_t, v0, Term.realize_var, val0] using
      eqv (tdrlMul tdrlTop v0) v0
        (fun _ _ w ↦ show ⊤ * w 0 = w 0 by rw [← ICRDLAlgebra.one_eq_top]; exact one_mul _)
        ![x, x, x]
  have h_mul_comm (x y : M) : mulOp x y = mulOp y x := by
    simpa only [hfun2_mul, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlMul v0 v1) (tdrlMul v1 v0) (fun _ _ _ ↦ mul_comm _ _) ![x, y, x]
  have h_mul_one (x : M) : mulOp x topOp = x := by rw [h_mul_comm, h_one_mul]
  have h_resid_1 (x y z : M) :
      @LE.le M dlatM.toLE (mulOp x (infOp (himpOp x z) y)) z := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun2_mul, hfun2_inf, hfun2_himp, v0, v1, v2,
        Term.realize_var, val0, val1, val2] using
      eqv (tdrlSup (tdrlMul v0 (tdrlInf (tdrlHimp v0 v2) v1)) v2) v2
        (fun _ _ w ↦ sup_of_le_right
          ((ICRDLAlgebra.mul_le_mul_left (w 0) inf_le_left).trans
            (CommResiduatedLattice.mul_himp_le (w 0) (w 2)))) ![x, y, z]
  have h_resid_2 (x y z : M) :
      @LE.le M dlatM.toLE y (himpOp x (supOp (mulOp x y) z)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun2_mul, hfun2_himp, v0, v1, v2,
        Term.realize_var, val0, val1, val2] using
      eqv (tdrlSup v1 (tdrlHimp v0 (tdrlSup (tdrlMul v0 v1) v2)))
        (tdrlHimp v0 (tdrlSup (tdrlMul v0 v1) v2))
        (fun _ _ w ↦ sup_of_le_right
          (CommResiduatedLattice.mul_le_iff_le_himp.mp le_sup_left)) ![x, y, z]
  have h_resid (x y z : M) :
      @LE.le M dlatM.toLE (mulOp x y) z ↔ @LE.le M dlatM.toLE y (himpOp x z) := by
    constructor
    · intro h
      have h' : supOp (mulOp x y) z = z := (h_le_iff _ _).mp h
      have h2 := h_resid_2 x y z
      rwa [h'] at h2
    · intro h
      have h' : infOp (himpOp x z) y = y := by
        rw [h_inf_comm]; exact (h_le_inf_iff _ _).mp h
      have h1 := h_resid_1 x y z
      rwa [h'] at h1
  have h_inv_inv (x : M) : invOp (invOp x) = x := by
    simpa only [hfun1_inv, v0, Term.realize_var, val0] using
      eqv (tdrlInv (tdrlInv v0)) v0 (fun _ _ _ ↦ DRLAlgebra.inv_inv _) ![x, x, x]
  have h_inv_sup (x y : M) : invOp (supOp x y) = infOp (invOp x) (invOp y) := by
    simpa only [hfun1_inv, hfun2_sup, hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlInv (tdrlSup v0 v1)) (tdrlInf (tdrlInv v0) (tdrlInv v1))
        (fun _ _ _ ↦ DRLAlgebra.inv_sup _ _) ![x, y, x]
  have h_inv_le_iff (x y : M) :
      @LE.le M dlatM.toLE (invOp x) (invOp y) ↔ @LE.le M dlatM.toLE y x := by
    rw [h_le_inf_iff, ← h_inv_sup]
    constructor
    · intro h
      have := congrArg invOp h
      rw [h_inv_inv, h_inv_inv] at this
      rwa [h_sup_comm, ← h_le_iff] at this
    · intro h
      rw [h_sup_comm, (h_le_iff y x).mp h]
  have h_himp_eq (x y : M) : himpOp x y = invOp (mulOp x (invOp y)) := by
    simpa only [hfun2_himp, hfun1_inv, hfun2_mul, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlHimp v0 v1) (tdrlInv (tdrlMul v0 (tdrlInv v1)))
        (fun _ _ _ ↦ DRLAlgebra.himp_eq_inv_mul_inv _ _) ![x, y, x]
  have h_inv_c : invOp cOp = cOp := by
    simpa only [hfun1_inv, hfun0_c] using
      eqv (tdrlInv tdrlCenter) tdrlCenter (fun _ _ _ ↦ DRLAlgebra.inv_center) ![cOp, cOp, cOp]
  have h_leibniz (x y : M) :
      infOp (mulOp x y) cOp =
        supOp (mulOp (infOp x cOp) y) (mulOp x (infOp y cOp)) := by
    simpa only [hfun2_inf, hfun2_mul, hfun2_sup, hfun0_c, v0, v1,
        Term.realize_var, val0, val1] using
      eqv (tdrlInf (tdrlMul v0 v1) tdrlCenter)
        (tdrlSup (tdrlMul (tdrlInf v0 tdrlCenter) v1)
          (tdrlMul v0 (tdrlInf v1 tdrlCenter)))
        (fun _ _ w ↦ show (w 0 * w 1) ⊓ DRLAlgebra.center =
          ((w 0 ⊓ DRLAlgebra.center) * w 1) ⊔ (w 0 * (w 1 ⊓ DRLAlgebra.center)) from
          DRLAlgebra.leibniz (w 0) (w 1)) ![x, y, x]
  have h_F_eq (x : M) : FOp x = invOp (GOp (invOp x)) := by
    simpa only [hfun1_F, hfun1_inv, hfun1_G, v0, Term.realize_var, val0] using
      eqv (tdrlF v0) (tdrlInv (tdrlG (tdrlInv v0)))
        (fun _ _ _ ↦ TenseDRLAlgebra.F_def _) ![x, x, x]
  have h_P_eq (x : M) : POp x = invOp (HOp (invOp x)) := by
    simpa only [hfun1_P, hfun1_inv, hfun1_H, v0, Term.realize_var, val0] using
      eqv (tdrlP v0) (tdrlInv (tdrlH (tdrlInv v0)))
        (fun _ _ _ ↦ TenseDRLAlgebra.P_def _) ![x, x, x]
  have h_G_top : GOp topOp = topOp := by
    simpa only [hfun1_G, hfun0_t] using
      eqv (tdrlG tdrlTop) tdrlTop (fun _ _ _ ↦ TenseDRLAlgebra.G_top) ![topOp, topOp, topOp]
  have h_H_top : HOp topOp = topOp := by
    simpa only [hfun1_H, hfun0_t] using
      eqv (tdrlH tdrlTop) tdrlTop (fun _ _ _ ↦ TenseDRLAlgebra.H_top) ![topOp, topOp, topOp]
  have h_G_c : GOp cOp = cOp := by
    simpa only [hfun1_G, hfun0_c] using
      eqv (tdrlG tdrlCenter) tdrlCenter (fun _ _ _ ↦ TenseDRLAlgebra.G_center) ![cOp, cOp, cOp]
  have h_H_c : HOp cOp = cOp := by
    simpa only [hfun1_H, hfun0_c] using
      eqv (tdrlH tdrlCenter) tdrlCenter (fun _ _ _ ↦ TenseDRLAlgebra.H_center) ![cOp, cOp, cOp]
  have h_G_inf (x y : M) : GOp (infOp x y) = infOp (GOp x) (GOp y) := by
    simpa only [hfun1_G, hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlG (tdrlInf v0 v1)) (tdrlInf (tdrlG v0) (tdrlG v1))
        (fun _ _ _ ↦ TenseDRLAlgebra.G_inf _ _) ![x, y, x]
  have h_H_inf (x y : M) : HOp (infOp x y) = infOp (HOp x) (HOp y) := by
    simpa only [hfun1_H, hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlH (tdrlInf v0 v1)) (tdrlInf (tdrlH v0) (tdrlH v1))
        (fun _ _ _ ↦ TenseDRLAlgebra.H_inf _ _) ![x, y, x]
  have h_x_le_GP (x : M) : @LE.le M dlatM.toLE x (GOp (POp x)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_G, hfun1_P, v0, Term.realize_var, val0] using
      eqv (tdrlSup v0 (tdrlG (tdrlP v0))) (tdrlG (tdrlP v0))
        (fun _ _ w ↦ sup_of_le_right (TenseDRLAlgebra.le_G_P (w 0))) ![x, x, x]
  have h_x_le_HF (x : M) : @LE.le M dlatM.toLE x (HOp (FOp x)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_H, hfun1_F, v0, Term.realize_var, val0] using
      eqv (tdrlSup v0 (tdrlH (tdrlF v0))) (tdrlH (tdrlF v0))
        (fun _ _ w ↦ sup_of_le_right (TenseDRLAlgebra.le_H_F (w 0))) ![x, x, x]
  have h_G_sup_le (x y : M) :
      @LE.le M dlatM.toLE (GOp (supOp x y)) (supOp (GOp x) (FOp y)) := by
    rw [h_le_iff, h_F_eq]
    simpa only [hfun2_sup, hfun1_G, hfun1_inv, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlSup (tdrlG (tdrlSup v0 v1))
          (tdrlSup (tdrlG v0) (tdrlInv (tdrlG (tdrlInv v1)))))
        (tdrlSup (tdrlG v0) (tdrlInv (tdrlG (tdrlInv v1))))
        (fun _ _ w ↦ sup_of_le_right (TenseDRLAlgebra.G_sup_le (w 0) (w 1))) ![x, y, x]
  have h_H_sup_le (x y : M) :
      @LE.le M dlatM.toLE (HOp (supOp x y)) (supOp (HOp x) (POp y)) := by
    rw [h_le_iff, h_P_eq]
    simpa only [hfun2_sup, hfun1_H, hfun1_inv, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlSup (tdrlH (tdrlSup v0 v1))
          (tdrlSup (tdrlH v0) (tdrlInv (tdrlH (tdrlInv v1)))))
        (tdrlSup (tdrlH v0) (tdrlInv (tdrlH (tdrlInv v1))))
        (fun _ _ w ↦ sup_of_le_right (TenseDRLAlgebra.H_sup_le (w 0) (w 1))) ![x, y, x]
  have h_G_himp_le (x y : M) :
      @LE.le M dlatM.toLE (GOp (himpOp x y)) (himpOp (GOp x) (GOp y)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_G, hfun2_himp, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlSup (tdrlG (tdrlHimp v0 v1)) (tdrlHimp (tdrlG v0) (tdrlG v1)))
        (tdrlHimp (tdrlG v0) (tdrlG v1))
        (fun _ _ w ↦ sup_of_le_right (TenseDRLAlgebra.G_himp_le (w 0) (w 1))) ![x, y, x]
  have h_H_himp_le (x y : M) :
      @LE.le M dlatM.toLE (HOp (himpOp x y)) (himpOp (HOp x) (HOp y)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_H, hfun2_himp, v0, v1, Term.realize_var, val0, val1] using
      eqv (tdrlSup (tdrlH (tdrlHimp v0 v1)) (tdrlHimp (tdrlH v0) (tdrlH v1)))
        (tdrlHimp (tdrlH v0) (tdrlH v1))
        (fun _ _ w ↦ sup_of_le_right (TenseDRLAlgebra.H_himp_le (w 0) (w 1))) ![x, y, x]
  refine
    { toDistribLattice := dlatM
      top := topOp
      bot := botOp
      le_top := h_le_top
      bot_le := h_bot_le
      mul := mulOp
      one := topOp
      himp := himpOp
      mul_assoc := h_mul_assoc
      one_mul := h_one_mul
      mul_one := h_mul_one
      mul_comm := h_mul_comm
      mul_le_iff_le_himp := h_resid _ _ _
      one_eq_top := rfl
      inv := invOp
      center := cOp
      inv_inv := h_inv_inv
      inv_le_inv_iff := h_inv_le_iff _ _
      himp_eq_inv_mul_inv := h_himp_eq
      inv_center := h_inv_c
      leibniz x y := h_leibniz x y
      G := GOp
      H := HOp
      G_top := h_G_top
      H_top := h_H_top
      G_center := h_G_c
      H_center := h_H_c
      G_inf := h_G_inf
      H_inf := h_H_inf
      le_G_P x := by rw [← h_P_eq]; exact h_x_le_GP x
      le_H_F x := by rw [← h_F_eq]; exact h_x_le_HF x
      G_sup_le x y := by
        change supOp (GOp (supOp x y)) (supOp (GOp x) (invOp (GOp (invOp y)))) =
          supOp (GOp x) (invOp (GOp (invOp y)))
        rw [← h_F_eq]
        exact (h_le_iff _ _).mp (h_G_sup_le x y)
      H_sup_le x y := by
        change supOp (HOp (supOp x y)) (supOp (HOp x) (invOp (HOp (invOp y)))) =
          supOp (HOp x) (invOp (HOp (invOp y)))
        rw [← h_P_eq]
        exact (h_le_iff _ _).mp (h_H_sup_le x y)
      G_himp_le := h_G_himp_le
      H_himp_le := h_H_himp_le }

lemma instTDRLStructure_tenseDRLAlgebraOfModels {M : Type u} [str : tDRLLang.Structure M]
    (hM : ∀ e ∈ finEquationalTheory tDRLClass.{v}, SatisfiesEquation M e.2.1 e.2.2) :
    @instTDRLStructureOfAlgebra M (tenseDRLAlgebraOfModels hM) = str := by
  have eqv : ∀ {n : ℕ} (t₁ t₂ : tDRLLang.Term (Fin n)),
      (∀ (A : Type v) (algA : TenseDRLAlgebra A) (w : Fin n → A),
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ w t₁ =
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ w t₂) →
      ∀ w : Fin n → M, t₁.realize w = t₂.realize w := by
    intro n t₁ t₂ hA w
    refine hM ⟨n, t₁, t₂⟩ ?_ w
    intro B ⟨algB, hstr⟩ wB
    exact (@Eq.ndrec (tDRLLang.Structure B) (@instTDRLStructureOfAlgebra B algB)
      (fun s ↦ @Term.realize tDRLLang B s _ wB t₁ = @Term.realize tDRLLang B s _ wB t₂)
      (hA B algB wB) B.str hstr)
  let lhs := @instTDRLStructureOfAlgebra M (tenseDRLAlgebraOfModels hM)
  have hf : @Structure.funMap tDRLLang M lhs = @Structure.funMap tDRLLang M str := by
    funext n f xs
    cases n with
    | zero =>
      have hxs : (![] : Fin 0 → M) = xs := Subsingleton.elim ![] xs
      cases f
      · exact congrArg (@Structure.funMap tDRLLang M str 0 TDRLConst.center) hxs
      · exact congrArg (@Structure.funMap tDRLLang M str 0 TDRLConst.bot) hxs
      · exact congrArg (@Structure.funMap tDRLLang M str 0 TDRLConst.top) hxs
    | succ n =>
      cases n with
      | zero =>
        have hxs : ![xs 0] = xs := funext fun i ↦ by fin_cases i; rfl
        cases f
        · exact congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.G) hxs
        · have hF := eqv (tdrlF (Term.var 0)) (tdrlInv (tdrlG (tdrlInv (Term.var 0))))
            (fun _ _ _ ↦ rfl) ![xs 0]
          have hlhs : @Structure.funMap tDRLLang M lhs 1 TDRLUnary.F xs =
              @Term.realize tDRLLang M str _ ![xs 0]
                (tdrlInv (tdrlG (tdrlInv (Term.var 0)))) := by
            change @Structure.funMap tDRLLang M str 1 TDRLUnary.inv
              ![@Structure.funMap tDRLLang M str 1 TDRLUnary.G
                ![@Structure.funMap tDRLLang M str 1 TDRLUnary.inv ![xs 0] ] ] = _
            dsimp only [tdrlInv, tdrlG, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.inv) (funext fun i ↦ ?_)
            fin_cases i; dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.G) (funext fun j ↦ ?_)
            fin_cases j; dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.inv) (funext fun k ↦ ?_)
            fin_cases k; rfl
          have hrhs : @Term.realize tDRLLang M str _ ![xs 0] (tdrlF (Term.var 0)) =
              @Structure.funMap tDRLLang M str 1 TDRLUnary.F xs := by
            dsimp only [tdrlF, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.F) ?_
            funext i; fin_cases i; rfl
          exact hlhs.trans (hF.symm.trans hrhs)
        · exact congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.H) hxs
        · have hP := eqv (tdrlP (Term.var 0)) (tdrlInv (tdrlH (tdrlInv (Term.var 0))))
            (fun _ _ _ ↦ rfl) ![xs 0]
          have hlhs : @Structure.funMap tDRLLang M lhs 1 TDRLUnary.P xs =
              @Term.realize tDRLLang M str _ ![xs 0]
                (tdrlInv (tdrlH (tdrlInv (Term.var 0)))) := by
            change @Structure.funMap tDRLLang M str 1 TDRLUnary.inv
              ![@Structure.funMap tDRLLang M str 1 TDRLUnary.H
                ![@Structure.funMap tDRLLang M str 1 TDRLUnary.inv ![xs 0] ] ] = _
            dsimp only [tdrlInv, tdrlH, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.inv) (funext fun i ↦ ?_)
            fin_cases i; dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.H) (funext fun j ↦ ?_)
            fin_cases j; dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.inv) (funext fun k ↦ ?_)
            fin_cases k; rfl
          have hrhs : @Term.realize tDRLLang M str _ ![xs 0] (tdrlP (Term.var 0)) =
              @Structure.funMap tDRLLang M str 1 TDRLUnary.P xs := by
            dsimp only [tdrlP, Term.realize_func]
            refine congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.P) ?_
            funext i; fin_cases i; rfl
          exact hlhs.trans (hP.symm.trans hrhs)
        · exact congrArg (@Structure.funMap tDRLLang M str 1 TDRLUnary.inv) hxs
      | succ n =>
        cases n with
        | zero =>
          have hxs : ![xs 0, xs 1] = xs := funext fun i ↦ by fin_cases i <;> rfl
          cases f
          · exact congrArg (@Structure.funMap tDRLLang M str 2 TDRLBinary.inf) hxs
          · exact congrArg (@Structure.funMap tDRLLang M str 2 TDRLBinary.sup) hxs
          · exact congrArg (@Structure.funMap tDRLLang M str 2 TDRLBinary.mul) hxs
          · exact congrArg (@Structure.funMap tDRLLang M str 2 TDRLBinary.himp) hxs
        | succ _ => exact Empty.elim f
  have hr : @Structure.RelMap tDRLLang M lhs = @Structure.RelMap tDRLLang M str := by
    funext n r xs
    exact Empty.elim r
  change lhs = str
  rcases lhs with ⟨f₁, r₁⟩
  rcases str with ⟨f₂, r₂⟩
  congr

/-- Any `tICRLLang.Structure M` satisfying the finitary identities of `tICRLClass.{v}` carries a
canonical `StrongTenseICRDLAlgebra M` whose induced `tICRLLang.Structure` equals the given one. -/
@[expose, instance_reducible]
def strongTenseICRDLAlgebraOfModels {M : Type u} [str : tICRLLang.Structure M]
    (hM : ∀ e ∈ finEquationalTheory tICRLClass.{v}, SatisfiesEquation M e.2.1 e.2.2) :
    StrongTenseICRDLAlgebra M := by
  let infOp (x y : M) : M := Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.inf ![x, y]
  let supOp (x y : M) : M := Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.sup ![x, y]
  let mulOp (x y : M) : M := Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.mul ![x, y]
  let himpOp (x y : M) : M := Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.himp ![x, y]
  let GOp (x : M) : M := Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.G ![x]
  let FOp (x : M) : M := Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.F ![x]
  let HOp (x : M) : M := Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.H ![x]
  let POp (x : M) : M := Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.P ![x]
  let botOp : M := Structure.funMap (L := tICRLLang) (n := 0) TICRLConst.bot ![]
  let topOp : M := Structure.funMap (L := tICRLLang) (n := 0) TICRLConst.top ![]
  have eqv : ∀ {n : ℕ} (t₁ t₂ : tICRLLang.Term (Fin n)),
      (∀ (L : Type v) (algL : StrongTenseICRDLAlgebra L) (w : Fin n → L),
        @Term.realize tICRLLang L (@instTICRLStructureOfAlgebra L algL.toTenseICRDLAlgebra) _ w t₁ =
        @Term.realize tICRLLang L (@instTICRLStructureOfAlgebra L algL.toTenseICRDLAlgebra) _ w t₂)
        → ∀ w : Fin n → M, t₁.realize w = t₂.realize w := by
    intro n t₁ t₂ hL w
    refine hM ⟨n, t₁, t₂⟩ ?_ w
    intro B ⟨algB, hstr⟩ wB
    exact (@Eq.ndrec (tICRLLang.Structure B)
      (@instTICRLStructureOfAlgebra B algB.toTenseICRDLAlgebra)
      (fun s ↦ @Term.realize tICRLLang B s _ wB t₁ = @Term.realize tICRLLang B s _ wB t₂)
      (hL B algB wB) B.str hstr)
  let v0 : tICRLLang.Term (Fin 3) := Term.var 0
  let v1 : tICRLLang.Term (Fin 3) := Term.var 1
  let v2 : tICRLLang.Term (Fin 3) := Term.var 2
  have val0 (x y z : M) : (![x, y, z] : Fin 3 → M) 0 = x := rfl
  have val1 (x y z : M) : (![x, y, z] : Fin 3 → M) 1 = y := rfl
  have val2 (x y z : M) : (![x, y, z] : Fin 3 → M) 2 = z := rfl
  have hfun0_b (w : Fin 3 → M) : ticrlBot.realize w = botOp :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 0) TICRLConst.bot) (Subsingleton.elim _ _)
  have hfun0_t (w : Fin 3 → M) : ticrlTop.realize w = topOp :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 0) TICRLConst.top) (Subsingleton.elim _ _)
  have hfun1_G (t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlG t).realize w = GOp (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.G)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun1_F (t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlF t).realize w = FOp (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.F)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun1_H (t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlH t).realize w = HOp (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.H)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun1_P (t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlP t).realize w = POp (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 1) TICRLUnary.P)
      (funext fun i ↦ by fin_cases i; rfl)
  have hfun2_inf (s t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlInf s t).realize w = infOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.inf)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have hfun2_sup (s t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlSup s t).realize w = supOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.sup)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have hfun2_mul (s t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlMul s t).realize w = mulOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.mul)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have hfun2_himp (s t : tICRLLang.Term (Fin 3)) (w : Fin 3 → M) :
      (ticrlHimp s t).realize w = himpOp (s.realize w) (t.realize w) :=
    congrArg (Structure.funMap (L := tICRLLang) (n := 2) TICRLBinary.himp)
      (funext fun i ↦ by fin_cases i <;> rfl)
  have h_sup_idem (x : M) : supOp x x = x := by
    simpa only [hfun2_sup, v0, Term.realize_var, val0] using
      eqv (ticrlSup v0 v0) v0 (fun _ _ _ ↦ sup_idem _) ![x, x, x]
  have h_sup_comm (x y : M) : supOp x y = supOp y x := by
    simpa only [hfun2_sup, v0, v1, Term.realize_var, val0, val1] using
      eqv (ticrlSup v0 v1) (ticrlSup v1 v0) (fun _ _ _ ↦ sup_comm _ _) ![x, y, x]
  have h_sup_assoc (x y z : M) : supOp (supOp x y) z = supOp x (supOp y z) := by
    simpa only [hfun2_sup, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (ticrlSup (ticrlSup v0 v1) v2) (ticrlSup v0 (ticrlSup v1 v2))
        (fun _ _ _ ↦ sup_assoc _ _ _) ![x, y, z]
  have h_inf_comm (x y : M) : infOp x y = infOp y x := by
    simpa only [hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (ticrlInf v0 v1) (ticrlInf v1 v0) (fun _ _ _ ↦ inf_comm _ _) ![x, y, x]
  have h_inf_assoc (x y z : M) : infOp (infOp x y) z = infOp x (infOp y z) := by
    simpa only [hfun2_inf, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (ticrlInf (ticrlInf v0 v1) v2) (ticrlInf v0 (ticrlInf v1 v2))
        (fun _ _ _ ↦ inf_assoc _ _ _) ![x, y, z]
  have h_sup_inf_self (x y : M) : supOp x (infOp x y) = x := by
    simpa only [hfun2_sup, hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (ticrlSup v0 (ticrlInf v0 v1)) v0 (fun _ _ _ ↦ sup_inf_self) ![x, y, x]
  have h_inf_sup_self (x y : M) : infOp x (supOp x y) = x := by
    simpa only [hfun2_sup, hfun2_inf, v0, v1, Term.realize_var, val0, val1] using
      eqv (ticrlInf v0 (ticrlSup v0 v1)) v0 (fun _ _ _ ↦ inf_sup_self) ![x, y, x]
  let latM : Lattice M :=
    let _ : Max M := ⟨supOp⟩
    let _ : Min M := ⟨infOp⟩
    Lattice.mk' h_sup_comm h_sup_assoc h_inf_comm h_inf_assoc h_sup_inf_self h_inf_sup_self
  have h_le_iff (x y : M) : @LE.le M latM.toLE x y ↔ supOp x y = y := Iff.rfl
  have h_le_inf_iff (x y : M) : @LE.le M latM.toLE x y ↔ infOp x y = x := by
    rw [h_le_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc infOp x y = infOp x (supOp x y) := congrArg (infOp x) h.symm
        _ = x := h_inf_sup_self x y
    · calc supOp x y = supOp y x := h_sup_comm x y
        _ = supOp y (infOp x y) := congrArg (supOp y) h.symm
        _ = supOp y (infOp y x) := by rw [h_inf_comm x y]
        _ = y := h_sup_inf_self y x
  have h_distrib (x y z : M) : infOp (supOp x y) (supOp x z) = supOp x (infOp y z) := by
    simpa only [hfun2_sup, hfun2_inf, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (ticrlInf (ticrlSup v0 v1) (ticrlSup v0 v2)) (ticrlSup v0 (ticrlInf v1 v2))
        (fun _ _ _ ↦ (sup_inf_left _ _ _).symm) ![x, y, z]
  let dlatM : DistribLattice M :=
    { latM with
      le_sup_inf x y z := by
        change supOp (infOp (supOp x y) (supOp x z)) (supOp x (infOp y z)) =
          supOp x (infOp y z)
        rw [h_distrib]
        exact h_sup_idem _ }
  have h_le_top (x : M) : @LE.le M dlatM.toLE x topOp := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun0_t, v0, Term.realize_var, val0] using
      eqv (ticrlSup v0 ticrlTop) ticrlTop (fun _ _ _ ↦ sup_top_eq _) ![x, x, x]
  have h_bot_le (x : M) : @LE.le M dlatM.toLE botOp x := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun0_b, v0, Term.realize_var, val0] using
      eqv (ticrlSup ticrlBot v0) v0 (fun _ _ _ ↦ bot_sup_eq _) ![x, x, x]
  have h_mul_assoc (x y z : M) : mulOp (mulOp x y) z = mulOp x (mulOp y z) := by
    simpa only [hfun2_mul, v0, v1, v2, Term.realize_var, val0, val1, val2] using
      eqv (ticrlMul (ticrlMul v0 v1) v2) (ticrlMul v0 (ticrlMul v1 v2))
        (fun _ _ _ ↦ mul_assoc _ _ _) ![x, y, z]
  have h_one_mul (x : M) : mulOp topOp x = x := by
    simpa only [hfun2_mul, hfun0_t, v0, Term.realize_var, val0] using
      eqv (ticrlMul ticrlTop v0) v0
        (fun _ _ w ↦ show ⊤ * w 0 = w 0 by rw [← ICRDLAlgebra.one_eq_top]; exact one_mul _)
        ![x, x, x]
  have h_mul_comm (x y : M) : mulOp x y = mulOp y x := by
    simpa only [hfun2_mul, v0, v1, Term.realize_var, val0, val1] using
      eqv (ticrlMul v0 v1) (ticrlMul v1 v0) (fun _ _ _ ↦ mul_comm _ _) ![x, y, x]
  have h_mul_one (x : M) : mulOp x topOp = x := by rw [h_mul_comm, h_one_mul]
  have h_resid_1 (x y z : M) :
      @LE.le M dlatM.toLE (mulOp x (infOp (himpOp x z) y)) z := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun2_mul, hfun2_inf, hfun2_himp, v0, v1, v2,
        Term.realize_var, val0, val1, val2] using
      eqv (ticrlSup (ticrlMul v0 (ticrlInf (ticrlHimp v0 v2) v1)) v2) v2
        (fun _ _ w ↦ sup_of_le_right
          ((ICRDLAlgebra.mul_le_mul_left (w 0) inf_le_left).trans
            (CommResiduatedLattice.mul_himp_le (w 0) (w 2)))) ![x, y, z]
  have h_resid_2 (x y z : M) :
      @LE.le M dlatM.toLE y (himpOp x (supOp (mulOp x y) z)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun2_mul, hfun2_himp, v0, v1, v2,
        Term.realize_var, val0, val1, val2] using
      eqv (ticrlSup v1 (ticrlHimp v0 (ticrlSup (ticrlMul v0 v1) v2)))
        (ticrlHimp v0 (ticrlSup (ticrlMul v0 v1) v2))
        (fun _ _ w ↦ sup_of_le_right
          (CommResiduatedLattice.mul_le_iff_le_himp.mp le_sup_left)) ![x, y, z]
  have h_resid (x y z : M) :
      @LE.le M dlatM.toLE (mulOp x y) z ↔ @LE.le M dlatM.toLE y (himpOp x z) := by
    constructor
    · intro h
      have h' : supOp (mulOp x y) z = z := (h_le_iff _ _).mp h
      have h2 := h_resid_2 x y z
      rwa [h'] at h2
    · intro h
      have h' : infOp (himpOp x z) y = y := by
        rw [h_inf_comm]; exact (h_le_inf_iff _ _).mp h
      have h1 := h_resid_1 x y z
      rwa [h'] at h1
  have h_P_adj_1 (x y : M) : @LE.le M dlatM.toLE (POp (infOp (GOp y) x)) y := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_P, hfun2_inf, hfun1_G, v0, v1,
        Term.realize_var, val0, val1] using
      eqv (ticrlSup (ticrlP (ticrlInf (ticrlG v1) v0)) v1) v1
        (fun _ _ w ↦ sup_of_le_right
          ((TenseICRDLAlgebra.P_mono inf_le_left).trans (TenseICRDLAlgebra.P_G_le (w 1))))
        ![x, y, x]
  have h_P_adj_2 (x y : M) : @LE.le M dlatM.toLE x (GOp (supOp (POp x) y)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_G, hfun1_P, v0, v1, Term.realize_var, val0, val1] using
      eqv (ticrlSup v0 (ticrlG (ticrlSup (ticrlP v0) v1)))
        (ticrlG (ticrlSup (ticrlP v0) v1))
        (fun _ _ w ↦ sup_of_le_right
          (TenseICRDLAlgebra.P_le_iff_le_G.mp le_sup_left)) ![x, y, x]
  have h_P_le_G (x y : M) :
      @LE.le M dlatM.toLE (POp x) y ↔ @LE.le M dlatM.toLE x (GOp y) := by
    constructor
    · intro h
      have h' : supOp (POp x) y = y := (h_le_iff _ _).mp h
      have h2 := h_P_adj_2 x y
      rwa [h'] at h2
    · intro h
      have h' : infOp (GOp y) x = x := by
        rw [h_inf_comm]; exact (h_le_inf_iff _ _).mp h
      have h1 := h_P_adj_1 x y
      rwa [h'] at h1
  have h_F_adj_1 (x y : M) : @LE.le M dlatM.toLE (FOp (infOp (HOp y) x)) y := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_F, hfun2_inf, hfun1_H, v0, v1,
        Term.realize_var, val0, val1] using
      eqv (ticrlSup (ticrlF (ticrlInf (ticrlH v1) v0)) v1) v1
        (fun _ _ w ↦ sup_of_le_right
          ((TenseICRDLAlgebra.F_mono inf_le_left).trans (TenseICRDLAlgebra.F_H_le (w 1))))
        ![x, y, x]
  have h_F_adj_2 (x y : M) : @LE.le M dlatM.toLE x (HOp (supOp (FOp x) y)) := by
    rw [h_le_iff]
    simpa only [hfun2_sup, hfun1_H, hfun1_F, v0, v1, Term.realize_var, val0, val1] using
      eqv (ticrlSup v0 (ticrlH (ticrlSup (ticrlF v0) v1)))
        (ticrlH (ticrlSup (ticrlF v0) v1))
        (fun _ _ w ↦ sup_of_le_right
          (TenseICRDLAlgebra.F_le_iff_le_H.mp le_sup_left)) ![x, y, x]
  have h_F_le_H (x y : M) :
      @LE.le M dlatM.toLE (FOp x) y ↔ @LE.le M dlatM.toLE x (HOp y) := by
    constructor
    · intro h
      have h' : supOp (FOp x) y = y := (h_le_iff _ _).mp h
      have h2 := h_F_adj_2 x y
      rwa [h'] at h2
    · intro h
      have h' : infOp (HOp y) x = x := by
        rw [h_inf_comm]; exact (h_le_inf_iff _ _).mp h
      have h1 := h_F_adj_1 x y
      rwa [h'] at h1
  refine
    { toDistribLattice := dlatM
      top := topOp
      bot := botOp
      le_top := h_le_top
      bot_le := h_bot_le
      mul := mulOp
      one := topOp
      himp := himpOp
      mul_assoc := h_mul_assoc
      one_mul := h_one_mul
      mul_one := h_mul_one
      mul_comm := h_mul_comm
      mul_le_iff_le_himp := h_resid _ _ _
      one_eq_top := rfl
      G := GOp
      H := HOp
      F := FOp
      P := POp
      P_le_iff_le_G := h_P_le_G _ _
      F_le_iff_le_H := h_F_le_H _ _
      G_bot := by
        simpa only [hfun1_G, hfun0_b] using
          eqv (ticrlG ticrlBot) ticrlBot (fun _ _ _ ↦ TenseICRDLAlgebra.G_bot)
            ![botOp, botOp, botOp]
      H_bot := by
        simpa only [hfun1_H, hfun0_b] using
          eqv (ticrlH ticrlBot) ticrlBot (fun _ _ _ ↦ TenseICRDLAlgebra.H_bot)
            ![botOp, botOp, botOp]
      G_mul_F_le x y := by
        change supOp (mulOp (GOp x) (FOp y)) (FOp (mulOp x y)) = FOp (mulOp x y)
        simpa only [hfun2_sup, hfun2_mul, hfun1_G, hfun1_F, v0, v1,
            Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlMul (ticrlG v0) (ticrlF v1)) (ticrlF (ticrlMul v0 v1)))
            (ticrlF (ticrlMul v0 v1))
            (fun _ _ w ↦ sup_of_le_right (TenseICRDLAlgebra.G_mul_F_le (w 0) (w 1))) ![x, y, x]
      H_mul_P_le x y := by
        change supOp (mulOp (HOp x) (POp y)) (POp (mulOp x y)) = POp (mulOp x y)
        simpa only [hfun2_sup, hfun2_mul, hfun1_H, hfun1_P, v0, v1,
            Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlMul (ticrlH v0) (ticrlP v1)) (ticrlP (ticrlMul v0 v1)))
            (ticrlP (ticrlMul v0 v1))
            (fun _ _ w ↦ sup_of_le_right (TenseICRDLAlgebra.H_mul_P_le (w 0) (w 1))) ![x, y, x]
      G_sup_le x y := by
        change supOp (GOp (supOp x y)) (supOp (GOp x) (FOp y)) = supOp (GOp x) (FOp y)
        simpa only [hfun2_sup, hfun1_G, hfun1_F, v0, v1, Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlG (ticrlSup v0 v1)) (ticrlSup (ticrlG v0) (ticrlF v1)))
            (ticrlSup (ticrlG v0) (ticrlF v1))
            (fun _ _ w ↦ sup_of_le_right (TenseICRDLAlgebra.G_sup_le (w 0) (w 1))) ![x, y, x]
      H_sup_le x y := by
        change supOp (HOp (supOp x y)) (supOp (HOp x) (POp y)) = supOp (HOp x) (POp y)
        simpa only [hfun2_sup, hfun1_H, hfun1_P, v0, v1, Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlH (ticrlSup v0 v1)) (ticrlSup (ticrlH v0) (ticrlP v1)))
            (ticrlSup (ticrlH v0) (ticrlP v1))
            (fun _ _ w ↦ sup_of_le_right (TenseICRDLAlgebra.H_sup_le (w 0) (w 1))) ![x, y, x]
      G_himp_le x y := by
        change supOp (GOp (himpOp x y)) (himpOp (GOp x) (GOp y)) = himpOp (GOp x) (GOp y)
        simpa only [hfun2_sup, hfun1_G, hfun2_himp, v0, v1, Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlG (ticrlHimp v0 v1)) (ticrlHimp (ticrlG v0) (ticrlG v1)))
            (ticrlHimp (ticrlG v0) (ticrlG v1))
            (fun _ _ w ↦ sup_of_le_right (TenseICRDLAlgebra.G_himp_le (w 0) (w 1))) ![x, y, x]
      H_himp_le x y := by
        change supOp (HOp (himpOp x y)) (himpOp (HOp x) (HOp y)) = himpOp (HOp x) (HOp y)
        simpa only [hfun2_sup, hfun1_H, hfun2_himp, v0, v1, Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlH (ticrlHimp v0 v1)) (ticrlHimp (ticrlH v0) (ticrlH v1)))
            (ticrlHimp (ticrlH v0) (ticrlH v1))
            (fun _ _ w ↦ sup_of_le_right (TenseICRDLAlgebra.H_himp_le (w 0) (w 1))) ![x, y, x]
      G_inf_F_le x y := by
        change supOp (infOp (GOp x) (FOp y)) (FOp (infOp x y)) = FOp (infOp x y)
        simpa only [hfun2_sup, hfun2_inf, hfun1_G, hfun1_F, v0, v1,
            Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlInf (ticrlG v0) (ticrlF v1)) (ticrlF (ticrlInf v0 v1)))
            (ticrlF (ticrlInf v0 v1))
            (fun _ _ w ↦ sup_of_le_right (StrongTenseICRDLAlgebra.G_inf_F_le (w 0) (w 1)))
            ![x, y, x]
      H_inf_P_le x y := by
        change supOp (infOp (HOp x) (POp y)) (POp (infOp x y)) = POp (infOp x y)
        simpa only [hfun2_sup, hfun2_inf, hfun1_H, hfun1_P, v0, v1,
            Term.realize_var, val0, val1] using
          eqv (ticrlSup (ticrlInf (ticrlH v0) (ticrlP v1)) (ticrlP (ticrlInf v0 v1)))
            (ticrlP (ticrlInf v0 v1))
            (fun _ _ w ↦ sup_of_le_right (StrongTenseICRDLAlgebra.H_inf_P_le (w 0) (w 1)))
            ![x, y, x] }

lemma instTICRLStructure_strongTenseICRDLAlgebraOfModels {M : Type u} [str : tICRLLang.Structure M]
    (hM : ∀ e ∈ finEquationalTheory tICRLClass.{v}, SatisfiesEquation M e.2.1 e.2.2) :
    @instTICRLStructureOfAlgebra M
      (strongTenseICRDLAlgebraOfModels hM).toTenseICRDLAlgebra = str := by
  let lhs := @instTICRLStructureOfAlgebra M
    (strongTenseICRDLAlgebraOfModels hM).toTenseICRDLAlgebra
  have hf : @Structure.funMap tICRLLang M lhs = @Structure.funMap tICRLLang M str := by
    funext n f xs
    cases n with
    | zero =>
      have hxs : (![] : Fin 0 → M) = xs := Subsingleton.elim ![] xs
      cases f
      · exact congrArg (@Structure.funMap tICRLLang M str 0 TICRLConst.bot) hxs
      · exact congrArg (@Structure.funMap tICRLLang M str 0 TICRLConst.top) hxs
    | succ n =>
      cases n with
      | zero =>
        have hxs : ![xs 0] = xs := funext fun i ↦ by fin_cases i; rfl
        cases f
        · exact congrArg (@Structure.funMap tICRLLang M str 1 TICRLUnary.G) hxs
        · exact congrArg (@Structure.funMap tICRLLang M str 1 TICRLUnary.F) hxs
        · exact congrArg (@Structure.funMap tICRLLang M str 1 TICRLUnary.H) hxs
        · exact congrArg (@Structure.funMap tICRLLang M str 1 TICRLUnary.P) hxs
      | succ n =>
        cases n with
        | zero =>
          have hxs : ![xs 0, xs 1] = xs := funext fun i ↦ by fin_cases i <;> rfl
          cases f
          · exact congrArg (@Structure.funMap tICRLLang M str 2 TICRLBinary.inf) hxs
          · exact congrArg (@Structure.funMap tICRLLang M str 2 TICRLBinary.sup) hxs
          · exact congrArg (@Structure.funMap tICRLLang M str 2 TICRLBinary.mul) hxs
          · exact congrArg (@Structure.funMap tICRLLang M str 2 TICRLBinary.himp) hxs
        | succ _ => exact Empty.elim f
  have hr : @Structure.RelMap tICRLLang M lhs = @Structure.RelMap tICRLLang M str := by
    funext n r xs
    exact Empty.elim r
  change lhs = str
  rcases lhs with ⟨f₁, r₁⟩
  rcases str with ⟨f₂, r₂⟩
  congr

lemma tDRLClass_eq_modelsFinEquations :
    tDRLClass.{u} = modelsFinEquations.{0, 0, u} (finEquationalTheory tDRLClass.{u}) := by
  refine Set.Subset.antisymm (subset_modelsFinEquations_finEquationalTheory _) ?_
  intro B hB
  exact ⟨tenseDRLAlgebraOfModels hB, instTDRLStructure_tenseDRLAlgebraOfModels hB⟩

/-- `tDRLClass` is an equational variety (`FirstOrder.Language.IsEquationalVariety`). -/
theorem isEquationalVariety_tDRLClass : IsEquationalVariety tDRLClass.{u} :=
  ⟨finEquationalTheory tDRLClass.{u}, tDRLClass_eq_modelsFinEquations⟩

lemma tICRLClass_eq_modelsFinEquations :
    tICRLClass.{u} = modelsFinEquations.{0, 0, u} (finEquationalTheory tICRLClass.{u}) := by
  refine Set.Subset.antisymm (subset_modelsFinEquations_finEquationalTheory _) ?_
  intro B hB
  exact ⟨strongTenseICRDLAlgebraOfModels hB,
    instTICRLStructure_strongTenseICRDLAlgebraOfModels hB⟩

/-- `tICRLClass` is an equational variety (`FirstOrder.Language.IsEquationalVariety`). -/
theorem isEquationalVariety_tICRLClass : IsEquationalVariety tICRLClass.{u} :=
  ⟨finEquationalTheory tICRLClass.{u}, tICRLClass_eq_modelsFinEquations⟩

/-- Every quotient `c.Quotient` of a `StrongTenseICRDLAlgebra L` by a `tICRLLang`-congruence `c`
carries a canonical `StrongTenseICRDLAlgebra` whose induced `tICRLLang.Structure` agrees with
`c.Quotient`'s quotient `Structure`. -/
@[expose, instance_reducible]
def quotientStrongTenseICRDLAlgebra {L : Type u} [algL : StrongTenseICRDLAlgebra L]
    [strL : tICRLLang.Structure L] (hL : instTICRLStructureOfAlgebra L = strL)
    (c : tICRLLang.Congruence L) :
    StrongTenseICRDLAlgebra c.Quotient :=
  strongTenseICRDLAlgebraOfModels.{u, u} fun _ he ↦
    SatisfiesEquation.of_surjective c.quotMk c.quotMk_surjective
      (he (@Bundled.of tICRLLang.Structure L strL) ⟨algL, hL⟩)

lemma instTICRLStructure_quotientStrongTenseICRDLAlgebra {L : Type u} [StrongTenseICRDLAlgebra L]
    [strL : tICRLLang.Structure L] (hL : instTICRLStructureOfAlgebra L = strL)
    (c : tICRLLang.Congruence L) :
    @instTICRLStructureOfAlgebra c.Quotient
      (quotientStrongTenseICRDLAlgebra hL c).toTenseICRDLAlgebra =
      c.instStructureQuotient :=
  instTICRLStructure_strongTenseICRDLAlgebraOfModels.{u, u} _

end RecoverAlgebra

end Papers.arxiv_2312_10876
