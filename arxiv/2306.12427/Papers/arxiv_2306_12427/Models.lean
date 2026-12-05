module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Denis Zelent,
"Transitivity of implicative aBE algebras", arXiv:2306.12427 (v1),
https://arxiv.org/abs/2306.12427v1 (DOI: 10.17951/a.2022.76.2.55-58;
Ann. Univ. Mariae Curie-Sklodowska Sect. A 76(2), 55-58, 2023).
Original paper copyright (c) 2023 Denis Zelent, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2306_12427.Transitivity

/-!
# Concrete Models and Axiom-Sharpness Counterexamples for Implicative aBE Algebras

This module constructs concrete infinite and finite models illustrating the scope and sharpness of
Denis Zelent's transitivity theorem for implicative antisymmetric BE algebras
(`ImplicativeABEAlgebra`):

1. **Infinite, unbounded intended-domain model (`CofiniteSet α`)**: the collection of cofinite
   subsets of a type `α` equipped with top element `Set.univ`, subset order `⊆`, and set
   implication $s \to t = s^c \cup t$ forms an `ImplicativeABEAlgebra`. Whenever `α` is infinite,
   `CofiniteSet α` is infinite and admits no least element (`CofiniteSet.not_exists_bot`), so it
   cannot carry any Boolean algebra or bounded BCK structure, while concrete chains of cofinite
   subsets of `ℕ` instantiate `ImplicativeABEAlgebra.imp_eq_one_trans` non-vacuously
   (`CofiniteSet.cofiniteNat_strict_chain_trans` and
   `CofiniteSet.cofiniteNat_strict_three_chain_trans`).
2. **Sharpness of implicativity (`NonTransitiveABE`)**: a four-element antisymmetric BE algebra
   (`ABEAlgebra`) failing contraction (`¬ BEAlgebra.IsImplicative NonTransitiveABE`) and failing
   implication transitivity (`¬ BEAlgebra.IsImpTransitive NonTransitiveABE`).
3. **Sharpness of antisymmetry (`NonAntisymmImplicativeBE`)**: a three-element BE algebra
   satisfying contraction (`BEAlgebra.IsImplicative NonAntisymmImplicativeBE`) that fails
   implication antisymmetry (`NonAntisymmImplicativeBE.exists_imp_eq_one_and_ne`) and fails
   join-commutativity (`¬ BEAlgebra.IsSupComm NonAntisymmImplicativeBE`), separating implicative BE
   algebras without antisymmetry from aBE, Tarski, and BCK algebras.
4. **Strict inclusion in commutative BCK algebras (`LukasiewiczThree`)**: the three-element
   Łukasiewicz chain $0 < \mathrm{half} < 1$, which is a join-commutative BCK algebra and an aBE
   algebra (`LukasiewiczThree.isSupComm`, `LukasiewiczThree.isImpTransitive`) yet fails contraction
   (`¬ BEAlgebra.IsImplicative LukasiewiczThree`), showing that implicative aBE algebras form a
   strict subclass of commutative BCK algebras.

## Main declarations

- `CofiniteSet`, `CofiniteSet.cofiniteImp`, `CofiniteSet.instBEAlgebra`,
  `CofiniteSet.instABEAlgebra`, `CofiniteSet.instImplicativeABEAlgebra`: cofinite subsets of `α`
  as an implicative aBE algebra.
- `CofiniteSet.complSingleton`, `CofiniteSet.instInfinite`, `CofiniteSet.instNontrivial`,
  `CofiniteSet.not_exists_bot`: co-singleton embedding, infinitude, and absence of a bottom element
  on `CofiniteSet α` for `[Infinite α]`.
- `CofiniteSet.dropZero`, `CofiniteSet.dropZeroOne`, `CofiniteSet.dropZeroOneTwo`,
  `CofiniteSet.cofiniteNat_strict_chain_trans`,
  `CofiniteSet.cofiniteNat_strict_three_chain_trans`: concrete non-vacuous strict chains in
  `CofiniteSet ℕ` instantiating implication transitivity.
- `NonTransitiveABE`, `NonTransitiveABE.instBEAlgebra`, `NonTransitiveABE.instABEAlgebra`,
  `NonTransitiveABE.not_isImplicative`, `NonTransitiveABE.not_isImpTransitive`: four-element aBE
  counterexample showing that contraction cannot be omitted in transitivity.
- `NonAntisymmImplicativeBE`, `NonAntisymmImplicativeBE.instBEAlgebra`,
  `NonAntisymmImplicativeBE.isImplicative`, `NonAntisymmImplicativeBE.exists_imp_eq_one_and_ne`,
  `NonAntisymmImplicativeBE.not_isSupComm`: three-element implicative BE counterexample showing
  that antisymmetry cannot be omitted.
- `LukasiewiczThree`, `LukasiewiczThree.instBCKAlgebra`, `LukasiewiczThree.instABEAlgebra`,
  `LukasiewiczThree.isSupComm`, `LukasiewiczThree.isImpTransitive`,
  `LukasiewiczThree.not_isImplicative`: three-element Łukasiewicz commutative BCK algebra
  witnessing strictness of the inclusion of implicative aBE algebras in commutative BCK algebras.

## Source correspondence

Corresponds to Denis Zelent, *"Transitivity of implicative aBE algebras"*, `arXiv:2306.12427v1`
(`main.tex`, lines 50–95 and 206–213):

- Intended non-Boolean models of Definition 1 and Theorem 1 (`main.tex`, lines
  68–88 and 206–213): `CofiniteSet`, `CofiniteSet.instImplicativeABEAlgebra`,
  `CofiniteSet.not_exists_bot`, `CofiniteSet.cofiniteNat_strict_chain_trans`, and
  `CofiniteSet.cofiniteNat_strict_three_chain_trans`.
- Axiom-independence counterexamples for Definition 1 (`\label{bckdef5}` and `\label{bckdef6}`)
  and Definition 2 (`main.tex`, lines 82–95): `NonTransitiveABE` (dropping `\label{bckdef6}`) and
  `NonAntisymmImplicativeBE` (dropping `\label{bckdef5}`).
- Strictness of the inclusion into commutative BCK algebras in the Abstract and Introduction
  (`main.tex`, lines 50–52 and 62): `LukasiewiczThree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12427

/-! ### 1. Infinite Unbounded Model: Cofinite Subsets -/

/-- A *cofinite subset* of `α` is a subset `carrier : Set α` whose complement `carrierᶜ` is
finite. Equipped with `Set.univ` as `1` and set-theoretic implication $s \to t = s^c \cup t$,
`CofiniteSet α` forms a canonical implicative aBE algebra that has no least element whenever `α` is
infinite. -/
@[ext]
structure CofiniteSet (α : Type*) where
  /-- Underlying subset of `α`. -/
  carrier : Set α
  /-- Finiteness of the complement `carrierᶜ`. -/
  finite_compl : carrierᶜ.Finite

namespace CofiniteSet

section GeneralCarrier

/-- Top element `1` of `CofiniteSet α`, given by `Set.univ`. -/
instance instOne (α : Type*) : One (CofiniteSet α) where
  one := ⟨Set.univ, by rw [Set.compl_univ]; exact Set.finite_empty⟩

@[simp, grind =]
theorem carrier_one {α : Type*} : (1 : CofiniteSet α).carrier = Set.univ :=
  rfl

/-- Inclusion order on `CofiniteSet α`: `s ≤ t` iff `s.carrier ⊆ t.carrier`. -/
instance instLE (α : Type*) : LE (CofiniteSet α) where
  le s t := s.carrier ⊆ t.carrier

@[simp, grind =]
theorem le_iff_subset {α : Type*} {s t : CofiniteSet α} : s ≤ t ↔ s.carrier ⊆ t.carrier :=
  Iff.rfl

/-- Classical implication $s \to t = s^c \cup t$ on cofinite subsets of `α`; its complement
$s \cap t^c$ is finite as a subset of $t^c$. -/
def cofiniteImp {α : Type*} (s t : CofiniteSet α) : CofiniteSet α :=
  ⟨s.carrierᶜ ∪ t.carrier, by
    rw [Set.compl_union, compl_compl]
    exact t.finite_compl.subset Set.inter_subset_right⟩

/-- Definitional unfolding of `CofiniteSet.cofiniteImp`. -/
theorem cofiniteImp_def {α : Type*} (s t : CofiniteSet α) :
    cofiniteImp s t =
      ⟨s.carrierᶜ ∪ t.carrier, by
        rw [Set.compl_union, compl_compl]
        exact t.finite_compl.subset Set.inter_subset_right⟩ :=
  rfl

@[simp, grind =]
theorem carrier_cofiniteImp {α : Type*} (s t : CofiniteSet α) :
    (cofiniteImp s t).carrier = s.carrierᶜ ∪ t.carrier :=
  rfl

/-- Canonical BE algebra structure on `CofiniteSet α` with implication `cofiniteImp`. -/
instance instBEAlgebra (α : Type*) : _root_.BEAlgebra (CofiniteSet α) where
  toOne := inferInstance
  toLE := inferInstance
  imp := cofiniteImp
  imp_self s := CofiniteSet.ext (Set.compl_union_self s.carrier)
  imp_one s := CofiniteSet.ext (Set.union_univ s.carrierᶜ)
  one_imp s := CofiniteSet.ext (by
    rw [carrier_cofiniteImp, carrier_one, Set.compl_univ, Set.empty_union])
  imp_left_comm s t u := CofiniteSet.ext (Set.union_left_comm s.carrierᶜ t.carrierᶜ u.carrier)
  le_iff_imp_eq_one s t := by
    constructor
    · intro h
      refine CofiniteSet.ext (Set.eq_univ_of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s.carrier
      · exact Or.inr (h hx)
      · exact Or.inl hx
    · intro h x hxs
      have hu : x ∈ (cofiniteImp s t).carrier := by
        rw [h]
        trivial
      rcases hu with hns | hxt
      · exact absurd hxs hns
      · exact hxt

@[simp, grind =]
theorem imp_eq_cofiniteImp {α : Type*} (s t : CofiniteSet α) :
    _root_.BEAlgebra.imp s t = cofiniteImp s t :=
  rfl

/-- Canonical antisymmetric BE algebra structure on `CofiniteSet α`. -/
instance instABEAlgebra (α : Type*) : ABEAlgebra (CofiniteSet α) where
  toBEAlgebra := inferInstance
  imp_antisymm {s t} hst hts :=
    CofiniteSet.ext (Set.Subset.antisymm
      ((_root_.BEAlgebra.le_iff_imp_eq_one s t).2 hst)
      ((_root_.BEAlgebra.le_iff_imp_eq_one t s).2 hts))

/-- Canonical implicative aBE algebra structure on `CofiniteSet α`. -/
instance instImplicativeABEAlgebra (α : Type*) : ImplicativeABEAlgebra (CofiniteSet α) where
  toABEAlgebra := inferInstance
  imp_contraction s t := by
    apply CofiniteSet.ext
    rw [imp_eq_cofiniteImp, imp_eq_cofiniteImp, carrier_cofiniteImp, carrier_cofiniteImp,
      Set.compl_union, compl_compl]
    exact Set.union_eq_right.2 Set.inter_subset_left

/-- The cofinite complement `{a}ᶜ` of a singleton `{a}` in `α`. -/
def complSingleton {α : Type*} (a : α) : CofiniteSet α :=
  ⟨{a}ᶜ, by
    rw [compl_compl]
    exact Set.finite_singleton a⟩

/-- Definitional unfolding of `CofiniteSet.complSingleton`. -/
theorem complSingleton_def {α : Type*} (a : α) :
    complSingleton a =
      ⟨{a}ᶜ, by
        rw [compl_compl]
        exact Set.finite_singleton a⟩ :=
  rfl

@[simp, grind =]
theorem carrier_complSingleton {α : Type*} (a : α) :
    (complSingleton a).carrier = {a}ᶜ :=
  rfl

/-- The co-singleton map `complSingleton : α → CofiniteSet α` is injective. -/
theorem complSingleton_injective (α : Type*) :
    Function.Injective (complSingleton (α := α)) := by
  intro a b hab
  have hc : ({a} : Set α)ᶜ = {b}ᶜ := congrArg carrier hab
  exact Set.singleton_eq_singleton_iff.1 (compl_inj_iff.1 hc)

end GeneralCarrier

section InfiniteCarrier

/-- Whenever `α` is infinite, `CofiniteSet α` is infinite via `complSingleton`. -/
instance instInfinite (α : Type*) [Infinite α] : Infinite (CofiniteSet α) :=
  Infinite.of_injective complSingleton (complSingleton_injective α)

/-- Whenever `α` is infinite, `CofiniteSet α` is nontrivial. -/
instance instNontrivial (α : Type*) [Infinite α] : Nontrivial (CofiniteSet α) :=
  inferInstance

/-- When `α` is infinite, `CofiniteSet α` has no least element (`⊥`): any element lying below every
co-singleton `{a}ᶜ` would have empty carrier and hence infinite complement `Set.univ`,
contradicting `finite_compl`. In particular, `CofiniteSet α` does not admit a Boolean algebra or
bounded BCK algebra structure compatible with its order. -/
theorem not_exists_bot (α : Type*) [Infinite α] :
    ¬ ∃ b : CofiniteSet α, ∀ s : CofiniteSet α, b ≤ s := by
  rintro ⟨b, hb⟩
  have h_empty : b.carrier = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun a ha ↦ ?_
    have ha' : a ∈ (complSingleton a).carrier := hb (complSingleton a) ha
    exact ha' rfl
  have h_univ : b.carrierᶜ = Set.univ := by
    rw [h_empty, Set.compl_empty]
  have h_fin : (Set.univ : Set α).Finite := h_univ ▸ b.finite_compl
  exact Set.infinite_univ h_fin

end InfiniteCarrier

section NatChain

/-- The cofinite subset `ℕ \ {0}` in `CofiniteSet ℕ`. -/
def dropZero : CofiniteSet ℕ :=
  complSingleton 0

@[simp, grind =]
theorem carrier_dropZero : dropZero.carrier = ({0} : Set ℕ)ᶜ :=
  rfl

/-- The cofinite subset `ℕ \ {0, 1}` in `CofiniteSet ℕ`. -/
def dropZeroOne : CofiniteSet ℕ :=
  ⟨({0, 1} : Set ℕ)ᶜ, by
    rw [compl_compl]
    exact (Set.finite_singleton 1).insert 0⟩

@[simp, grind =]
theorem carrier_dropZeroOne : dropZeroOne.carrier = ({0, 1} : Set ℕ)ᶜ :=
  rfl

/-- The cofinite subset `ℕ \ {0, 1, 2}` in `CofiniteSet ℕ`. -/
def dropZeroOneTwo : CofiniteSet ℕ :=
  ⟨({0, 1, 2} : Set ℕ)ᶜ, by
    rw [compl_compl]
    exact ((Set.finite_singleton 2).insert 1).insert 0⟩

@[simp, grind =]
theorem carrier_dropZeroOneTwo : dropZeroOneTwo.carrier = ({0, 1, 2} : Set ℕ)ᶜ :=
  rfl

/-- Concrete strict chain `ℕ \ {0, 1} < ℕ \ {0} < ℕ` in the infinite unbounded implicative aBE
algebra `CofiniteSet ℕ`, non-vacuously instantiating `ImplicativeABEAlgebra.imp_eq_one_trans`. -/
theorem cofiniteNat_strict_chain_trans :
    dropZeroOne ≠ dropZero ∧
      dropZero ≠ (1 : CofiniteSet ℕ) ∧
      dropZeroOne ≠ (1 : CofiniteSet ℕ) ∧
      _root_.BEAlgebra.imp dropZeroOne dropZero = 1 ∧
      _root_.BEAlgebra.imp dropZero (1 : CofiniteSet ℕ) = 1 ∧
      _root_.BEAlgebra.imp dropZeroOne (1 : CofiniteSet ℕ) = 1 := by
  have hne01_0 : dropZeroOne ≠ dropZero := by
    intro h
    have hmem : (1 : ℕ) ∈ dropZeroOne.carrier ↔ (1 : ℕ) ∈ dropZero.carrier := by rw [h]
    have h1_in : (1 : ℕ) ∈ dropZero.carrier := fun hc ↦
      absurd (Set.mem_singleton_iff.1 hc) (by decide)
    have h1_not : (1 : ℕ) ∉ dropZeroOne.carrier := fun hc ↦ hc (Or.inr rfl)
    exact h1_not (hmem.2 h1_in)
  have hne0_1 : dropZero ≠ (1 : CofiniteSet ℕ) := by
    intro h
    have hmem : (0 : ℕ) ∈ dropZero.carrier ↔ (0 : ℕ) ∈ (1 : CofiniteSet ℕ).carrier := by rw [h]
    exact hmem.2 trivial rfl
  have hne01_1 : dropZeroOne ≠ (1 : CofiniteSet ℕ) := by
    intro h
    have hmem : (0 : ℕ) ∈ dropZeroOne.carrier ↔ (0 : ℕ) ∈ (1 : CofiniteSet ℕ).carrier := by rw [h]
    exact hmem.2 trivial (Or.inl rfl)
  have himp1 : _root_.BEAlgebra.imp dropZeroOne dropZero = 1 :=
    (_root_.BEAlgebra.le_iff_imp_eq_one dropZeroOne dropZero).1 fun _ hx h0 ↦ hx (Or.inl h0)
  have himp2 : _root_.BEAlgebra.imp dropZero (1 : CofiniteSet ℕ) = 1 :=
    _root_.BEAlgebra.imp_one dropZero
  exact ⟨hne01_0, hne0_1, hne01_1, himp1, himp2,
    ImplicativeABEAlgebra.imp_eq_one_trans himp1 himp2⟩

/-- Concrete three-element strict chain `ℕ \ {0, 1, 2} < ℕ \ {0, 1} < ℕ \ {0}` of pairwise
distinct non-top elements in `CofiniteSet ℕ`, deriving
`_root_.BEAlgebra.imp dropZeroOneTwo dropZero = 1` via `ImplicativeABEAlgebra.imp_eq_one_trans`. -/
theorem cofiniteNat_strict_three_chain_trans :
    dropZeroOneTwo ≠ dropZeroOne ∧
      dropZeroOne ≠ dropZero ∧
      dropZero ≠ (1 : CofiniteSet ℕ) ∧
      _root_.BEAlgebra.imp dropZeroOneTwo dropZeroOne = 1 ∧
      _root_.BEAlgebra.imp dropZeroOne dropZero = 1 ∧
      _root_.BEAlgebra.imp dropZeroOneTwo dropZero = 1 := by
  have hne2_1 : dropZeroOneTwo ≠ dropZeroOne := by
    intro h
    have hmem : (2 : ℕ) ∈ dropZeroOneTwo.carrier ↔ (2 : ℕ) ∈ dropZeroOne.carrier := by rw [h]
    have h2_in : (2 : ℕ) ∈ dropZeroOne.carrier := by
      rintro (h0 | h1)
      · exact absurd h0 (by decide)
      · exact absurd (Set.mem_singleton_iff.1 h1) (by decide)
    have h2_not : (2 : ℕ) ∉ dropZeroOneTwo.carrier := fun hc ↦ hc (Or.inr (Or.inr rfl))
    exact h2_not (hmem.2 h2_in)
  have hchain := cofiniteNat_strict_chain_trans
  have himp12 : _root_.BEAlgebra.imp dropZeroOneTwo dropZeroOne = 1 :=
    (_root_.BEAlgebra.le_iff_imp_eq_one dropZeroOneTwo dropZeroOne).1 fun _ hx h01 ↦
      hx (h01.elim Or.inl fun h1 ↦ Or.inr (Or.inl h1))
  have himp23 : _root_.BEAlgebra.imp dropZeroOne dropZero = 1 := hchain.2.2.2.1
  exact ⟨hne2_1, hchain.1, hchain.2.1, himp12, himp23,
    ImplicativeABEAlgebra.imp_eq_one_trans himp12 himp23⟩

end NatChain

end CofiniteSet

/-! ### 2. Sharpness of Implicativity: `NonTransitiveABE` -/

/-- Four-element antisymmetric BE algebra (`one`, `a`, `b`, `c`) that fails contraction
$(x \to y) \to x = x$ and fails implication transitivity ($a \to b = 1$ and $b \to c = 1$, yet
$a \to c = c \neq 1$), demonstrating that contraction cannot be omitted from the transitivity
theorem for implicative aBE algebras. -/
inductive NonTransitiveABE : Type
  | one : NonTransitiveABE
  | a : NonTransitiveABE
  | b : NonTransitiveABE
  | c : NonTransitiveABE
  deriving DecidableEq, Repr

namespace NonTransitiveABE

/-- Finite enumeration of the four elements of `NonTransitiveABE`. -/
instance instFintype : Fintype NonTransitiveABE where
  elems := {.one, .a, .b, .c}
  complete x := by cases x <;> simp

/-- `NonTransitiveABE` is nontrivial (`one ≠ a`). -/
instance instNontrivial : Nontrivial NonTransitiveABE :=
  ⟨⟨.one, .a, by decide⟩⟩

/-- Designated top element `1` of `NonTransitiveABE`. -/
instance instOne : One NonTransitiveABE :=
  ⟨.one⟩

/-- Implication table of `NonTransitiveABE`. -/
def impTable : NonTransitiveABE → NonTransitiveABE → NonTransitiveABE
  | .one, y => y
  | _, .one => .one
  | .a, .a => .one
  | .a, .b => .one
  | .a, .c => .c
  | .b, .a => .a
  | .b, .b => .one
  | .b, .c => .one
  | .c, .a => .a
  | .c, .b => .b
  | .c, .c => .one

/-- Induced relation $x \le y \iff x \to y = 1$ on `NonTransitiveABE`. -/
instance instLE : LE NonTransitiveABE :=
  ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `NonTransitiveABE`. -/
instance instDecidableLE (x y : NonTransitiveABE) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- BE algebra structure on `NonTransitiveABE`. -/
instance instBEAlgebra : _root_.BEAlgebra NonTransitiveABE where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- Antisymmetric BE algebra (`ABEAlgebra`) structure on `NonTransitiveABE`. -/
instance instABEAlgebra : ABEAlgebra NonTransitiveABE where
  toBEAlgebra := inferInstance
  imp_antisymm {x y} := by cases x <;> cases y <;> decide

@[simp, grind =]
theorem imp_eq (x y : NonTransitiveABE) : _root_.BEAlgebra.imp x y = impTable x y :=
  rfl

/-- `NonTransitiveABE` is not implicative, witnessed by $(b \to a) \to b = 1 \neq b$. -/
theorem not_isImplicative : ¬ BEAlgebra.IsImplicative NonTransitiveABE := by
  rw [BEAlgebra.isImplicative_iff]
  intro h
  have hba := h .b .a
  rw [imp_eq, imp_eq] at hba
  exact absurd hba (by decide)

/-- `NonTransitiveABE` fails the implication-transitivity property, witnessed by $a \to b = 1$ and
$b \to c = 1$ while $a \to c = c \neq 1$. -/
theorem not_isImpTransitive : ¬ BEAlgebra.IsImpTransitive NonTransitiveABE := by
  rw [BEAlgebra.isImpTransitive_iff]
  intro h
  have habc := h .a .b .c rfl rfl
  rw [imp_eq] at habc
  exact absurd habc (by decide)

end NonTransitiveABE

/-! ### 3. Sharpness of Antisymmetry: `NonAntisymmImplicativeBE` -/

/-- Three-element BE algebra (`one`, `a`, `b`) with $1 \to y = y$ and $x \to y = 1$ for $x \neq 1$:
it satisfies the contraction law (`BEAlgebra.IsImplicative`), yet $a \to b = 1 = b \to a$ for
$a \neq b$, showing that an implicative BE algebra without antisymmetry need not be an aBE algebra,
a Tarski algebra, or a BCK algebra. -/
inductive NonAntisymmImplicativeBE : Type
  | one : NonAntisymmImplicativeBE
  | a : NonAntisymmImplicativeBE
  | b : NonAntisymmImplicativeBE
  deriving DecidableEq, Repr

namespace NonAntisymmImplicativeBE

/-- Finite enumeration of the three elements of `NonAntisymmImplicativeBE`. -/
instance instFintype : Fintype NonAntisymmImplicativeBE where
  elems := {.one, .a, .b}
  complete x := by cases x <;> simp

/-- `NonAntisymmImplicativeBE` is nontrivial (`one ≠ a`). -/
instance instNontrivial : Nontrivial NonAntisymmImplicativeBE :=
  ⟨⟨.one, .a, by decide⟩⟩

/-- Designated top element `1` of `NonAntisymmImplicativeBE`. -/
instance instOne : One NonAntisymmImplicativeBE :=
  ⟨.one⟩

/-- Implication table of `NonAntisymmImplicativeBE`: `one → y = y`, and `x → y = one` for
`x ≠ one`. -/
def impTable : NonAntisymmImplicativeBE → NonAntisymmImplicativeBE → NonAntisymmImplicativeBE
  | .one, y => y
  | .a, _ => .one
  | .b, _ => .one

/-- Induced preorder $x \le y \iff x \to y = 1$ on `NonAntisymmImplicativeBE`. -/
instance instLE : LE NonAntisymmImplicativeBE :=
  ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `NonAntisymmImplicativeBE`. -/
instance instDecidableLE (x y : NonAntisymmImplicativeBE) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- BE algebra structure on `NonAntisymmImplicativeBE`. -/
instance instBEAlgebra : _root_.BEAlgebra NonAntisymmImplicativeBE where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

@[simp, grind =]
theorem imp_eq (x y : NonAntisymmImplicativeBE) : _root_.BEAlgebra.imp x y = impTable x y :=
  rfl

/-- `NonAntisymmImplicativeBE` satisfies the contraction law $(x \to y) \to x = x$. -/
theorem isImplicative : BEAlgebra.IsImplicative NonAntisymmImplicativeBE := by
  rw [BEAlgebra.isImplicative_iff]
  intro x y
  cases x <;> cases y <;> rfl

/-- Failure of implication antisymmetry on `NonAntisymmImplicativeBE`: $a \to b = 1$ and
$b \to a = 1$, yet $a \neq b$. -/
theorem exists_imp_eq_one_and_ne :
    ∃ x y : NonAntisymmImplicativeBE,
      _root_.BEAlgebra.imp x y = 1 ∧ _root_.BEAlgebra.imp y x = 1 ∧ x ≠ y :=
  ⟨.a, .b, rfl, rfl, by decide⟩

/-- Failure of join-commutativity (and hence of Tarski quasi-commutativity and commutative BCK
structure) on `NonAntisymmImplicativeBE`: $(a \to b) \to b = b \neq a = (b \to a) \to a$. -/
theorem not_isSupComm : ¬ _root_.BEAlgebra.IsSupComm NonAntisymmImplicativeBE := by
  rw [_root_.BEAlgebra.isSupComm_iff]
  intro h
  have hab := h .a .b
  rw [_root_.BEAlgebra.cup_def, _root_.BEAlgebra.cup_def, imp_eq, imp_eq, imp_eq, imp_eq] at hab
  exact absurd hab (by decide)

end NonAntisymmImplicativeBE

/-! ### 4. Strictness of Inclusion in Commutative BCK Algebras: `LukasiewiczThree` -/

/-- The three-element Łukasiewicz chain $0 < \mathrm{half} < 1$ equipped with Łukasiewicz
implication: a join-commutative BCK algebra (and hence a transitive aBE algebra) that fails
contraction $(x \to y) \to x = x$, witnessing that implicative aBE algebras form a strict subclass
of commutative BCK algebras. -/
inductive LukasiewiczThree : Type
  | zero : LukasiewiczThree
  | half : LukasiewiczThree
  | one : LukasiewiczThree
  deriving DecidableEq, Repr

namespace LukasiewiczThree

/-- Finite enumeration of the three elements of `LukasiewiczThree`. -/
instance instFintype : Fintype LukasiewiczThree where
  elems := {.zero, .half, .one}
  complete x := by cases x <;> simp

/-- `LukasiewiczThree` is nontrivial (`zero ≠ one`). -/
instance instNontrivial : Nontrivial LukasiewiczThree :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- Designated top element `1` of `LukasiewiczThree`. -/
instance instOne : One LukasiewiczThree :=
  ⟨.one⟩

/-- Łukasiewicz implication table on the chain `zero < half < one`. -/
def impTable : LukasiewiczThree → LukasiewiczThree → LukasiewiczThree
  | .zero, _ => .one
  | .half, .zero => .half
  | .half, .half => .one
  | .half, .one => .one
  | .one, y => y

/-- Order relation $x \le y \iff x \to y = 1$ on `LukasiewiczThree`. -/
instance instLE : LE LukasiewiczThree :=
  ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `LukasiewiczThree`. -/
instance instDecidableLE (x y : LukasiewiczThree) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- BCK algebra structure on `LukasiewiczThree` (inducing `_root_.BEAlgebra LukasiewiczThree` via
`BCKAlgebra.toBEAlgebra`). -/
instance instBCKAlgebra : BCKAlgebra LukasiewiczThree where
  bckImp := impTable
  bckImp_trans x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_bckImp x := by cases x <;> rfl
  bckImp_one x := by cases x <;> rfl
  bckImp_antisymm {x y} := by cases x <;> cases y <;> decide
  le_iff_bckImp_eq_one _ _ := Iff.rfl

/-- Antisymmetric BE algebra (`ABEAlgebra`) structure on `LukasiewiczThree`, sharing
`BCKAlgebra.toBEAlgebra` definitionally so that no `_root_.BEAlgebra` diamond arises. -/
instance instABEAlgebra : ABEAlgebra LukasiewiczThree where
  toBEAlgebra := inferInstance
  imp_antisymm := BCKAlgebra.bckImp_antisymm

@[simp, grind =]
theorem bckImp_eq (x y : LukasiewiczThree) : BCKAlgebra.bckImp x y = impTable x y :=
  rfl

/-- Pointwise evaluation of `_root_.BEAlgebra.imp` on `LukasiewiczThree`. -/
theorem imp_eq (x y : LukasiewiczThree) : _root_.BEAlgebra.imp x y = impTable x y :=
  rfl

/-- `LukasiewiczThree` is join-commutative (`_root_.BEAlgebra.IsSupComm`), making it a commutative
BCK algebra. -/
theorem isSupComm : _root_.BEAlgebra.IsSupComm LukasiewiczThree := by
  rw [_root_.BEAlgebra.isSupComm_iff]
  intro x y
  rw [_root_.BEAlgebra.cup_def, _root_.BEAlgebra.cup_def]
  cases x <;> cases y <;> rfl

/-- `LukasiewiczThree` satisfies the implication-transitivity property. -/
theorem isImpTransitive : BEAlgebra.IsImpTransitive LukasiewiczThree :=
  BEAlgebra.isImpTransitive_iff_le_trans.2 fun _ _ _ ↦ BCKAlgebra.le_trans

/-- `LukasiewiczThree` is not implicative, witnessed by
$(\mathrm{half} \to 0) \to \mathrm{half} = 1 \neq \mathrm{half}$. -/
theorem not_isImplicative : ¬ BEAlgebra.IsImplicative LukasiewiczThree := by
  rw [BEAlgebra.isImplicative_iff]
  intro h
  have hh := h .half .zero
  rw [imp_eq, imp_eq] at hh
  exact absurd hh (by decide)

end LukasiewiczThree

end Papers.arxiv_2306_12427

end
