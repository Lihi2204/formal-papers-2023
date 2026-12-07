module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v2),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Swap Algebras of Type (I) and Type (II)

Formalization of abstract swap algebras, their Type (I) and Type (II) variants, their derived
equational laws, the Boolean algebra structure on the quotient of total elements, the embedding of
nontrivial Boolean algebras into swap algebras of both types, and the independence of Type (I) and
Type (II), following Iosif Petrakis, *Topologies of open complemented subsets*
(`arXiv:2312.17095v2`).

## Main declarations

- **Raw and complete swap algebra structures**:
  - `Papers.«arxiv-2312.17095».RawSwapAlgebra`: the exact printed axioms of a swap algebra on a
    Bishop set with an inequality $(A, =_A, \neq_A)$, together with `RawSwapAlgebra.IsTypeI`,
    `RawSwapAlgebra.IsTypeII`, and `RawSwapAlgebra.IsTotal`.
  - `Papers.«arxiv-2312.17095».rawSwapAlgebraNoTotal`,
    `Papers.«arxiv-2312.17095».exists_rawSwapAlgebra_typeI_typeII_no_total`: counterexample on
    `Bool × Bool` satisfying all printed axioms of `RawSwapAlgebra`, Type (I), and Type (II), yet
    having no total elements.
  - `Papers.«arxiv-2312.17095».SwapAlgebra`: `RawSwapAlgebra` extended with the identity axiom
    $0 \vee a =_A a$ (`zero_sup`), together with `SwapAlgebra.IsTypeI`, `SwapAlgebra.IsTypeII`,
    and `SwapAlgebra.IsTotal`.
- **Derived equational laws**:
  - De Morgan and dual lattice laws: `SwapAlgebra.compl_one`, `SwapAlgebra.inf_eq_compl_sup_compl`,
    `SwapAlgebra.compl_inf`, `SwapAlgebra.inf_idem`, `SwapAlgebra.inf_comm`,
    `SwapAlgebra.inf_assoc`, `SwapAlgebra.inf_sup_left`, `SwapAlgebra.sup_inf_right`,
    `SwapAlgebra.inf_sup_right`.
  - Identity and local zero/unit laws: `SwapAlgebra.sup_zero`, `SwapAlgebra.one_inf`,
    `SwapAlgebra.inf_one`, `SwapAlgebra.compl_oneOf`, `SwapAlgebra.compl_zeroOf`,
    `SwapAlgebra.oneOf_compl`, `SwapAlgebra.zeroOf_compl`, `SwapAlgebra.oneOf_zero`,
    `SwapAlgebra.oneOf_one`, `SwapAlgebra.zeroOf_zero`, `SwapAlgebra.zeroOf_one`,
    `SwapAlgebra.sup_zeroOf`, `SwapAlgebra.oneOf_inf`, `SwapAlgebra.inf_oneOf`.
  - Type (I) absorption and bound laws: `SwapAlgebra.sup_inf_self_of_isTypeI`,
    `SwapAlgebra.inf_sup_self_of_isTypeI`, `SwapAlgebra.one_sup_of_isTypeI`,
    `SwapAlgebra.zero_inf_of_isTypeI`.
  - Total-element closure and absorption laws (valid in every `SwapAlgebra`):
    `SwapAlgebra.isTotal_zero`, `SwapAlgebra.isTotal_one`, `SwapAlgebra.IsTotal.compl`,
    `SwapAlgebra.IsTotal.sup`, `SwapAlgebra.IsTotal.inf`,
    `SwapAlgebra.zeroOf_eq_zero_of_isTotal`, `SwapAlgebra.one_sup_of_isTotal`,
    `SwapAlgebra.zero_inf_of_isTotal`, `SwapAlgebra.sup_inf_self_of_isTotal`,
    `SwapAlgebra.inf_sup_self_of_isTotal`.
- **Boolean algebra of total elements**:
  - `Papers.«arxiv-2312.17095».TotalElem`, `Papers.«arxiv-2312.17095».totalElemSetoid`,
    `Papers.«arxiv-2312.17095».TotalQuot`,
    `Papers.«arxiv-2312.17095».instBooleanAlgebraTotalQuot`,
    `Papers.«arxiv-2312.17095».instNontrivialTotalQuot`.
- **Boolean algebras as swap algebras and Type (I) / Type (II) separation**:
  - `Papers.«arxiv-2312.17095».SwapAlgebra.ofBooleanAlgebra`,
    `Papers.«arxiv-2312.17095».SwapAlgebra.ofBooleanAlgebra_isTypeI`,
    `Papers.«arxiv-2312.17095».SwapAlgebra.ofBooleanAlgebra_isTypeII`,
    `Papers.«arxiv-2312.17095».totalQuotOfBooleanAlgebraOrderIso`.
  - `Papers.«arxiv-2312.17095».swapAlgebraTypeI`, `Papers.«arxiv-2312.17095».swapAlgebraTypeII`,
    `Papers.«arxiv-2312.17095».exists_typeI_not_typeII`,
    `Papers.«arxiv-2312.17095».exists_typeII_not_typeI`.

## Source correspondence

- `def: swapalgebra` (`main.tex`, lines 2268–2294):
  `RawSwapAlgebra`, `SwapAlgebra`, `IsTypeI`, `IsTypeII`, `IsTotal`.
- Remarks preceding `def: swapalgebra` (`main.tex`, lines 2261–2262) and `cor: clopswap`
  (`main.tex`, lines 3682–3688): every nontrivial Boolean algebra is a swap algebra of both types
  (`SwapAlgebra.ofBooleanAlgebra`, `totalQuotOfBooleanAlgebraOrderIso`), the total elements of any
  swap algebra form a nontrivial Boolean algebra (`TotalQuot`, `instBooleanAlgebraTotalQuot`,
  `instNontrivialTotalQuot`), and Type (I) and Type (II) are independent
  (`exists_typeI_not_typeII`, `exists_typeII_not_typeI`).

## Formalization notes

- In `def: swapalgebra` (`arXiv:2312.17095v2`, `main.tex` lines 2273–2282), the axiom label
  $(\mathrm{swapa}_5)$ appears twice ($0 \neq_A 1$ and $-0 =_A 1$), $(\mathrm{swapa}_6)$ is
  absent, and the join identity axiom $0 \vee a =_A a$ is omitted. Without $0 \vee a =_A a$, the
  printed axioms (`RawSwapAlgebra`), even combined with both Type (I) and Type (II), admit the
  model `rawSwapAlgebraNoTotal` on `Bool × Bool` having no total elements
  (`exists_rawSwapAlgebra_typeI_typeII_no_total`). Adding `zero_sup : 0 ∨ a =_A a` (`SwapAlgebra`)
  restores all equational properties and the Boolean algebra structure on total elements.
- In `main.tex` line 2261, the prose states that a Type (II) swap algebra does not in general
  satisfy $(\mathrm{swapa}_{\mathrm{II}})$ where $(\mathrm{swapa}_{\mathrm{I}})$ is intended;
  both non-implications are verified in `exists_typeI_not_typeII` and `exists_typeII_not_typeI`.
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

universe u v

/-! ### Raw swap algebras (exact printed axioms) -/

/-- The exact printed axioms of a swap algebra on a carrier `A` equipped with a Bishop-set
equivalence relation `setoid` ($=_A$) and an inequality relation `ineq` ($\neq_A$) satisfying
irreflexivity relative to $=_A$. -/
structure RawSwapAlgebra (A : Type u) where
  /-- The underlying equivalence relation $=_A$ on `A`. -/
  setoid : Setoid A
  /-- The inequality relation $\neq_A$ on `A`. -/
  ineq : A → A → Prop
  /-- Equivalent elements cannot be apart: $a =_A b \to \neg(a \neq_A b)$. -/
  irrefl_of_equiv : ∀ {a b : A}, setoid.r a b → ¬ ineq a b
  /-- The join operation $\vee$ on `A`. -/
  sup : A → A → A
  /-- The meet operation $\wedge$ on `A`. -/
  inf : A → A → A
  /-- The bottom constant $0 \in A$. -/
  zero : A
  /-- The top constant $1 \in A$. -/
  one : A
  /-- The complement operation $-$ on `A`. -/
  compl : A → A
  /-- The local zero operation $a \mapsto 0_a$. -/
  zeroOf : A → A
  /-- The local unit operation $a \mapsto 1_a$. -/
  oneOf : A → A
  /-- Congruence of $\vee$ with respect to $=_A$. -/
  sup_congr : ∀ {a₁ a₂ b₁ b₂ : A}, setoid.r a₁ a₂ → setoid.r b₁ b₂ →
    setoid.r (sup a₁ b₁) (sup a₂ b₂)
  /-- Congruence of $\wedge$ with respect to $=_A$. -/
  inf_congr : ∀ {a₁ a₂ b₁ b₂ : A}, setoid.r a₁ a₂ → setoid.r b₁ b₂ →
    setoid.r (inf a₁ b₁) (inf a₂ b₂)
  /-- Congruence of $-$ with respect to $=_A$. -/
  compl_congr : ∀ {a₁ a₂ : A}, setoid.r a₁ a₂ → setoid.r (compl a₁) (compl a₂)
  /-- Congruence of $0_{-}$ with respect to $=_A$. -/
  zeroOf_congr : ∀ {a₁ a₂ : A}, setoid.r a₁ a₂ → setoid.r (zeroOf a₁) (zeroOf a₂)
  /-- Congruence of $1_{-}$ with respect to $=_A$. -/
  oneOf_congr : ∀ {a₁ a₂ : A}, setoid.r a₁ a₂ → setoid.r (oneOf a₁) (oneOf a₂)
  /-- Idempotence of $\vee$: $a \vee a =_A a$. -/
  sup_idem : ∀ a : A, setoid.r (sup a a) a
  /-- Commutativity of $\vee$: $a \vee b =_A b \vee a$. -/
  sup_comm : ∀ a b : A, setoid.r (sup a b) (sup b a)
  /-- Associativity of $\vee$: $a \vee (b \vee c) =_A (a \vee b) \vee c$. -/
  sup_assoc : ∀ a b c : A, setoid.r (sup a (sup b c)) (sup (sup a b) c)
  /-- Left distributivity of $\vee$ over $\wedge$:
  $a \vee (b \wedge c) =_A (a \vee b) \wedge (a \vee c)$. -/
  sup_inf_left : ∀ a b c : A, setoid.r (sup a (inf b c)) (inf (sup a b) (sup a c))
  /-- Non-degeneracy: $0 \neq_A 1$. -/
  zero_ineq_one : ineq zero one
  /-- Complement of zero: $-0 =_A 1$. -/
  compl_zero : setoid.r (compl zero) one
  /-- Involution of complement: $-(-a) =_A a$. -/
  compl_compl : ∀ a : A, setoid.r (compl (compl a)) a
  /-- De Morgan law for $\vee$: $-(a \vee b) =_A (-a) \wedge (-b)$. -/
  compl_sup : ∀ a b : A, setoid.r (compl (sup a b)) (inf (compl a) (compl b))
  /-- Local unit axiom: $a \vee (-a) =_A 1_a$. -/
  sup_compl : ∀ a : A, setoid.r (sup a (compl a)) (oneOf a)
  /-- Local zero axiom: $a \wedge (-a) =_A 0_a$. -/
  inf_compl : ∀ a : A, setoid.r (inf a (compl a)) (zeroOf a)
  /-- Local zero identity: $0_a \vee a =_A a$. -/
  zeroOf_sup : ∀ a : A, setoid.r (sup (zeroOf a) a) a

namespace RawSwapAlgebra

variable {A : Type u} (S : RawSwapAlgebra A)

/-- A raw swap algebra is of Type (I) if $(a \vee b) \wedge a =_A a$ for all $a, b \in A$. -/
def IsTypeI : Prop :=
  ∀ a b : A, S.setoid.r (S.inf (S.sup a b) a) a

/-- A raw swap algebra is of Type (II) if $0_a \vee b =_A 1_a \wedge b$ for all $a, b \in A$. -/
def IsTypeII : Prop :=
  ∀ a b : A, S.setoid.r (S.sup (S.zeroOf a) b) (S.inf (S.oneOf a) b)

/-- An element $a \in A$ of a raw swap algebra is total if $1_a =_A 1$. -/
def IsTotal (a : A) : Prop :=
  S.setoid.r (S.oneOf a) S.one

@[simp, grind =]
theorem isTypeI_iff : S.IsTypeI ↔ ∀ a b : A, S.setoid.r (S.inf (S.sup a b) a) a :=
  Iff.rfl

@[simp, grind =]
theorem isTypeII_iff :
    S.IsTypeII ↔ ∀ a b : A, S.setoid.r (S.sup (S.zeroOf a) b) (S.inf (S.oneOf a) b) :=
  Iff.rfl

@[simp, grind =]
theorem isTotal_iff (a : A) : S.IsTotal a ↔ S.setoid.r (S.oneOf a) S.one :=
  Iff.rfl

end RawSwapAlgebra

/-- Counterexample on `Bool × Bool` showing that the printed axioms of `RawSwapAlgebra`, even
together with both Type (I) and Type (II), do not guarantee any total elements: standard
coordinatewise Boolean operations with swapped constants `0 := (true, false)` and
`1 := (false, true)` satisfy every axiom of `RawSwapAlgebra`, `IsTypeI`, and `IsTypeII`, while
`oneOf a = (true, true) ≠ one` for every `a`. -/
def rawSwapAlgebraNoTotal : RawSwapAlgebra (Bool × Bool) where
  setoid := ⟨Eq, eq_equivalence⟩
  ineq := Ne
  irrefl_of_equiv h hne := hne h
  sup a b := (a.1 || b.1, a.2 || b.2)
  inf a b := (a.1 && b.1, a.2 && b.2)
  zero := (true, false)
  one := (false, true)
  compl a := (!a.1, !a.2)
  zeroOf _ := (false, false)
  oneOf _ := (true, true)
  sup_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  inf_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  compl_congr h := by subst h; rfl
  zeroOf_congr _ := rfl
  oneOf_congr _ := rfl
  sup_idem := by rintro ⟨a₁, a₂⟩; cases a₁ <;> cases a₂ <;> rfl
  sup_comm := by rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  sup_assoc := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    exact Prod.ext (Bool.or_assoc a₁ b₁ c₁).symm (Bool.or_assoc a₂ b₂ c₂).symm
  sup_inf_left := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> rfl
  zero_ineq_one := by decide
  compl_zero := rfl
  compl_compl := by rintro ⟨a₁, a₂⟩; cases a₁ <;> cases a₂ <;> rfl
  compl_sup := by rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  sup_compl := by rintro ⟨a₁, a₂⟩; cases a₁ <;> cases a₂ <;> rfl
  inf_compl := by rintro ⟨a₁, a₂⟩; cases a₁ <;> cases a₂ <;> rfl
  zeroOf_sup := by rintro ⟨a₁, a₂⟩; cases a₁ <;> cases a₂ <;> rfl

/-- `rawSwapAlgebraNoTotal` satisfies the Type (I) axiom. -/
theorem rawSwapAlgebraNoTotal_isTypeI : rawSwapAlgebraNoTotal.IsTypeI := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

/-- `rawSwapAlgebraNoTotal` satisfies the Type (II) axiom. -/
theorem rawSwapAlgebraNoTotal_isTypeII : rawSwapAlgebraNoTotal.IsTypeII := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> rfl

/-- No element of `rawSwapAlgebraNoTotal` is total. -/
theorem rawSwapAlgebraNoTotal_not_isTotal (a : Bool × Bool) :
    ¬ rawSwapAlgebraNoTotal.IsTotal a := by
  intro h
  exact Bool.noConfusion (congrArg Prod.fst h)

/-- Without the join identity axiom $0 \vee a =_A a$, there exists a `RawSwapAlgebra` on
`Bool × Bool` satisfying both Type (I) and Type (II) with no total elements. -/
theorem exists_rawSwapAlgebra_typeI_typeII_no_total :
    ∃ S : RawSwapAlgebra (Bool × Bool), S.IsTypeI ∧ S.IsTypeII ∧ ∀ a, ¬ S.IsTotal a :=
  ⟨rawSwapAlgebraNoTotal, rawSwapAlgebraNoTotal_isTypeI, rawSwapAlgebraNoTotal_isTypeII,
    rawSwapAlgebraNoTotal_not_isTotal⟩

/-! ### Swap algebras (with the identity axiom `0 ∨ a =_A a`) -/

/-- A swap algebra on a carrier `A`: a `RawSwapAlgebra` additionally satisfying the join identity
axiom $0 \vee a =_A a$. -/
structure SwapAlgebra (A : Type u) extends RawSwapAlgebra A where
  /-- Left identity of $0$ for $\vee$: $0 \vee a =_A a$. -/
  zero_sup : ∀ a : A, setoid.r (sup zero a) a

namespace SwapAlgebra

variable {A : Type u}

/-- A swap algebra is of Type (I) if $(a \vee b) \wedge a =_A a$ for all $a, b \in A$. -/
def IsTypeI (S : SwapAlgebra A) : Prop :=
  S.toRawSwapAlgebra.IsTypeI

/-- A swap algebra is of Type (II) if $0_a \vee b =_A 1_a \wedge b$ for all $a, b \in A$. -/
def IsTypeII (S : SwapAlgebra A) : Prop :=
  S.toRawSwapAlgebra.IsTypeII

/-- An element $a \in A$ of a swap algebra is total if $1_a =_A 1$. -/
def IsTotal (S : SwapAlgebra A) (a : A) : Prop :=
  S.toRawSwapAlgebra.IsTotal a

@[simp, grind =]
theorem isTypeI_iff (S : SwapAlgebra A) :
    S.IsTypeI ↔ ∀ a b : A, S.setoid.r (S.inf (S.sup a b) a) a :=
  Iff.rfl

@[simp, grind =]
theorem isTypeII_iff (S : SwapAlgebra A) :
    S.IsTypeII ↔ ∀ a b : A, S.setoid.r (S.sup (S.zeroOf a) b) (S.inf (S.oneOf a) b) :=
  Iff.rfl

@[simp, grind =]
theorem isTotal_iff (S : SwapAlgebra A) (a : A) :
    S.IsTotal a ↔ S.setoid.r (S.oneOf a) S.one :=
  Iff.rfl

/-! ### Derived algebraic laws -/

section DerivedLaws

variable (S : SwapAlgebra A)

/-- The constants $0$ and $1$ are not equivalent under $=_A$. -/
theorem not_zero_equiv_one : ¬ S.setoid.r S.zero S.one :=
  fun h ↦ S.irrefl_of_equiv h S.zero_ineq_one

/-- Complement of the unit constant: $-1 =_A 0$. -/
theorem compl_one : S.setoid.r (S.compl S.one) S.zero :=
  S.setoid.trans (S.compl_congr (S.setoid.symm S.compl_zero)) (S.compl_compl S.zero)

/-- Expressing meet in terms of join and complement: $a \wedge b =_A -((-a) \vee (-b))$. -/
theorem inf_eq_compl_sup_compl (a b : A) :
    S.setoid.r (S.inf a b) (S.compl (S.sup (S.compl a) (S.compl b))) := by
  refine S.setoid.symm ?_
  exact S.setoid.trans (S.compl_sup (S.compl a) (S.compl b))
    (S.inf_congr (S.compl_compl a) (S.compl_compl b))

/-- Dual De Morgan law for meet: $-(a \wedge b) =_A (-a) \vee (-b)$. -/
theorem compl_inf (a b : A) :
    S.setoid.r (S.compl (S.inf a b)) (S.sup (S.compl a) (S.compl b)) :=
  S.setoid.trans (S.compl_congr (S.inf_eq_compl_sup_compl a b))
    (S.compl_compl (S.sup (S.compl a) (S.compl b)))

/-- Idempotence of meet: $a \wedge a =_A a$. -/
theorem inf_idem (a : A) : S.setoid.r (S.inf a a) a :=
  S.setoid.trans (S.inf_eq_compl_sup_compl a a)
    (S.setoid.trans (S.compl_congr (S.sup_idem (S.compl a))) (S.compl_compl a))

/-- Commutativity of meet: $a \wedge b =_A b \wedge a$. -/
theorem inf_comm (a b : A) : S.setoid.r (S.inf a b) (S.inf b a) :=
  S.setoid.trans (S.inf_eq_compl_sup_compl a b)
    (S.setoid.trans (S.compl_congr (S.sup_comm (S.compl a) (S.compl b)))
      (S.setoid.symm (S.inf_eq_compl_sup_compl b a)))

/-- Associativity of meet: $a \wedge (b \wedge c) =_A (a \wedge b) \wedge c$. -/
theorem inf_assoc (a b c : A) :
    S.setoid.r (S.inf a (S.inf b c)) (S.inf (S.inf a b) c) :=
  S.setoid.trans (S.inf_eq_compl_sup_compl a (S.inf b c)) <|
    S.setoid.trans (S.compl_congr (S.sup_congr (S.setoid.refl _) (S.compl_inf b c))) <|
      S.setoid.trans (S.compl_congr (S.sup_assoc (S.compl a) (S.compl b) (S.compl c))) <|
        S.setoid.trans
          (S.compl_congr (S.sup_congr (S.setoid.symm (S.compl_inf a b)) (S.setoid.refl _)))
          (S.setoid.symm (S.inf_eq_compl_sup_compl (S.inf a b) c))

/-- Left distributivity of meet over join:
$a \wedge (b \vee c) =_A (a \wedge b) \vee (a \wedge c)$. -/
theorem inf_sup_left (a b c : A) :
    S.setoid.r (S.inf a (S.sup b c)) (S.sup (S.inf a b) (S.inf a c)) :=
  S.setoid.trans (S.inf_eq_compl_sup_compl a (S.sup b c)) <|
    S.setoid.trans (S.compl_congr (S.sup_congr (S.setoid.refl _) (S.compl_sup b c))) <|
      S.setoid.trans (S.compl_congr (S.sup_inf_left (S.compl a) (S.compl b) (S.compl c))) <|
        S.setoid.trans
          (S.compl_inf (S.sup (S.compl a) (S.compl b)) (S.sup (S.compl a) (S.compl c)))
          (S.sup_congr (S.setoid.symm (S.inf_eq_compl_sup_compl a b))
            (S.setoid.symm (S.inf_eq_compl_sup_compl a c)))

/-- Right distributivity of join over meet:
$(a \wedge b) \vee c =_A (a \vee c) \wedge (b \vee c)$. -/
theorem sup_inf_right (a b c : A) :
    S.setoid.r (S.sup (S.inf a b) c) (S.inf (S.sup a c) (S.sup b c)) :=
  S.setoid.trans (S.sup_comm (S.inf a b) c)
    (S.setoid.trans (S.sup_inf_left c a b)
      (S.inf_congr (S.sup_comm c a) (S.sup_comm c b)))

/-- Right distributivity of meet over join:
$(a \vee b) \wedge c =_A (a \wedge c) \vee (b \wedge c)$. -/
theorem inf_sup_right (a b c : A) :
    S.setoid.r (S.inf (S.sup a b) c) (S.sup (S.inf a c) (S.inf b c)) :=
  S.setoid.trans (S.inf_comm (S.sup a b) c)
    (S.setoid.trans (S.inf_sup_left c a b)
      (S.sup_congr (S.inf_comm c a) (S.inf_comm c b)))

/-- Right identity of $0$ for join: $a \vee 0 =_A a$. -/
theorem sup_zero (a : A) : S.setoid.r (S.sup a S.zero) a :=
  S.setoid.trans (S.sup_comm a S.zero) (S.zero_sup a)

/-- Left identity of $1$ for meet: $1 \wedge a =_A a$. -/
theorem one_inf (a : A) : S.setoid.r (S.inf S.one a) a :=
  S.setoid.trans (S.inf_eq_compl_sup_compl S.one a)
    (S.setoid.trans
      (S.compl_congr
        (S.setoid.trans (S.sup_congr S.compl_one (S.setoid.refl _)) (S.zero_sup (S.compl a))))
      (S.compl_compl a))

/-- Right identity of $1$ for meet: $a \wedge 1 =_A a$. -/
theorem inf_one (a : A) : S.setoid.r (S.inf a S.one) a :=
  S.setoid.trans (S.inf_comm a S.one) (S.one_inf a)

/-- Complement of the local unit: $-(1_a) =_A 0_a$. -/
theorem compl_oneOf (a : A) : S.setoid.r (S.compl (S.oneOf a)) (S.zeroOf a) :=
  S.setoid.trans (S.compl_congr (S.setoid.symm (S.sup_compl a)))
    (S.setoid.trans (S.compl_sup a (S.compl a))
      (S.setoid.trans (S.inf_congr (S.setoid.refl _) (S.compl_compl a))
        (S.setoid.trans (S.inf_comm (S.compl a) a) (S.inf_compl a))))

/-- Complement of the local zero: $-(0_a) =_A 1_a$. -/
theorem compl_zeroOf (a : A) : S.setoid.r (S.compl (S.zeroOf a)) (S.oneOf a) :=
  S.setoid.trans (S.compl_congr (S.setoid.symm (S.compl_oneOf a))) (S.compl_compl (S.oneOf a))

/-- Local unit of a complement: $1_{-a} =_A 1_a$. -/
theorem oneOf_compl (a : A) : S.setoid.r (S.oneOf (S.compl a)) (S.oneOf a) :=
  S.setoid.trans (S.setoid.symm (S.sup_compl (S.compl a)))
    (S.setoid.trans (S.sup_congr (S.setoid.refl _) (S.compl_compl a))
      (S.setoid.trans (S.sup_comm (S.compl a) a) (S.sup_compl a)))

/-- Local zero of a complement: $0_{-a} =_A 0_a$. -/
theorem zeroOf_compl (a : A) : S.setoid.r (S.zeroOf (S.compl a)) (S.zeroOf a) :=
  S.setoid.trans (S.setoid.symm (S.inf_compl (S.compl a)))
    (S.setoid.trans (S.inf_congr (S.setoid.refl _) (S.compl_compl a))
      (S.setoid.trans (S.inf_comm (S.compl a) a) (S.inf_compl a)))

/-- Local unit of zero: $1_0 =_A 1$. -/
theorem oneOf_zero : S.setoid.r (S.oneOf S.zero) S.one :=
  S.setoid.trans (S.setoid.symm (S.sup_compl S.zero))
    (S.setoid.trans (S.sup_congr (S.setoid.refl _) S.compl_zero) (S.zero_sup S.one))

/-- Local unit of one: $1_1 =_A 1$. -/
theorem oneOf_one : S.setoid.r (S.oneOf S.one) S.one :=
  S.setoid.trans (S.oneOf_congr (S.setoid.symm S.compl_zero))
    (S.setoid.trans (S.oneOf_compl S.zero) S.oneOf_zero)

/-- Local zero of zero: $0_0 =_A 0$. -/
theorem zeroOf_zero : S.setoid.r (S.zeroOf S.zero) S.zero :=
  S.setoid.trans (S.setoid.symm (S.compl_oneOf S.zero))
    (S.setoid.trans (S.compl_congr S.oneOf_zero) S.compl_one)

/-- Local zero of one: $0_1 =_A 0$. -/
theorem zeroOf_one : S.setoid.r (S.zeroOf S.one) S.zero :=
  S.setoid.trans (S.setoid.symm (S.compl_oneOf S.one))
    (S.setoid.trans (S.compl_congr S.oneOf_one) S.compl_one)

/-- Right local zero identity: $a \vee 0_a =_A a$. -/
theorem sup_zeroOf (a : A) : S.setoid.r (S.sup a (S.zeroOf a)) a :=
  S.setoid.trans (S.sup_comm a (S.zeroOf a)) (S.zeroOf_sup a)

/-- Left local unit identity: $1_a \wedge a =_A a$. -/
theorem oneOf_inf (a : A) : S.setoid.r (S.inf (S.oneOf a) a) a := by
  have h1 : S.setoid.r (S.sup (S.compl (S.oneOf a)) (S.compl a)) (S.compl a) :=
    S.setoid.trans
      (S.sup_congr (S.setoid.trans (S.compl_oneOf a) (S.setoid.symm (S.zeroOf_compl a)))
        (S.setoid.refl _))
      (S.zeroOf_sup (S.compl a))
  exact S.setoid.trans (S.inf_eq_compl_sup_compl (S.oneOf a) a)
    (S.setoid.trans (S.compl_congr h1) (S.compl_compl a))

/-- Right local unit identity: $a \wedge 1_a =_A a$. -/
theorem inf_oneOf (a : A) : S.setoid.r (S.inf a (S.oneOf a)) a :=
  S.setoid.trans (S.inf_comm a (S.oneOf a)) (S.oneOf_inf a)

end DerivedLaws

/-! ### Type (I) laws -/

section TypeILaws

variable {S : SwapAlgebra A}

/-- Meet-join absorption in a Type (I) swap algebra: $(a \vee b) \wedge a =_A a$. -/
theorem sup_inf_self_of_isTypeI (hI : S.IsTypeI) (a b : A) :
    S.setoid.r (S.inf (S.sup a b) a) a :=
  hI a b

/-- Dual join-meet absorption in a Type (I) swap algebra: $(a \wedge b) \vee a =_A a$. -/
theorem inf_sup_self_of_isTypeI (hI : S.IsTypeI) (a b : A) :
    S.setoid.r (S.sup (S.inf a b) a) a := by
  have h1 : S.setoid.r (S.compl (S.sup (S.inf a b) a))
      (S.inf (S.sup (S.compl a) (S.compl b)) (S.compl a)) :=
    S.setoid.trans (S.compl_sup (S.inf a b) a)
      (S.inf_congr (S.compl_inf a b) (S.setoid.refl _))
  have h2 : S.setoid.r (S.compl (S.sup (S.inf a b) a)) (S.compl a) :=
    S.setoid.trans h1 (hI (S.compl a) (S.compl b))
  exact S.setoid.trans (S.setoid.symm (S.compl_compl (S.sup (S.inf a b) a)))
    (S.setoid.trans (S.compl_congr h2) (S.compl_compl a))

/-- Top absorption in a Type (I) swap algebra: $1 \vee a =_A 1$. -/
theorem one_sup_of_isTypeI (hI : S.IsTypeI) (a : A) :
    S.setoid.r (S.sup S.one a) S.one :=
  S.setoid.trans (S.setoid.symm (S.inf_one (S.sup S.one a))) (hI S.one a)

/-- Bottom absorption in a Type (I) swap algebra: $0 \wedge a =_A 0$. -/
theorem zero_inf_of_isTypeI (hI : S.IsTypeI) (a : A) :
    S.setoid.r (S.inf S.zero a) S.zero :=
  S.setoid.trans (S.setoid.symm (S.sup_zero (S.inf S.zero a)))
    (S.inf_sup_self_of_isTypeI hI S.zero a)

end TypeILaws

/-! ### Total-element laws and closure -/

section TotalLaws

variable {S : SwapAlgebra A}

/-- Totality is preserved under $=_A$. -/
theorem IsTotal.of_equiv {a b : A} (ha : S.IsTotal a) (hab : S.setoid.r a b) : S.IsTotal b :=
  S.setoid.trans (S.oneOf_congr (S.setoid.symm hab)) ha

/-- Totality is invariant under $=_A$. -/
theorem isTotal_congr {a b : A} (hab : S.setoid.r a b) : S.IsTotal a ↔ S.IsTotal b :=
  ⟨fun ha ↦ ha.of_equiv hab, fun hb ↦ hb.of_equiv (S.setoid.symm hab)⟩

/-- The zero constant $0$ is total in every swap algebra. -/
theorem isTotal_zero (S : SwapAlgebra A) : S.IsTotal S.zero :=
  S.oneOf_zero

/-- The unit constant $1$ is total in every swap algebra. -/
theorem isTotal_one (S : SwapAlgebra A) : S.IsTotal S.one :=
  S.oneOf_one

/-- Total elements are closed under complementation in every swap algebra. -/
theorem IsTotal.compl {a : A} (ha : S.IsTotal a) : S.IsTotal (S.compl a) :=
  S.setoid.trans (S.oneOf_compl a) ha

/-- For any total element $a$, its local zero equals $0$: $0_a =_A 0$. -/
theorem zeroOf_eq_zero_of_isTotal {a : A} (ha : S.IsTotal a) :
    S.setoid.r (S.zeroOf a) S.zero :=
  S.setoid.trans (S.setoid.symm (S.compl_oneOf a))
    (S.setoid.trans (S.compl_congr ha) S.compl_one)

/-- Top absorption for any total element $b$: $1 \vee b =_A 1$. -/
theorem one_sup_of_isTotal {b : A} (hb : S.IsTotal b) :
    S.setoid.r (S.sup S.one b) S.one :=
  S.setoid.trans
    (S.sup_congr (S.setoid.trans (S.setoid.symm hb) (S.setoid.symm (S.sup_compl b)))
      (S.setoid.refl _)) <|
    S.setoid.trans (S.setoid.symm (S.sup_assoc b (S.compl b) b)) <|
      S.setoid.trans (S.sup_congr (S.setoid.refl _) (S.sup_comm (S.compl b) b)) <|
        S.setoid.trans (S.sup_assoc b b (S.compl b)) <|
          S.setoid.trans (S.sup_congr (S.sup_idem b) (S.setoid.refl _))
            (S.setoid.trans (S.sup_compl b) hb)

/-- Bottom absorption for any total element $b$: $0 \wedge b =_A 0$. -/
theorem zero_inf_of_isTotal {b : A} (hb : S.IsTotal b) :
    S.setoid.r (S.inf S.zero b) S.zero :=
  S.setoid.trans (S.inf_eq_compl_sup_compl S.zero b) <|
    S.setoid.trans
      (S.compl_congr
        (S.setoid.trans (S.sup_congr S.compl_zero (S.setoid.refl _))
          (S.one_sup_of_isTotal hb.compl)))
      S.compl_one

/-- Meet-join absorption when the joined element $b$ is total: $(a \vee b) \wedge a =_A a$. -/
theorem sup_inf_self_of_isTotal (a : A) {b : A} (hb : S.IsTotal b) :
    S.setoid.r (S.inf (S.sup a b) a) a :=
  S.setoid.trans (S.inf_congr (S.setoid.refl _) (S.setoid.symm (S.sup_zero a))) <|
    S.setoid.trans (S.setoid.symm (S.sup_inf_left a b S.zero)) <|
      S.setoid.trans
        (S.sup_congr (S.setoid.refl _)
          (S.setoid.trans (S.inf_comm b S.zero) (S.zero_inf_of_isTotal hb)))
        (S.sup_zero a)

/-- Join-meet absorption when the met element $b$ is total: $(a \wedge b) \vee a =_A a$. -/
theorem inf_sup_self_of_isTotal (a : A) {b : A} (hb : S.IsTotal b) :
    S.setoid.r (S.sup (S.inf a b) a) a :=
  S.setoid.trans (S.sup_congr (S.setoid.refl _) (S.setoid.symm (S.inf_one a))) <|
    S.setoid.trans (S.setoid.symm (S.inf_sup_left a b S.one)) <|
      S.setoid.trans
        (S.inf_congr (S.setoid.refl _)
          (S.setoid.trans (S.sup_comm b S.one) (S.one_sup_of_isTotal hb)))
        (S.inf_one a)

/-- Total elements are closed under join in every swap algebra. -/
theorem IsTotal.sup {a b : A} (ha : S.IsTotal a) (hb : S.IsTotal b) : S.IsTotal (S.sup a b) := by
  have hf1 : S.setoid.r (S.sup (S.sup a b) (S.compl a)) S.one :=
    S.setoid.trans (S.sup_congr (S.sup_comm a b) (S.setoid.refl _)) <|
      S.setoid.trans (S.setoid.symm (S.sup_assoc b a (S.compl a))) <|
        S.setoid.trans (S.sup_congr (S.setoid.refl _) (S.setoid.trans (S.sup_compl a) ha))
          (S.setoid.trans (S.sup_comm b S.one) (S.one_sup_of_isTotal hb))
  have hf2 : S.setoid.r (S.sup (S.sup a b) (S.compl b)) S.one :=
    S.setoid.trans (S.setoid.symm (S.sup_assoc a b (S.compl b))) <|
      S.setoid.trans (S.sup_congr (S.setoid.refl _) (S.setoid.trans (S.sup_compl b) hb))
        (S.setoid.trans (S.sup_comm a S.one) (S.one_sup_of_isTotal ha))
  exact S.setoid.trans (S.setoid.symm (S.sup_compl (S.sup a b))) <|
    S.setoid.trans (S.sup_congr (S.setoid.refl _) (S.compl_sup a b)) <|
      S.setoid.trans (S.sup_inf_left (S.sup a b) (S.compl a) (S.compl b)) <|
        S.setoid.trans (S.inf_congr hf1 hf2) (S.inf_idem S.one)

/-- Total elements are closed under meet in every swap algebra. -/
theorem IsTotal.inf {a b : A} (ha : S.IsTotal a) (hb : S.IsTotal b) : S.IsTotal (S.inf a b) :=
  (ha.compl.sup hb.compl).compl.of_equiv (S.setoid.symm (S.inf_eq_compl_sup_compl a b))

end TotalLaws

end SwapAlgebra

/-! ### Boolean algebra of total elements -/

section TotalQuot

variable {A : Type u}

/-- The subtype of total elements of a swap algebra `S`. -/
def TotalElem (S : SwapAlgebra A) : Type u :=
  {a : A // S.IsTotal a}

/-- The equivalence relation on `TotalElem S` inherited from `S.setoid`. -/
def totalElemSetoid (S : SwapAlgebra A) : Setoid (TotalElem S) where
  r x y := S.setoid.r x.1 y.1
  iseqv := ⟨fun x ↦ S.setoid.refl x.1, fun h ↦ S.setoid.symm h, fun h₁ h₂ ↦ S.setoid.trans h₁ h₂⟩

@[simp, grind =]
theorem totalElemSetoid_r (S : SwapAlgebra A) (x y : TotalElem S) :
    (totalElemSetoid S).r x y ↔ S.setoid.r x.1 y.1 :=
  Iff.rfl

/-- The quotient of total elements of a swap algebra `S` modulo its Bishop-set equality $=_A$. -/
def TotalQuot (S : SwapAlgebra A) : Type u :=
  Quotient (totalElemSetoid S)

namespace TotalQuot

/-- Canonical quotient constructor from a total element of `S`. -/
def mk (S : SwapAlgebra A) (a : A) (ha : S.IsTotal a) : TotalQuot S :=
  Quotient.mk (totalElemSetoid S) ⟨a, ha⟩

/-- Definitional unfolding of `TotalQuot.mk`. -/
theorem mk_def (S : SwapAlgebra A) (a : A) (ha : S.IsTotal a) :
    mk S a ha = Quotient.mk (totalElemSetoid S) ⟨a, ha⟩ :=
  rfl

@[simp, grind =]
theorem mk_eq_mk_iff {S : SwapAlgebra A} {a b : A} (ha : S.IsTotal a) (hb : S.IsTotal b) :
    mk S a ha = mk S b hb ↔ S.setoid.r a b :=
  Quotient.eq (r := totalElemSetoid S)

/-- Induction principle for `TotalQuot S`. -/
theorem ind {S : SwapAlgebra A} {motive : TotalQuot S → Prop}
    (h : ∀ (a : A) (ha : S.IsTotal a), motive (mk S a ha)) (q : TotalQuot S) : motive q :=
  Quotient.ind (fun x ↦ h x.1 x.2) q

/-- Lift a well-defined function on total elements of `S` to `TotalQuot S`. -/
def lift {S : SwapAlgebra A} {β : Sort v} (f : ∀ a : A, S.IsTotal a → β)
    (hf : ∀ a b ha hb, S.setoid.r a b → f a ha = f b hb) : TotalQuot S → β :=
  Quotient.lift (fun x : TotalElem S ↦ f x.1 x.2) (fun x y h ↦ hf x.1 y.1 x.2 y.2 h)

@[simp, grind =]
theorem lift_mk {S : SwapAlgebra A} {β : Sort v} (f : ∀ a : A, S.IsTotal a → β)
    (hf : ∀ a b ha hb, S.setoid.r a b → f a ha = f b hb) (a : A) (ha : S.IsTotal a) :
    lift f hf (mk S a ha) = f a ha :=
  rfl

end TotalQuot

/-- The total elements of any swap algebra `S` (modulo $=_A$) form a Boolean algebra. -/
instance instBooleanAlgebraTotalQuot (S : SwapAlgebra A) : BooleanAlgebra (TotalQuot S) where
  sup := Quotient.lift₂
    (fun x y : TotalElem S ↦ TotalQuot.mk S (S.sup x.1 y.1) (x.2.sup y.2))
    (fun _ _ _ _ h₁ h₂ ↦ (TotalQuot.mk_eq_mk_iff _ _).mpr (S.sup_congr h₁ h₂))
  inf := Quotient.lift₂
    (fun x y : TotalElem S ↦ TotalQuot.mk S (S.inf x.1 y.1) (x.2.inf y.2))
    (fun _ _ _ _ h₁ h₂ ↦ (TotalQuot.mk_eq_mk_iff _ _).mpr (S.inf_congr h₁ h₂))
  bot := TotalQuot.mk S S.zero S.isTotal_zero
  top := TotalQuot.mk S S.one S.isTotal_one
  compl := Quotient.lift
    (fun x : TotalElem S ↦ TotalQuot.mk S (S.compl x.1) x.2.compl)
    (fun _ _ h ↦ (TotalQuot.mk_eq_mk_iff _ _).mpr (S.compl_congr h))
  le x y := Quotient.lift₂
    (fun u v : TotalElem S ↦ TotalQuot.mk S (S.sup u.1 v.1) (u.2.sup v.2))
    (fun _ _ _ _ h₁ h₂ ↦ (TotalQuot.mk_eq_mk_iff _ _).mpr (S.sup_congr h₁ h₂)) x y = y
  le_refl := Quotient.ind fun x ↦ (TotalQuot.mk_eq_mk_iff _ _).mpr (S.sup_idem x.1)
  le_trans x y z := Quotient.inductionOn₃ x y z fun a b c hab hbc ↦ by
    have h₁ : S.setoid.r (S.sup a.1 b.1) b.1 := (TotalQuot.mk_eq_mk_iff _ _).mp hab
    have h₂ : S.setoid.r (S.sup b.1 c.1) c.1 := (TotalQuot.mk_eq_mk_iff _ _).mp hbc
    exact (TotalQuot.mk_eq_mk_iff (a.2.sup c.2) c.2).mpr <|
      S.setoid.trans (S.sup_congr (S.setoid.refl a.1) (S.setoid.symm h₂))
        (S.setoid.trans (S.sup_assoc a.1 b.1 c.1)
          (S.setoid.trans (S.sup_congr h₁ (S.setoid.refl c.1)) h₂))
  le_antisymm := Quotient.ind₂ fun a b hab hba ↦
    (TotalQuot.mk_eq_mk_iff a.2 b.2).mpr <|
      S.setoid.trans (S.setoid.symm ((TotalQuot.mk_eq_mk_iff _ _).mp hba))
        (S.setoid.trans (S.sup_comm b.1 a.1) ((TotalQuot.mk_eq_mk_iff _ _).mp hab))
  le_sup_left := Quotient.ind₂ fun a b ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_assoc a.1 a.1 b.1) (S.sup_congr (S.sup_idem a.1) (S.setoid.refl b.1))
  le_sup_right := Quotient.ind₂ fun a b ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_congr (S.setoid.refl b.1) (S.sup_comm a.1 b.1))
        (S.setoid.trans (S.sup_assoc b.1 b.1 a.1)
          (S.setoid.trans (S.sup_congr (S.sup_idem b.1) (S.setoid.refl a.1)) (S.sup_comm b.1 a.1)))
  sup_le x y z := Quotient.inductionOn₃ x y z fun a b c hac hbc ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.setoid.symm (S.sup_assoc a.1 b.1 c.1))
        (S.setoid.trans (S.sup_congr (S.setoid.refl a.1) ((TotalQuot.mk_eq_mk_iff _ _).mp hbc))
          ((TotalQuot.mk_eq_mk_iff _ _).mp hac))
  inf_le_left := Quotient.ind₂ fun a b ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr (S.inf_sup_self_of_isTotal a.1 b.2)
  inf_le_right := Quotient.ind₂ fun a b ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_congr (S.inf_comm a.1 b.1) (S.setoid.refl b.1))
        (S.inf_sup_self_of_isTotal b.1 a.2)
  le_inf x y z := Quotient.inductionOn₃ x y z fun a b c hab hac ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_inf_left a.1 b.1 c.1)
        (S.inf_congr ((TotalQuot.mk_eq_mk_iff _ _).mp hab) ((TotalQuot.mk_eq_mk_iff _ _).mp hac))
  le_sup_inf x y z := Quotient.inductionOn₃ x y z fun a b c ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_congr (S.setoid.symm (S.sup_inf_left a.1 b.1 c.1)) (S.setoid.refl _))
        (S.sup_idem (S.sup a.1 (S.inf b.1 c.1)))
  le_top := Quotient.ind fun a ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_comm a.1 S.one) (S.one_sup_of_isTotal a.2)
  bot_le := Quotient.ind fun a ↦ (TotalQuot.mk_eq_mk_iff _ _).mpr (S.zero_sup a.1)
  inf_compl_le_bot := Quotient.ind fun a ↦
    (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_zero (S.inf a.1 (S.compl a.1)))
        (S.setoid.trans (S.inf_compl a.1) (S.zeroOf_eq_zero_of_isTotal a.2))
  top_le_sup_compl := Quotient.ind fun a ↦ by
    have h1 : S.setoid.r (S.sup a.1 (S.compl a.1)) S.one := S.setoid.trans (S.sup_compl a.1) a.2
    exact (TotalQuot.mk_eq_mk_iff _ _).mpr <|
      S.setoid.trans (S.sup_congr (S.setoid.refl S.one) h1)
        (S.setoid.trans (S.sup_idem S.one) (S.setoid.symm h1))
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- The Boolean algebra `TotalQuot S` is nontrivial since $0 \neq_A 1$ precludes $0 =_A 1$. -/
instance instNontrivialTotalQuot (S : SwapAlgebra A) : Nontrivial (TotalQuot S) :=
  ⟨⊥, ⊤, fun h ↦ S.not_zero_equiv_one ((TotalQuot.mk_eq_mk_iff _ _).mp h)⟩

namespace TotalQuot

/-- Definitional characterization of `⊥` in `TotalQuot S`. -/
theorem bot_eq_mk (S : SwapAlgebra A) : (⊥ : TotalQuot S) = mk S S.zero S.isTotal_zero :=
  rfl

/-- Definitional characterization of `⊤` in `TotalQuot S`. -/
theorem top_eq_mk (S : SwapAlgebra A) : (⊤ : TotalQuot S) = mk S S.one S.isTotal_one :=
  rfl

@[simp, grind =]
theorem mk_zero (S : SwapAlgebra A) : mk S S.zero S.isTotal_zero = ⊥ :=
  rfl

@[simp, grind =]
theorem mk_one (S : SwapAlgebra A) : mk S S.one S.isTotal_one = ⊤ :=
  rfl

@[simp, grind =]
theorem mk_sup_mk {S : SwapAlgebra A} {a b : A} (ha : S.IsTotal a) (hb : S.IsTotal b) :
    mk S a ha ⊔ mk S b hb = mk S (S.sup a b) (ha.sup hb) :=
  rfl

@[simp, grind =]
theorem mk_inf_mk {S : SwapAlgebra A} {a b : A} (ha : S.IsTotal a) (hb : S.IsTotal b) :
    mk S a ha ⊓ mk S b hb = mk S (S.inf a b) (ha.inf hb) :=
  rfl

@[simp, grind =]
theorem compl_mk {S : SwapAlgebra A} {a : A} (ha : S.IsTotal a) :
    (mk S a ha)ᶜ = mk S (S.compl a) ha.compl :=
  rfl

@[simp, grind =]
theorem mk_le_mk_iff {S : SwapAlgebra A} {a b : A} (ha : S.IsTotal a) (hb : S.IsTotal b) :
    mk S a ha ≤ mk S b hb ↔ S.setoid.r (S.sup a b) b :=
  mk_eq_mk_iff (ha.sup hb) hb

end TotalQuot

end TotalQuot

/-! ### Nontrivial Boolean algebras as swap algebras of both types -/

section OfBooleanAlgebra

/-- Every nontrivial Boolean algebra `B` carries a canonical swap algebra structure with equality
`Eq`, inequality `Ne`, constant local zero `⊥`, and constant local unit `⊤`. -/
def SwapAlgebra.ofBooleanAlgebra (B : Type u) [BooleanAlgebra B] [Nontrivial B] :
    SwapAlgebra B where
  setoid := ⟨Eq, eq_equivalence⟩
  ineq := Ne
  irrefl_of_equiv h hne := hne h
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  zero := ⊥
  one := ⊤
  compl := (·ᶜ)
  zeroOf _ := ⊥
  oneOf _ := ⊤
  sup_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  inf_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  compl_congr h := by subst h; rfl
  zeroOf_congr _ := rfl
  oneOf_congr _ := rfl
  sup_idem := sup_idem
  sup_comm := sup_comm
  sup_assoc a b c := (sup_assoc a b c).symm
  sup_inf_left := sup_inf_left
  zero_ineq_one := bot_ne_top
  compl_zero := compl_bot (α := B)
  compl_compl a := compl_compl a
  compl_sup a b := compl_sup (a := a) (b := b)
  sup_compl a := sup_compl_eq_top (x := a)
  inf_compl a := inf_compl_eq_bot (a := a)
  zeroOf_sup := bot_sup_eq
  zero_sup := bot_sup_eq

namespace SwapAlgebra

variable (B : Type u) [BooleanAlgebra B] [Nontrivial B]

@[simp, grind =]
theorem ofBooleanAlgebra_r (a b : B) : (ofBooleanAlgebra B).setoid.r a b ↔ a = b :=
  Iff.rfl

@[simp, grind =]
theorem ofBooleanAlgebra_ineq (a b : B) : (ofBooleanAlgebra B).ineq a b ↔ a ≠ b :=
  Iff.rfl

@[simp, grind =]
theorem ofBooleanAlgebra_sup (a b : B) : (ofBooleanAlgebra B).sup a b = a ⊔ b :=
  rfl

@[simp, grind =]
theorem ofBooleanAlgebra_inf (a b : B) : (ofBooleanAlgebra B).inf a b = a ⊓ b :=
  rfl

@[simp, grind =]
theorem ofBooleanAlgebra_zero : (ofBooleanAlgebra B).zero = ⊥ :=
  rfl

@[simp, grind =]
theorem ofBooleanAlgebra_one : (ofBooleanAlgebra B).one = ⊤ :=
  rfl

@[simp, grind =]
theorem ofBooleanAlgebra_compl (a : B) : (ofBooleanAlgebra B).compl a = aᶜ :=
  rfl

@[simp, grind =]
theorem ofBooleanAlgebra_zeroOf (a : B) : (ofBooleanAlgebra B).zeroOf a = ⊥ :=
  rfl

@[simp, grind =]
theorem ofBooleanAlgebra_oneOf (a : B) : (ofBooleanAlgebra B).oneOf a = ⊤ :=
  rfl

/-- Every nontrivial Boolean algebra satisfies the Type (I) swap algebra axiom. -/
theorem ofBooleanAlgebra_isTypeI : (ofBooleanAlgebra B).IsTypeI := by
  intro a b
  simp

/-- Every nontrivial Boolean algebra satisfies the Type (II) swap algebra axiom. -/
theorem ofBooleanAlgebra_isTypeII : (ofBooleanAlgebra B).IsTypeII := by
  intro a b
  simp

/-- Every element of a nontrivial Boolean algebra is total in its swap algebra structure. -/
theorem ofBooleanAlgebra_isTotal (b : B) : (ofBooleanAlgebra B).IsTotal b :=
  rfl

end SwapAlgebra

/-- Order isomorphism identifying the Boolean algebra `TotalQuot (SwapAlgebra.ofBooleanAlgebra B)`
of total elements with `B` itself. -/
def totalQuotOfBooleanAlgebraOrderIso (B : Type u) [BooleanAlgebra B] [Nontrivial B] :
    TotalQuot (SwapAlgebra.ofBooleanAlgebra B) ≃o B where
  toFun := TotalQuot.lift (fun b _ ↦ b) (fun _ _ _ _ h ↦ h)
  invFun b := TotalQuot.mk (SwapAlgebra.ofBooleanAlgebra B) b
    (SwapAlgebra.ofBooleanAlgebra_isTotal B b)
  left_inv q := by
    induction q using TotalQuot.ind with
    | h b hb => rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    induction x using TotalQuot.ind with
    | h a ha =>
      induction y using TotalQuot.ind with
      | h b hb =>
        change a ≤ b ↔ TotalQuot.mk _ a ha ≤ TotalQuot.mk _ b hb
        simp [sup_eq_right]

@[simp, grind =]
theorem totalQuotOfBooleanAlgebraOrderIso_apply {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    (b : B) (hb : (SwapAlgebra.ofBooleanAlgebra B).IsTotal b) :
    totalQuotOfBooleanAlgebraOrderIso B (TotalQuot.mk (SwapAlgebra.ofBooleanAlgebra B) b hb) = b :=
  rfl

@[simp, grind =]
theorem totalQuotOfBooleanAlgebraOrderIso_symm_apply {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    (b : B) :
    (totalQuotOfBooleanAlgebraOrderIso B).symm b =
      TotalQuot.mk (SwapAlgebra.ofBooleanAlgebra B) b (SwapAlgebra.ofBooleanAlgebra_isTotal B b) :=
  rfl

end OfBooleanAlgebra

/-! ### Independence of Type (I) and Type (II) -/

section Separation

/-- The three-element Type (I) swap algebra on `Option Bool` (representing complemented subsets of
a singleton: `some false` = $0$, `none` = undefined, `some true` = $1$), with strong Kleene join
and meet corresponding to the linear order `some false < none < some true`. -/
def swapAlgebraTypeI : SwapAlgebra (Option Bool) where
  setoid := ⟨Eq, eq_equivalence⟩
  ineq := Ne
  irrefl_of_equiv h hne := hne h
  sup a b := match a, b with
    | some true, _ => some true
    | _, some true => some true
    | some false, x => x
    | x, some false => x
    | none, none => none
  inf a b := match a, b with
    | some false, _ => some false
    | _, some false => some false
    | some true, x => x
    | x, some true => x
    | none, none => none
  zero := some false
  one := some true
  compl := Option.map (!·)
  zeroOf := Option.map (fun _ ↦ false)
  oneOf := Option.map (fun _ ↦ true)
  sup_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  inf_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  compl_congr h := by subst h; rfl
  zeroOf_congr h := by subst h; rfl
  oneOf_congr h := by subst h; rfl
  sup_idem := by rintro (_ | _ | _) <;> rfl
  sup_comm := by rintro (_ | _ | _) (_ | _ | _) <;> rfl
  sup_assoc := by rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) <;> rfl
  sup_inf_left := by rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) <;> rfl
  zero_ineq_one := by decide
  compl_zero := rfl
  compl_compl := by rintro (_ | _ | _) <;> rfl
  compl_sup := by rintro (_ | _ | _) (_ | _ | _) <;> rfl
  sup_compl := by rintro (_ | _ | _) <;> rfl
  inf_compl := by rintro (_ | _ | _) <;> rfl
  zeroOf_sup := by rintro (_ | _ | _) <;> rfl
  zero_sup := by rintro (_ | _ | _) <;> rfl

/-- `swapAlgebraTypeI` satisfies the Type (I) axiom. -/
theorem swapAlgebraTypeI_isTypeI : swapAlgebraTypeI.IsTypeI := by
  rintro (_ | _ | _) (_ | _ | _) <;> rfl

/-- `swapAlgebraTypeI` does not satisfy the Type (II) axiom: at `a = none` and `b = some true`,
$0_a \vee b = 1$ whereas $1_a \wedge b = \text{none}$. -/
theorem swapAlgebraTypeI_not_isTypeII : ¬ swapAlgebraTypeI.IsTypeII := by
  intro hII
  have h : some true = none := hII none (some true)
  exact Option.some_ne_none true h

/-- The three-element Type (II) swap algebra on `Option Bool` (partial Boolean values on a
singleton), with strict (weak Kleene / Bochvar) join and meet where `none` is absorbing. -/
def swapAlgebraTypeII : SwapAlgebra (Option Bool) where
  setoid := ⟨Eq, eq_equivalence⟩
  ineq := Ne
  irrefl_of_equiv h hne := hne h
  sup a b := match a, b with
    | some x, some y => some (x || y)
    | _, _ => none
  inf a b := match a, b with
    | some x, some y => some (x && y)
    | _, _ => none
  zero := some false
  one := some true
  compl := Option.map (!·)
  zeroOf := Option.map (fun _ ↦ false)
  oneOf := Option.map (fun _ ↦ true)
  sup_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  inf_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  compl_congr h := by subst h; rfl
  zeroOf_congr h := by subst h; rfl
  oneOf_congr h := by subst h; rfl
  sup_idem := by rintro (_ | _ | _) <;> rfl
  sup_comm := by rintro (_ | _ | _) (_ | _ | _) <;> rfl
  sup_assoc := by rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) <;> rfl
  sup_inf_left := by rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) <;> rfl
  zero_ineq_one := by decide
  compl_zero := rfl
  compl_compl := by rintro (_ | _ | _) <;> rfl
  compl_sup := by rintro (_ | _ | _) (_ | _ | _) <;> rfl
  sup_compl := by rintro (_ | _ | _) <;> rfl
  inf_compl := by rintro (_ | _ | _) <;> rfl
  zeroOf_sup := by rintro (_ | _ | _) <;> rfl
  zero_sup := by rintro (_ | _ | _) <;> rfl

/-- `swapAlgebraTypeII` satisfies the Type (II) axiom. -/
theorem swapAlgebraTypeII_isTypeII : swapAlgebraTypeII.IsTypeII := by
  rintro (_ | _ | _) (_ | _ | _) <;> rfl

/-- `swapAlgebraTypeII` does not satisfy the Type (I) axiom: at `a = some false` and `b = none`,
$(a \vee b) \wedge a = \text{none} \neq \text{some false}$. -/
theorem swapAlgebraTypeII_not_isTypeI : ¬ swapAlgebraTypeII.IsTypeI := by
  intro hI
  have h : none = some false := hI (some false) none
  exact Option.some_ne_none false h.symm

/-- Type (I) does not imply Type (II): there exists a Type (I) swap algebra that is not of
Type (II). -/
theorem exists_typeI_not_typeII :
    ∃ S : SwapAlgebra (Option Bool), S.IsTypeI ∧ ¬ S.IsTypeII :=
  ⟨swapAlgebraTypeI, swapAlgebraTypeI_isTypeI, swapAlgebraTypeI_not_isTypeII⟩

/-- Type (II) does not imply Type (I): there exists a Type (II) swap algebra that is not of
Type (I). -/
theorem exists_typeII_not_typeI :
    ∃ S : SwapAlgebra (Option Bool), S.IsTypeII ∧ ¬ S.IsTypeI :=
  ⟨swapAlgebraTypeII, swapAlgebraTypeII_isTypeII, swapAlgebraTypeII_not_isTypeI⟩

end Separation

end Papers.arxiv_2312_17095
