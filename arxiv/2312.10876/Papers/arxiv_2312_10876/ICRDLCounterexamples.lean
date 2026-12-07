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

public import Papers.arxiv_2312_10876.ICRDL

/-!
# Finite Counterexample Models for ICRDL-Algebras

This module provides concrete finite `ICRDLAlgebra` models witnessing the two statement
discrepancies in Section 2 of Calomino, Pelaitay, and Zuluaga Botero, *An alternative definition of
tense operators on residuated lattices* (`arXiv:2312.10876v1`):

- `FiveElemDrastic`: a 5-element ICRDL-algebra where `¬¬(a ⊓ b) ≠ ¬¬a ⊓ ¬¬b`, contrasting with
  Proposition 3(8) (whereas `ICRDLAlgebra.neg_neg_inf_of_isPseudocomplemented` holds under
  pseudocomplementedness).
- `TenElemNonDistribReg`: a 10-element ICRDL-algebra whose regular algebra `Regular L` fails
  distributivity, showing `Regular L` is in general an integral commutative residuated lattice
  rather than a distributive one (remark at line 123).

## Main declarations

- `FiveElemDrastic`, `FiveElemDrastic.not_neg_neg_inf`.
- `TenElemNonDistribReg`, `TenElemNonDistribReg.not_distrib_regular`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 2:

- Proposition 3(8) (line 119): `FiveElemDrastic.not_neg_neg_inf`.
- Remark on `Reg(L)` (line 123): `TenElemNonDistribReg.not_distrib_regular`.
-/

public section

namespace Papers.arxiv_2312_10876

open ResiduatedLattice ICRDLAlgebra

/-! ### Finite Counterexample 1: Proposition 3(8) Fails in General ICRDL-Algebras -/

/-- The 5-element bounded distributive lattice `0 < {a, b} < c < 1` equipped with the drastic
monoidal product (`x * 1 = 1 * x = x`, `x * y = 0` otherwise). Serves as a genuine ICRDL-algebra
witnessing the failure of double-negation distributivity over binary meets
(`¬¬(x ⊓ y) = ¬¬x ⊓ ¬¬y`) without pseudocomplementedness. -/
inductive FiveElemDrastic : Type
  | zero
  | a
  | b
  | c
  | one
  deriving DecidableEq

namespace FiveElemDrastic

/-- Order relation on `FiveElemDrastic`: `0 < a, b < c < 1`. -/
@[expose]
def le : FiveElemDrastic → FiveElemDrastic → Prop
  | zero, _ => True
  | _, one => True
  | a, a => True
  | a, c => True
  | b, b => True
  | b, c => True
  | c, c => True
  | _, _ => False

instance instDecidableRelLe : DecidableRel le := fun x y ↦ by
  cases x <;> cases y <;> unfold le <;> infer_instance

/-- Join operation on `FiveElemDrastic`. -/
@[expose]
def sup : FiveElemDrastic → FiveElemDrastic → FiveElemDrastic
  | zero, y => y
  | x, zero => x
  | one, _ => one
  | _, one => one
  | a, a => a
  | b, b => b
  | _, _ => c

/-- Meet operation on `FiveElemDrastic`. -/
@[expose]
def inf : FiveElemDrastic → FiveElemDrastic → FiveElemDrastic
  | one, y => y
  | x, one => x
  | zero, _ => zero
  | _, zero => zero
  | c, y => y
  | x, c => x
  | a, a => a
  | b, b => b
  | _, _ => zero

/-- Drastic monoidal product on `FiveElemDrastic`. -/
@[expose]
def mul : FiveElemDrastic → FiveElemDrastic → FiveElemDrastic
  | one, y => y
  | x, one => x
  | _, _ => zero

/-- Residual implication on `FiveElemDrastic`. -/
@[expose]
def himp : FiveElemDrastic → FiveElemDrastic → FiveElemDrastic
  | x, y => if le x y then one else if x = one then y else c

instance instDistribLattice : DistribLattice FiveElemDrastic where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instBoundedOrder : BoundedOrder FiveElemDrastic where
  top := one
  bot := zero
  le_top x := by cases x <;> trivial
  bot_le x := by cases x <;> trivial

instance instICRDLAlgebra : ICRDLAlgebra FiveElemDrastic where
  mul := mul
  one := one
  himp := himp
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  mul_le_iff_le_himp {x y z} := by
    change le (mul x y) z ↔ le y (himp x z)
    cases x <;> cases y <;> cases z <;> decide
  one_eq_top := rfl

/-- Counterexample to double-negation meet distributivity in general ICRDL-algebras: on
`FiveElemDrastic`, `¬¬(a ⊓ b) = 0 ≠ c = ¬¬a ⊓ ¬¬b`. -/
theorem not_neg_neg_inf :
    neg (neg (FiveElemDrastic.a ⊓ FiveElemDrastic.b)) ≠
      neg (neg FiveElemDrastic.a) ⊓ neg (neg FiveElemDrastic.b) := by
  decide

end FiveElemDrastic

/-! ### Finite Counterexample 2: `Regular L` Need Not Be Distributive -/

/-- The 10-element bounded distributive lattice `{0} ⊕ Bool³ ⊕ {1}` represented inductively:
`bot` is bottom, `mid a b c` encodes the 3-bit subsets of `B₃`, and `top` is top.
Equipped with a commutative integral residuated product whose regular algebra `Regular L`
contains the non-distributive diamond `M₃`. -/
inductive TenElemNonDistribReg : Type
  | bot
  | mid (a b c : Bool)
  | top
  deriving DecidableEq

namespace TenElemNonDistribReg

/-- Predicate recognizing the three atoms `(1,0,0)`, `(0,1,0)`, `(0,0,1)` in `Bool³`. -/
@[expose]
def isAtom : Bool → Bool → Bool → Bool
  | true, false, false => true
  | false, true, false => true
  | false, false, true => true
  | _, _, _ => false

/-- Boolean decision procedure for the partial order on `TenElemNonDistribReg`. -/
@[expose]
def leBool : TenElemNonDistribReg → TenElemNonDistribReg → Bool
  | bot, _ => true
  | _, top => true
  | mid a₁ b₁ c₁, mid a₂ b₂ c₂ => (!a₁ || a₂) && (!b₁ || b₂) && (!c₁ || c₂)
  | _, _ => false

/-- Join on `TenElemNonDistribReg`. -/
@[expose]
def sup : TenElemNonDistribReg → TenElemNonDistribReg → TenElemNonDistribReg
  | bot, y => y
  | x, bot => x
  | top, _ => top
  | _, top => top
  | mid a₁ b₁ c₁, mid a₂ b₂ c₂ => mid (a₁ || a₂) (b₁ || b₂) (c₁ || c₂)

/-- Meet on `TenElemNonDistribReg`. -/
@[expose]
def inf : TenElemNonDistribReg → TenElemNonDistribReg → TenElemNonDistribReg
  | top, y => y
  | x, top => x
  | bot, _ => bot
  | _, bot => bot
  | mid a₁ b₁ c₁, mid a₂ b₂ c₂ => mid (a₁ && a₂) (b₁ && b₂) (c₁ && c₂)

/-- Monoidal product on `TenElemNonDistribReg`. -/
@[expose]
def mul : TenElemNonDistribReg → TenElemNonDistribReg → TenElemNonDistribReg
  | bot, _ => bot
  | _, bot => bot
  | top, y => y
  | x, top => x
  | mid a₁ b₁ c₁, mid a₂ b₂ c₂ =>
    if (!a₁ && !b₁ && !c₁) || (!a₂ && !b₂ && !c₂) then bot
    else if (a₁ == a₂ && b₁ == b₂ && c₁ == c₂) && isAtom a₁ b₁ c₁ then bot
    else mid false false false

/-- Residual implication on `TenElemNonDistribReg`. -/
@[expose]
def himp (x y : TenElemNonDistribReg) : TenElemNonDistribReg :=
  if leBool x y then top
  else match x, y with
    | top, y => y
    | mid a b c, bot =>
      if !a && !b && !c then mid true true true
      else if isAtom a b c then mid a b c
      else mid false false false
    | _, _ => mid true true true

private lemma bool_imp_self (a : Bool) : (!a || a) = true := by cases a <;> rfl
private lemma bool_imp_trans {a b c : Bool} (h₁ : (!a || b) = true) (h₂ : (!b || c) = true) :
    (!a || c) = true := by cases a <;> cases b <;> cases c <;> simp_all
private lemma bool_imp_antisymm {a b : Bool} (h₁ : (!a || b) = true) (h₂ : (!b || a) = true) :
    a = b := by cases a <;> cases b <;> simp_all
private lemma bool_imp_or_left (a b : Bool) : (!a || (a || b)) = true := by
  cases a <;> cases b <;> rfl
private lemma bool_imp_or_right (a b : Bool) : (!b || (a || b)) = true := by
  cases a <;> cases b <;> rfl
private lemma bool_or_imp {a b c : Bool} (h₁ : (!a || c) = true) (h₂ : (!b || c) = true) :
    (!(a || b) || c) = true := by cases a <;> cases b <;> cases c <;> simp_all
private lemma bool_and_imp_left (a b : Bool) : (!(a && b) || a) = true := by
  cases a <;> cases b <;> rfl
private lemma bool_and_imp_right (a b : Bool) : (!(a && b) || b) = true := by
  cases a <;> cases b <;> rfl
private lemma bool_imp_and {a b c : Bool} (h₁ : (!a || b) = true) (h₂ : (!a || c) = true) :
    (!a || (b && c)) = true := by cases a <;> cases b <;> cases c <;> simp_all
private lemma bool_or_and_imp (a b c : Bool) :
    (!((a || b) && (a || c)) || (a || (b && c))) = true := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma leBool_refl (x : TenElemNonDistribReg) : leBool x x = true := by
  cases x with
  | bot => rfl
  | top => rfl
  | mid a b c =>
    simp only [leBool, Bool.and_eq_true]
    exact ⟨⟨bool_imp_self _, bool_imp_self _⟩, bool_imp_self _⟩

private lemma leBool_trans (x y z : TenElemNonDistribReg)
    (h₁ : leBool x y = true) (h₂ : leBool y z = true) : leBool x z = true := by
  cases x <;> cases y <;> cases z <;> simp only [leBool, Bool.and_eq_true] at h₁ h₂ ⊢
  all_goals try exact False.elim (Bool.false_ne_true h₁)
  all_goals try exact False.elim (Bool.false_ne_true h₂)
  exact ⟨⟨bool_imp_trans h₁.1.1 h₂.1.1, bool_imp_trans h₁.1.2 h₂.1.2⟩,
    bool_imp_trans h₁.2 h₂.2⟩

private lemma leBool_antisymm (x y : TenElemNonDistribReg)
    (h₁ : leBool x y = true) (h₂ : leBool y x = true) : x = y := by
  cases x <;> cases y <;> simp only [leBool, Bool.and_eq_true] at h₁ h₂
  all_goals try rfl
  all_goals try exact False.elim (Bool.false_ne_true h₁)
  all_goals try exact False.elim (Bool.false_ne_true h₂)
  simp [bool_imp_antisymm h₁.1.1 h₂.1.1, bool_imp_antisymm h₁.1.2 h₂.1.2,
    bool_imp_antisymm h₁.2 h₂.2]

private lemma leBool_sup_left (x y : TenElemNonDistribReg) : leBool x (sup x y) = true := by
  cases x <;> cases y <;> simp only [sup, leBool, Bool.and_eq_true]
  all_goals try exact ⟨⟨bool_imp_self _, bool_imp_self _⟩, bool_imp_self _⟩
  exact ⟨⟨bool_imp_or_left _ _, bool_imp_or_left _ _⟩, bool_imp_or_left _ _⟩

private lemma leBool_sup_right (x y : TenElemNonDistribReg) : leBool y (sup x y) = true := by
  cases x <;> cases y <;> simp only [sup, leBool, Bool.and_eq_true]
  all_goals try exact ⟨⟨bool_imp_self _, bool_imp_self _⟩, bool_imp_self _⟩
  exact ⟨⟨bool_imp_or_right _ _, bool_imp_or_right _ _⟩, bool_imp_or_right _ _⟩

private lemma leBool_sup_le (x y z : TenElemNonDistribReg)
    (hx : leBool x z = true) (hy : leBool y z = true) : leBool (sup x y) z = true := by
  cases x <;> cases y <;> cases z <;> simp only [sup, leBool, Bool.and_eq_true] at hx hy ⊢
  all_goals try exact hx
  all_goals try exact hy
  exact ⟨⟨bool_or_imp hx.1.1 hy.1.1, bool_or_imp hx.1.2 hy.1.2⟩, bool_or_imp hx.2 hy.2⟩

private lemma leBool_inf_left (x y : TenElemNonDistribReg) : leBool (inf x y) x = true := by
  cases x <;> cases y <;> simp only [inf, leBool, Bool.and_eq_true]
  all_goals try exact ⟨⟨bool_imp_self _, bool_imp_self _⟩, bool_imp_self _⟩
  exact ⟨⟨bool_and_imp_left _ _, bool_and_imp_left _ _⟩, bool_and_imp_left _ _⟩

private lemma leBool_inf_right (x y : TenElemNonDistribReg) : leBool (inf x y) y = true := by
  cases x <;> cases y <;> simp only [inf, leBool, Bool.and_eq_true]
  all_goals try exact ⟨⟨bool_imp_self _, bool_imp_self _⟩, bool_imp_self _⟩
  exact ⟨⟨bool_and_imp_right _ _, bool_and_imp_right _ _⟩, bool_and_imp_right _ _⟩

private lemma leBool_le_inf (x y z : TenElemNonDistribReg)
    (hx : leBool x y = true) (hy : leBool x z = true) : leBool x (inf y z) = true := by
  cases x <;> cases y <;> cases z <;> simp only [inf, leBool, Bool.and_eq_true] at hx hy ⊢
  all_goals try exact hx
  all_goals try exact hy
  exact ⟨⟨bool_imp_and hx.1.1 hy.1.1, bool_imp_and hx.1.2 hy.1.2⟩, bool_imp_and hx.2 hy.2⟩

private lemma leBool_sup_inf (x y z : TenElemNonDistribReg) :
    leBool (inf (sup x y) (sup x z)) (sup x (inf y z)) = true := by
  cases x <;> cases y <;> cases z <;> simp only [sup, inf, leBool, Bool.and_eq_true]
  all_goals try exact ⟨⟨bool_imp_self _, bool_imp_self _⟩, bool_imp_self _⟩
  all_goals try exact ⟨⟨bool_and_imp_left _ _, bool_and_imp_left _ _⟩, bool_and_imp_left _ _⟩
  all_goals try exact ⟨⟨bool_and_imp_right _ _, bool_and_imp_right _ _⟩, bool_and_imp_right _ _⟩
  exact ⟨⟨bool_or_and_imp _ _ _, bool_or_and_imp _ _ _⟩, bool_or_and_imp _ _ _⟩

instance instDistribLattice : DistribLattice TenElemNonDistribReg where
  le x y := leBool x y = true
  le_refl x := by exact leBool_refl x
  le_trans x y z h₁ h₂ := by exact leBool_trans x y z h₁ h₂
  le_antisymm x y h₁ h₂ := by exact leBool_antisymm x y h₁ h₂
  sup := sup
  le_sup_left x y := by exact leBool_sup_left x y
  le_sup_right x y := by exact leBool_sup_right x y
  sup_le x y z hx hy := by exact leBool_sup_le x y z hx hy
  inf := inf
  inf_le_left x y := by exact leBool_inf_left x y
  inf_le_right x y := by exact leBool_inf_right x y
  le_inf x y z hx hy := by exact leBool_le_inf x y z hx hy
  le_sup_inf x y z := by exact leBool_sup_inf x y z

instance instBoundedOrder : BoundedOrder TenElemNonDistribReg where
  top := top
  bot := bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

private lemma mul_mid_mid_bot (a₁ b₁ c₁ a₂ b₂ c₂ : Bool) :
    mul (mid a₁ b₁ c₁) (mid a₂ b₂ c₂) = bot ∨
      mul (mid a₁ b₁ c₁) (mid a₂ b₂ c₂) = mid false false false := by
  simp only [mul]
  split_ifs <;> simp

private lemma mul_zero_left (a b c : Bool) : mul (mid false false false) (mid a b c) = bot := rfl
private lemma mul_zero_right (a b c : Bool) : mul (mid a b c) (mid false false false) = bot := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma mul_bot_right (x : TenElemNonDistribReg) : mul x bot = bot := by
  cases x <;> rfl
private lemma mul_top_left (x : TenElemNonDistribReg) : mul top x = x := by
  cases x <;> rfl
private lemma mul_top_right (x : TenElemNonDistribReg) : mul x top = x := by
  cases x <;> rfl

private lemma mul_comm_mid (a₁ b₁ c₁ a₂ b₂ c₂ : Bool) :
    mul (mid a₁ b₁ c₁) (mid a₂ b₂ c₂) = mul (mid a₂ b₂ c₂) (mid a₁ b₁ c₁) := by
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> rfl

private lemma mul_le_bot_iff_mid (a₁ b₁ c₁ a₂ b₂ c₂ : Bool) :
    leBool (mul (mid a₁ b₁ c₁) (mid a₂ b₂ c₂)) bot = true ↔
      leBool (mid a₂ b₂ c₂) (himp (mid a₁ b₁ c₁) bot) = true := by
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> decide

private lemma himp_mid_mid_ge (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : Bool) :
    leBool (mid a₂ b₂ c₂) (himp (mid a₁ b₁ c₁) (mid a₃ b₃ c₃)) = true := by
  simp only [himp]
  cases leBool (mid a₁ b₁ c₁) (mid a₃ b₃ c₃) <;> simp [leBool]

private lemma himp_top_eq (z : TenElemNonDistribReg) : himp top z = z := by
  cases z <;> rfl

private lemma leBool_bot_right_himp (a b c : Bool) :
    leBool top (himp (mid a b c) bot) = true ↔ False := by
  cases a <;> cases b <;> cases c <;> decide

private lemma leBool_bot_himp_any (y z : TenElemNonDistribReg) :
    leBool y (himp bot z) = true := by
  cases y <;> cases z <;> rfl

private lemma mul_assoc_aux (x y z : TenElemNonDistribReg) : mul (mul x y) z = mul x (mul y z) := by
  cases x with
  | bot => rfl
  | top => rw [mul_top_left, mul_top_left]
  | mid a₁ b₁ c₁ =>
    cases y with
    | bot => rfl
    | top => rw [mul_top_right, mul_top_left]
    | mid a₂ b₂ c₂ =>
      cases z with
      | bot => rw [mul_bot_right, mul_bot_right, mul_bot_right]
      | top => rw [mul_top_right, mul_top_right]
      | mid a₃ b₃ c₃ =>
        rcases mul_mid_mid_bot a₁ b₁ c₁ a₂ b₂ c₂ with h₁ | h₁ <;>
          rcases mul_mid_mid_bot a₂ b₂ c₂ a₃ b₃ c₃ with h₂ | h₂
        · rw [h₁, h₂]; rfl
        · rw [h₁, h₂]; exact (mul_zero_right a₁ b₁ c₁).symm
        · rw [h₁, h₂]; exact mul_zero_left a₃ b₃ c₃
        · rw [h₁, h₂, mul_zero_left, mul_zero_right]

private lemma mul_comm_aux (x y : TenElemNonDistribReg) : mul x y = mul y x := by
  cases x <;> cases y
  all_goals try rfl
  exact mul_comm_mid _ _ _ _ _ _

private lemma mul_le_iff_aux {x y z : TenElemNonDistribReg} :
    leBool (mul x y) z = true ↔ leBool y (himp x z) = true := by
  cases x with
  | bot =>
    rw [show mul bot y = bot from rfl]
    exact ⟨fun _ ↦ leBool_bot_himp_any y z, fun _ ↦ by cases z <;> rfl⟩
  | top =>
    rw [mul_top_left, himp_top_eq]
  | mid a₁ b₁ c₁ =>
    cases y with
    | bot =>
      rw [mul_bot_right]
      exact ⟨fun _ ↦ by cases himp (mid a₁ b₁ c₁) z <;> rfl, fun _ ↦ by cases z <;> rfl⟩
    | top =>
      cases z with
      | bot =>
        rw [mul_top_right]
        exact ⟨fun h ↦ False.elim (Bool.false_ne_true h),
          fun h ↦ False.elim ((leBool_bot_right_himp a₁ b₁ c₁).mp h)⟩
      | top =>
        rw [mul_top_right]
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      | mid a₂ b₂ c₂ =>
        rw [mul_top_right]
        simp only [himp]
        split_ifs with h
        · exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩
        · exact ⟨fun hh ↦ False.elim (h hh), fun hf ↦ False.elim (Bool.false_ne_true hf)⟩
    | mid a₂ b₂ c₂ =>
      cases z with
      | bot => exact mul_le_bot_iff_mid a₁ b₁ c₁ a₂ b₂ c₂
      | top =>
        rcases mul_mid_mid_bot a₁ b₁ c₁ a₂ b₂ c₂ with h | h <;>
          simp [h, himp, leBool]
      | mid a₃ b₃ c₃ =>
        rcases mul_mid_mid_bot a₁ b₁ c₁ a₂ b₂ c₂ with h | h
        · rw [h]
          exact ⟨fun _ ↦ himp_mid_mid_ge _ _ _ _ _ _ _ _ _, fun _ ↦ rfl⟩
        · rw [h]
          exact ⟨fun _ ↦ himp_mid_mid_ge _ _ _ _ _ _ _ _ _, fun _ ↦ rfl⟩

instance instICRDLAlgebra : ICRDLAlgebra TenElemNonDistribReg where
  mul := mul
  one := top
  himp := himp
  mul_assoc x y z := by exact mul_assoc_aux x y z
  one_mul x := by exact mul_top_left x
  mul_one x := by exact mul_top_right x
  mul_comm x y := by exact mul_comm_aux x y
  mul_le_iff_le_himp := by exact mul_le_iff_aux
  one_eq_top := rfl

private lemma neg_eq_himp_bot (x : TenElemNonDistribReg) : neg x = himp x bot := rfl

/-- Counterexample showing `Regular L` need not be a distributive lattice for a general
ICRDL-algebra `L`: on `TenElemNonDistribReg`, the regular elements corresponding to the three
atoms `mid true false false`, `mid false true false`, `mid false false true` violate
distributivity `x ⊓ (y ⊔_r z) = (x ⊓ y) ⊔_r (x ⊓ z)`. -/
theorem not_distrib_regular :
    ∃ x y z : Regular TenElemNonDistribReg,
      x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  let x : Regular TenElemNonDistribReg :=
    ⟨mid true false false, by rw [neg_eq_himp_bot, neg_eq_himp_bot]; decide⟩
  let y : Regular TenElemNonDistribReg :=
    ⟨mid false true false, by rw [neg_eq_himp_bot, neg_eq_himp_bot]; decide⟩
  let z : Regular TenElemNonDistribReg :=
    ⟨mid false false true, by rw [neg_eq_himp_bot, neg_eq_himp_bot]; decide⟩
  refine ⟨x, y, z, ?_⟩
  intro h
  have hv : (x ⊓ (y ⊔ z)).1 = ((x ⊓ y) ⊔ (x ⊓ z)).1 := congrArg Subtype.val h
  have hl : (x ⊓ (y ⊔ z)).1 = mid true false false := by
    rw [Regular.inf_val, Regular.sup_val, neg_eq_himp_bot, neg_eq_himp_bot]
    decide
  have hr : ((x ⊓ y) ⊔ (x ⊓ z)).1 = mid false false false := by
    rw [Regular.sup_val, Regular.inf_val, Regular.inf_val, neg_eq_himp_bot, neg_eq_himp_bot]
    decide
  rw [hl, hr] at hv
  cases hv

end TenElemNonDistribReg

end Papers.arxiv_2312_10876
