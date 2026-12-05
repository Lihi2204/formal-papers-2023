module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Muhammad Ali Rushdi, "An Overview of
   Recent Developments in Big Boolean Equations", arXiv:2302.09118,
   https://arxiv.org/abs/2302.09118. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.SymmDiff

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic.Push

/-!
# Core Boolean Algebra, Minterm Canonical Form, and Collapse Infrastructure

This module establishes the foundational definitions and structural theorems for
`arXiv:2302.09118` (*An Overview of Recent Developments in 'Big' Boolean Equations* by
Ali Muhammad Ali Rushdi):

## Main definitions

* `ofBool`, `ofBitString`: canonical embedding of `{0, 1}` (`Bool`) and `{0, 1}ⁿ`
  (`Cslib.BitString n`) into any bounded order / Boolean algebra.
* `literal`, `minterm`: literals `Zᵢᵃⁱ` and minterms `Z^A = ⋀ᵢ Zᵢᵃⁱ` (Eqs. 8–9).
* `BoolExpr`, `BoolExpr.eval`: syntactic Boolean expressions with constants in a Boolean algebra
  `B`, together with their semantics.
* `mcf`, `IsBooleanFunc`: Minterm Canonical Form (Eq. 7) and the characterization of Boolean
  functions over an arbitrary Boolean algebra `B`.
* `FreeBoolAlg`, `freeGen`, `freeAtom`, `liftToFreeBoolAlg`: the free Boolean algebra
  `FB(X₁, …, Xₖ)` on `k` generators (reusing `Cslib.BooleanFunction k`), its generators, its
  `2ᵏ` atoms (Eq. 10), and pointwise lifting of two-valued functions.
* `CollapsedAlg`, `CollapsedAlg.proj`: the quotient / principal-ideal Boolean algebra obtained
  by nullifying atoms outside a consistency element `c` (Section 1 Fig. 1, Section 3.3,
  Section 5.1).

## Main results

* `BoolExpr.eval_isBooleanFunc` and `isBooleanFunc_iff_exists_boolExpr`: Boole–Shannon / Minterm
  Canonical Form theorem (Eq. 7) for arbitrary Boolean algebras.
* Cell-wise discriminant laws for `compl`, `sup`, `inf`, `symmDiff`, and `bihimp` (Section 4).
* `card_eq_two_pow_card_atoms`, `card_atoms_le_two_pow_of_closure_eq_top`, and
  `exists_generators_card_clog`: cardinality `2ᴺ` and generator-count characterization
  `2ⁿ⁻¹ < N ≤ 2ⁿ` of finite atomic Boolean algebras (Section 1).
* `isAtom_freeBoolAlg_iff`, `minterm_freeGen_eq_freeAtom`, `card_freeBoolAlg`: the minterms of
  `X₁, …, Xₖ` are precisely the `2ᵏ` atoms of `FB(X₁, …, Xₖ)` (Eq. 10).
* `CollapsedAlg.card_eq_two_pow`: cardinality and atom characterization of collapsed algebras.
-/

public section

namespace Papers.arxiv_2302_09118

open Cslib

universe u

/-! ### Private distributivity helpers for finite lattice folds -/

private theorem finset_inf_sup_left {B : Type u} [BooleanAlgebra B] {ι : Type*}
    (x : B) (s : Finset ι) (f : ι → B) :
    x ⊓ s.sup f = s.sup (fun i ↦ x ⊓ f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sup_insert, inf_sup_left, ih]

private theorem finset_sup_inf_right {B : Type u} [BooleanAlgebra B] {ι : Type*}
    (s : Finset ι) (f : ι → B) (x : B) :
    s.sup f ⊓ x = s.sup (fun i ↦ f i ⊓ x) := by
  rw [inf_comm, finset_inf_sup_left]
  refine Finset.sup_congr rfl fun i _ ↦ inf_comm _ _

private theorem finset_sup_sup_distrib {B : Type u} [BooleanAlgebra B] {ι : Type*}
    (s : Finset ι) (f g : ι → B) :
    s.sup (fun i ↦ f i ⊔ g i) = s.sup f ⊔ s.sup g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sup_insert, ih]
      ac_rfl

/-! ### Embeddings of `Bool` and `BitString n`, literals, and minterms (Eqs. 8–9) -/

/-- Canonical embedding of `Bool` (`B₂ = {0, 1}`) into any bounded order (`false ↦ ⊥`,
`true ↦ ⊤`). -/
@[expose] def ofBool {B : Type u} [LE B] [BoundedOrder B] (b : Bool) : B :=
  if b then ⊤ else ⊥

@[simp]
theorem ofBool_false {B : Type u} [LE B] [BoundedOrder B] : ofBool (B := B) false = ⊥ := rfl

@[simp]
theorem ofBool_true {B : Type u} [LE B] [BoundedOrder B] : ofBool (B := B) true = ⊤ := rfl

@[simp]
theorem ofBool_not {B : Type u} [BooleanAlgebra B] (b : Bool) :
    ofBool (B := B) (!b) = (ofBool b)ᶜ := by
  cases b <;> simp

@[simp]
theorem ofBool_or {B : Type u} [BooleanAlgebra B] (a b : Bool) :
    ofBool (B := B) (a || b) = ofBool a ⊔ ofBool b := by
  cases a <;> cases b <;> simp

@[simp]
theorem ofBool_and {B : Type u} [BooleanAlgebra B] (a b : Bool) :
    ofBool (B := B) (a && b) = ofBool a ⊓ ofBool b := by
  cases a <;> cases b <;> simp

@[simp]
theorem ofBool_bool (b : Bool) : ofBool (B := Bool) b = b := by
  cases b <;> rfl

theorem ofBool_injective {B : Type u} [PartialOrder B] [BoundedOrder B] [Nontrivial B] :
    Function.Injective (ofBool (B := B)) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd h (by simp)
  · exact absurd h.symm (by simp)
  · rfl

/-- Canonical embedding of `BitString n = {0, 1}ⁿ` into `Fin n → B`. -/
@[expose] def ofBitString {B : Type u} [LE B] [BoundedOrder B] {n : ℕ}
    (A : BitString n) : Fin n → B :=
  fun i ↦ ofBool (A i)

@[simp]
theorem ofBitString_apply {B : Type u} [LE B] [BoundedOrder B] {n : ℕ}
    (A : BitString n) (i : Fin n) :
    ofBitString (B := B) A i = ofBool (A i) := rfl

@[simp]
theorem ofBitString_bool {n : ℕ} (A : BitString n) :
    ofBitString (B := Bool) A = A := by
  ext i
  exact ofBool_bool (A i)

/-- Polarized literal `zᵃ` (Eq. 8): `z` when `a = true` (`1`) and `zᶜ` when `a = false` (`0`). -/
@[expose] def literal {B : Type u} [Compl B] (z : B) (a : Bool) : B :=
  if a then z else zᶜ

@[simp]
theorem literal_true {B : Type u} [Compl B] (z : B) : literal z true = z := rfl

@[simp]
theorem literal_false {B : Type u} [Compl B] (z : B) : literal z false = zᶜ := rfl

@[simp]
theorem literal_ofBool {B : Type u} [BooleanAlgebra B] (a b : Bool) :
    literal (ofBool (B := B) a) b = ofBool (a == b) := by
  cases a <;> cases b <;> simp

theorem literal_inf_literal_of_ne {B : Type u} [BooleanAlgebra B] (z : B) {a b : Bool}
    (h : a ≠ b) : literal z a ⊓ literal z b = ⊥ := by
  cases a <;> cases b <;> simp_all

theorem literal_sup_literal_compl {B : Type u} [BooleanAlgebra B] (z : B) :
    literal z false ⊔ literal z true = ⊤ := by
  simp [sup_comm]

/-- Minterm `Z^A = ⋀_{j=1}^n Zⱼ^{Aⱼ}` of a vector `Z : Fin n → B` indexed by `A : BitString n`
(Eqs. 8–9). -/
def minterm {B : Type u} [BooleanAlgebra B] {n : ℕ} (Z : Fin n → B) (A : BitString n) : B :=
  Finset.univ.inf (fun j ↦ literal (Z j) (A j))

theorem minterm_le_literal {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (Z : Fin n → B) (A : BitString n) (j : Fin n) :
    minterm Z A ≤ literal (Z j) (A j) :=
  Finset.inf_le (Finset.mem_univ j)

theorem le_minterm_iff {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {x : B} {Z : Fin n → B} {A : BitString n} :
    x ≤ minterm Z A ↔ ∀ j, x ≤ literal (Z j) (A j) := by
  simp [minterm]

theorem minterm_zero {B : Type u} [BooleanAlgebra B] (Z : Fin 0 → B) (A : BitString 0) :
    minterm Z A = ⊤ := by
  simp [minterm]

theorem minterm_cons {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (z : B) (Z : Fin n → B) (a : Bool) (A : BitString n) :
    minterm (Fin.cons z Z) (Fin.cons a A) = literal z a ⊓ minterm Z A := by
  unfold minterm
  rw [Fin.univ_succ, Finset.inf_cons]
  simp only [Fin.cons_zero, Finset.inf_map]
  rfl

theorem minterm_inf_minterm_of_ne {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (Z : Fin n → B) {A₁ A₂ : BitString n} (h : A₁ ≠ A₂) :
    minterm Z A₁ ⊓ minterm Z A₂ = ⊥ := by
  have ⟨j, hj⟩ : ∃ j, A₁ j ≠ A₂ j := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  refine le_bot_iff.mp ?_
  calc
    minterm Z A₁ ⊓ minterm Z A₂
        ≤ literal (Z j) (A₁ j) ⊓ literal (Z j) (A₂ j) :=
          inf_le_inf (minterm_le_literal Z A₁ j) (minterm_le_literal Z A₂ j)
    _ = ⊥ := literal_inf_literal_of_ne (Z j) hj

theorem disjoint_minterm_of_ne {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (Z : Fin n → B) {A₁ A₂ : BitString n} (h : A₁ ≠ A₂) :
    Disjoint (minterm Z A₁) (minterm Z A₂) :=
  disjoint_iff.mpr (minterm_inf_minterm_of_ne Z h)

theorem sup_minterm_eq_top {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} (Z : Fin n → B), Finset.univ.sup (fun A : BitString n ↦ minterm Z A) = ⊤
  | 0, Z => by
      have hne : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext A
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim A Fin.elim0
      rw [hne, Finset.sup_singleton, minterm_zero]
  | n + 1, Z => by
      let Z0 := Z 0
      let Z' : Fin n → B := fun i ↦ Z i.succ
      have hZ : Z = Fin.cons Z0 Z' := by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hZ]
      have htop :
          (Finset.univ : Finset (BitString (n + 1))).sup
            (fun A ↦ minterm (Fin.cons Z0 Z') A) =
          (Finset.univ.sup (fun A : BitString n ↦
              minterm (Fin.cons Z0 Z') (Fin.cons true A))) ⊔
          (Finset.univ.sup (fun A : BitString n ↦
              minterm (Fin.cons Z0 Z') (Fin.cons false A))) := by
        apply le_antisymm
        · refine Finset.sup_le fun A _ ↦ ?_
          let A' : BitString n := fun i ↦ A i.succ
          have hA : A = Fin.cons (A 0) A' := by
            ext i
            refine Fin.cases rfl (fun _ ↦ rfl) i
          rw [hA]
          cases A 0
          · exact le_sup_of_le_right (Finset.le_sup (f := fun A : BitString n ↦
              minterm (Fin.cons Z0 Z') (Fin.cons false A)) (Finset.mem_univ A'))
          · exact le_sup_of_le_left (Finset.le_sup (f := fun A : BitString n ↦
              minterm (Fin.cons Z0 Z') (Fin.cons true A)) (Finset.mem_univ A'))
        · refine sup_le ?_ ?_
          · refine Finset.sup_le fun A _ ↦ ?_
            exact Finset.le_sup (s := (Finset.univ : Finset (BitString (n + 1))))
              (f := fun A₁ ↦ minterm (Fin.cons Z0 Z') A₁) (b := Fin.cons true A)
              (Finset.mem_univ _)
          · refine Finset.sup_le fun A _ ↦ ?_
            exact Finset.le_sup (s := (Finset.univ : Finset (BitString (n + 1))))
              (f := fun A₁ ↦ minterm (Fin.cons Z0 Z') A₁) (b := Fin.cons false A)
              (Finset.mem_univ _)
      rw [htop]
      simp_rw [minterm_cons, ← finset_inf_sup_left]
      rw [sup_minterm_eq_top Z', inf_top_eq, inf_top_eq]
      simp

@[simp]
theorem minterm_ofBitString_self {B : Type u} [BooleanAlgebra B] {n : ℕ} (A : BitString n) :
    minterm (ofBitString (B := B) A) A = ⊤ := by
  unfold minterm
  rw [Finset.inf_eq_top_iff]
  intro j _
  simp

theorem minterm_ofBitString {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (A₁ A₂ : BitString n) :
    minterm (ofBitString (B := B) A₁) A₂ = if A₁ = A₂ then ⊤ else ⊥ := by
  split_ifs with h
  · subst h
    exact minterm_ofBitString_self A₁
  · have := minterm_inf_minterm_of_ne (ofBitString (B := B) A₁) h
    rwa [minterm_ofBitString_self, top_inf_eq] at this

/-- Coordinate recovery from minterms: `Z u = ⋁_{A : A u = true} Z^A`. -/
theorem sup_minterm_eq_coord {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (Z : Fin n → B) (u : Fin n) :
    (Finset.univ.filter (fun A : BitString n ↦ A u = true)).sup (fun A ↦ minterm Z A) = Z u := by
  apply le_antisymm
  · refine Finset.sup_le fun A hA ↦ ?_
    have hu : A u = true := (Finset.mem_filter.mp hA).2
    simpa [hu] using minterm_le_literal Z A u
  · calc
      Z u = Z u ⊓ ⊤ := (inf_top_eq _).symm
      _ = Z u ⊓ Finset.univ.sup (fun A : BitString n ↦ minterm Z A) := by
            rw [sup_minterm_eq_top]
      _ = Finset.univ.sup (fun A : BitString n ↦ Z u ⊓ minterm Z A) :=
            finset_inf_sup_left _ _ _
      _ ≤ (Finset.univ.filter (fun A : BitString n ↦ A u = true)).sup (fun A ↦ minterm Z A) := by
            refine Finset.sup_le fun A _ ↦ ?_
            cases hAu : A u
            · have hle : Z u ⊓ minterm Z A ≤ Z u ⊓ (Z u)ᶜ :=
                inf_le_inf_left (Z u) (by simpa [hAu] using minterm_le_literal Z A u)
              rw [inf_compl_eq_bot] at hle
              exact hle.trans bot_le
            · refine inf_le_right.trans ?_
              exact Finset.le_sup (f := fun A ↦ minterm Z A)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAu⟩)

/-- Minterm `Z^A = ⋀_{j=1}^n Zⱼ^{Aⱼ}` splits across any subset `M ⊆ Fin n` and its complement. -/
theorem minterm_split {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (M : Finset (Fin n)) (Z : Fin n → B) (A : BitString n) :
    minterm Z A =
      M.inf (fun j ↦ literal (Z j) (A j)) ⊓ Mᶜ.inf (fun j ↦ literal (Z j) (A j)) := by
  unfold minterm
  have hpart : (Finset.univ : Finset (Fin n)) = M ∪ Mᶜ := (Finset.union_compl M).symm
  rw [hpart, Finset.inf_union]

/-- Factor out coordinate `j` from a minterm `Z^A`. -/
theorem minterm_eq_literal_inf_erase {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (Z : Fin n → B) (A : BitString n) (j : Fin n) :
    minterm Z A =
      literal (Z j) (A j) ⊓ (Finset.univ.erase j).inf (fun i ↦ literal (Z i) (A i)) := by
  conv_lhs =>
    unfold minterm
    rw [← Finset.insert_erase (Finset.mem_univ j), Finset.inf_insert]

/-! ### Syntactic Boolean expressions and Minterm Canonical Form (Eq. 7) -/

/-- Syntactic Boolean expressions in `n` variables with constants from a Boolean algebra `B`. -/
inductive BoolExpr (B : Type u) (n : ℕ) : Type u
  | const (c : B) : BoolExpr B n
  | var (i : Fin n) : BoolExpr B n
  | sup (e₁ e₂ : BoolExpr B n) : BoolExpr B n
  | inf (e₁ e₂ : BoolExpr B n) : BoolExpr B n
  | compl (e : BoolExpr B n) : BoolExpr B n

/-- Evaluate a syntactic Boolean expression at a vector `Z : Fin n → B`. -/
@[expose] def BoolExpr.eval {B : Type u} [BooleanAlgebra B] {n : ℕ} :
    BoolExpr B n → (Fin n → B) → B
  | .const c, _ => c
  | .var i, Z => Z i
  | .sup e₁ e₂, Z => e₁.eval Z ⊔ e₂.eval Z
  | .inf e₁ e₂, Z => e₁.eval Z ⊓ e₂.eval Z
  | .compl e, Z => (e.eval Z)ᶜ

@[simp]
theorem BoolExpr.eval_const {B : Type u} [BooleanAlgebra B] {n : ℕ} (c : B) (Z : Fin n → B) :
    (BoolExpr.const c).eval Z = c := rfl

@[simp]
theorem BoolExpr.eval_var {B : Type u} [BooleanAlgebra B] {n : ℕ} (i : Fin n) (Z : Fin n → B) :
    (BoolExpr.var i).eval Z = Z i := rfl

@[simp]
theorem BoolExpr.eval_sup {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (e₁ e₂ : BoolExpr B n) (Z : Fin n → B) :
    (e₁.sup e₂).eval Z = e₁.eval Z ⊔ e₂.eval Z := rfl

@[simp]
theorem BoolExpr.eval_inf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (e₁ e₂ : BoolExpr B n) (Z : Fin n → B) :
    (e₁.inf e₂).eval Z = e₁.eval Z ⊓ e₂.eval Z := rfl

@[simp]
theorem BoolExpr.eval_compl {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (e : BoolExpr B n) (Z : Fin n → B) :
    e.compl.eval Z = (e.eval Z)ᶜ := rfl

/-- Minterm Canonical Form (MCF, Eq. 7) built from a table of discriminants
`d : BitString n → B`: `⋁_{A ∈ {0,1}ⁿ} d(A) ∧ Z^A`. -/
def mcf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d : BitString n → B) (Z : Fin n → B) : B :=
  Finset.univ.sup (fun A : BitString n ↦ d A ⊓ minterm Z A)

/-- The discriminants of `mcf d` are recovered by evaluating at the corners `ofBitString A`. -/
@[simp]
theorem mcf_ofBitString {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d : BitString n → B) (A : BitString n) :
    mcf d (ofBitString A) = d A := by
  unfold mcf
  apply le_antisymm
  · refine Finset.sup_le fun A' _ ↦ ?_
    rw [minterm_ofBitString]
    split_ifs with h
    · subst h
      simp
    · simp
  · calc
      d A = d A ⊓ minterm (ofBitString A) A := by simp
      _ ≤ Finset.univ.sup (fun A' : BitString n ↦ d A' ⊓ minterm (ofBitString A) A') :=
            Finset.le_sup (f := fun A' ↦ d A' ⊓ minterm (ofBitString A) A') (Finset.mem_univ A)

theorem mcf_sup {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d₁ d₂ : BitString n → B) (Z : Fin n → B) :
    mcf d₁ Z ⊔ mcf d₂ Z = mcf (fun A ↦ d₁ A ⊔ d₂ A) Z := by
  unfold mcf
  rw [← finset_sup_sup_distrib]
  refine Finset.sup_congr rfl fun A _ ↦ ?_
  exact (inf_sup_right _ _ _).symm

theorem mcf_inf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d₁ d₂ : BitString n → B) (Z : Fin n → B) :
    mcf d₁ Z ⊓ mcf d₂ Z = mcf (fun A ↦ d₁ A ⊓ d₂ A) Z := by
  unfold mcf
  rw [finset_sup_inf_right]
  simp_rw [finset_inf_sup_left]
  apply le_antisymm
  · refine Finset.sup_le fun A₁ _ ↦ Finset.sup_le fun A₂ _ ↦ ?_
    by_cases h : A₁ = A₂
    · subst h
      calc
        (d₁ A₁ ⊓ minterm Z A₁) ⊓ (d₂ A₁ ⊓ minterm Z A₁)
            = (d₁ A₁ ⊓ d₂ A₁) ⊓ minterm Z A₁ := by
                rw [inf_inf_inf_comm, inf_idem]
        _ ≤ Finset.univ.sup (fun A ↦ (d₁ A ⊓ d₂ A) ⊓ minterm Z A) :=
              Finset.le_sup (f := fun A ↦ (d₁ A ⊓ d₂ A) ⊓ minterm Z A) (Finset.mem_univ A₁)
    · have hbot :
          (d₁ A₁ ⊓ minterm Z A₁) ⊓ (d₂ A₂ ⊓ minterm Z A₂) = ⊥ := by
        rw [inf_inf_inf_comm, minterm_inf_minterm_of_ne Z h, inf_bot_eq]
      rw [hbot]
      exact bot_le
  · refine Finset.sup_le fun A _ ↦ ?_
    calc
      (d₁ A ⊓ d₂ A) ⊓ minterm Z A
          = (d₁ A ⊓ minterm Z A) ⊓ (d₂ A ⊓ minterm Z A) := by
              rw [inf_inf_inf_comm, inf_idem]
      _ ≤ Finset.univ.sup (fun A₂ ↦ (d₁ A ⊓ minterm Z A) ⊓ (d₂ A₂ ⊓ minterm Z A₂)) :=
            Finset.le_sup (f := fun A₂ ↦ (d₁ A ⊓ minterm Z A) ⊓ (d₂ A₂ ⊓ minterm Z A₂))
              (Finset.mem_univ A)
      _ ≤ Finset.univ.sup (fun A₁ ↦ Finset.univ.sup
            (fun A₂ ↦ (d₁ A₁ ⊓ minterm Z A₁) ⊓ (d₂ A₂ ⊓ minterm Z A₂))) :=
            Finset.le_sup (f := fun A₁ ↦ Finset.univ.sup
              (fun A₂ ↦ (d₁ A₁ ⊓ minterm Z A₁) ⊓ (d₂ A₂ ⊓ minterm Z A₂))) (Finset.mem_univ A)

theorem mcf_const {B : Type u} [BooleanAlgebra B] {n : ℕ} (c : B) (Z : Fin n → B) :
    mcf (fun _ ↦ c) Z = c := by
  unfold mcf
  rw [← finset_inf_sup_left, sup_minterm_eq_top, inf_top_eq]

theorem mcf_compl {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d : BitString n → B) (Z : Fin n → B) :
    (mcf d Z)ᶜ = mcf (fun A ↦ (d A)ᶜ) Z := by
  symm
  apply eq_compl_iff_isCompl.mpr
  constructor
  · rw [disjoint_iff, mcf_inf]
    have : (fun A ↦ (d A)ᶜ ⊓ d A) = fun _ ↦ (⊥ : B) := by
      ext A
      exact compl_inf_eq_bot
    rw [this, mcf_const]
  · rw [codisjoint_iff, mcf_sup]
    have : (fun A ↦ (d A)ᶜ ⊔ d A) = fun _ ↦ (⊤ : B) := by
      ext A
      exact compl_sup_eq_top
    rw [this, mcf_const]

theorem mcf_symmDiff {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d₁ d₂ : BitString n → B) (Z : Fin n → B) :
    symmDiff (mcf d₁ Z) (mcf d₂ Z) = mcf (fun A ↦ symmDiff (d₁ A) (d₂ A)) Z := by
  simp only [symmDiff_def, sdiff_eq, mcf_compl, mcf_inf, mcf_sup]

theorem mcf_bihimp {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d₁ d₂ : BitString n → B) (Z : Fin n → B) :
    bihimp (mcf d₁ Z) (mcf d₂ Z) = mcf (fun A ↦ bihimp (d₁ A) (d₂ A)) Z := by
  simp only [bihimp_eq', mcf_compl, mcf_inf, mcf_sup]

/-- Lower bound for each term of the Minterm Canonical Form. -/
theorem le_mcf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d : BitString n → B) (Z : Fin n → B) (A : BitString n) :
    d A ⊓ minterm Z A ≤ mcf d Z :=
  Finset.le_sup (f := fun A' ↦ d A' ⊓ minterm Z A') (Finset.mem_univ A)

/-- Upper bound characterization for the Minterm Canonical Form. -/
theorem mcf_le_iff {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {d : BitString n → B} {Z : Fin n → B} {x : B} :
    mcf d Z ≤ x ↔ ∀ A : BitString n, d A ⊓ minterm Z A ≤ x := by
  unfold mcf
  simp

/-- Distributivity of meet over `mcf`. -/
theorem inf_mcf_left {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (x : B) (d : BitString n → B) (Z : Fin n → B) :
    x ⊓ mcf d Z = Finset.univ.sup (fun A : BitString n ↦ x ⊓ (d A ⊓ minterm Z A)) :=
  finset_inf_sup_left x Finset.univ (fun A ↦ d A ⊓ minterm Z A)

/-- An MCF vanishes whenever all of its discriminants vanish. -/
theorem mcf_eq_bot_of_forall {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {d : BitString n → B} (h : ∀ A : BitString n, d A = ⊥) (Z : Fin n → B) :
    mcf d Z = ⊥ := by
  rw [← le_bot_iff, mcf_le_iff]
  intro A
  rw [h A, bot_inf_eq]

/-- A function `g : (Fin n → B) → B` is a *Boolean function* over `B` iff it equals its Minterm
Canonical Form (Eq. 7). -/
def IsBooleanFunc {B : Type u} [BooleanAlgebra B] {n : ℕ} (g : (Fin n → B) → B) : Prop :=
  ∀ Z : Fin n → B, g Z = mcf (fun A ↦ g (ofBitString A)) Z

/-- Characterization of `IsBooleanFunc` without unfolding the definition across modules. -/
theorem isBooleanFunc_iff {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin n → B) → B} :
    IsBooleanFunc g ↔ ∀ Z : Fin n → B, g Z = mcf (fun A ↦ g (ofBitString A)) Z :=
  Iff.rfl

theorem isBooleanFunc_mcf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (d : BitString n → B) : IsBooleanFunc (mcf d) := by
  intro Z
  simp_rw [mcf_ofBitString]

theorem IsBooleanFunc.eq_mcf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (Z : Fin n → B) :
    g Z = mcf (fun A ↦ g (ofBitString A)) Z :=
  hg Z

theorem IsBooleanFunc.ext_ofBitString {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g₁ g₂ : (Fin n → B) → B} (h₁ : IsBooleanFunc g₁) (h₂ : IsBooleanFunc g₂)
    (h : ∀ A : BitString n, g₁ (ofBitString A) = g₂ (ofBitString A)) :
    g₁ = g₂ := by
  ext Z
  rw [h₁ Z, h₂ Z]
  simp_rw [h]

theorem isBooleanFunc_const {B : Type u} [BooleanAlgebra B] {n : ℕ} (c : B) :
    IsBooleanFunc (fun _ : Fin n → B ↦ c) := by
  intro Z
  exact (mcf_const c Z).symm

theorem isBooleanFunc_var {B : Type u} [BooleanAlgebra B] {n : ℕ} (i : Fin n) :
    IsBooleanFunc (fun Z : Fin n → B ↦ Z i) := by
  intro Z
  dsimp only
  unfold mcf
  rw [← sup_minterm_eq_coord Z i]
  apply le_antisymm
  · refine Finset.sup_le fun A hA ↦ ?_
    have hi : A i = true := (Finset.mem_filter.mp hA).2
    calc
      minterm Z A = ofBool (A i) ⊓ minterm Z A := by simp [hi]
      _ ≤ Finset.univ.sup (fun A' ↦ ofBool (A' i) ⊓ minterm Z A') :=
            Finset.le_sup (f := fun A' ↦ ofBool (A' i) ⊓ minterm Z A') (Finset.mem_univ A)
  · refine Finset.sup_le fun A _ ↦ ?_
    cases hAi : A i
    · simp [hAi]
    · simpa [hAi] using Finset.le_sup (f := fun A' ↦ minterm Z A')
        (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAi⟩)

theorem IsBooleanFunc.sup {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g₁ g₂ : (Fin n → B) → B} (h₁ : IsBooleanFunc g₁) (h₂ : IsBooleanFunc g₂) :
    IsBooleanFunc (fun Z ↦ g₁ Z ⊔ g₂ Z) := by
  intro Z
  dsimp only
  rw [h₁ Z, h₂ Z, mcf_sup]

theorem IsBooleanFunc.inf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g₁ g₂ : (Fin n → B) → B} (h₁ : IsBooleanFunc g₁) (h₂ : IsBooleanFunc g₂) :
    IsBooleanFunc (fun Z ↦ g₁ Z ⊓ g₂ Z) := by
  intro Z
  dsimp only
  rw [h₁ Z, h₂ Z, mcf_inf]

theorem IsBooleanFunc.compl {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g) :
    IsBooleanFunc (fun Z ↦ (g Z)ᶜ) := by
  intro Z
  dsimp only
  rw [hg Z, mcf_compl]

theorem IsBooleanFunc.symmDiff {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g₁ g₂ : (Fin n → B) → B} (h₁ : IsBooleanFunc g₁) (h₂ : IsBooleanFunc g₂) :
    IsBooleanFunc (fun Z ↦ symmDiff (g₁ Z) (g₂ Z)) := by
  intro Z
  dsimp only
  rw [h₁ Z, h₂ Z, mcf_symmDiff]

theorem IsBooleanFunc.bihimp {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g₁ g₂ : (Fin n → B) → B} (h₁ : IsBooleanFunc g₁) (h₂ : IsBooleanFunc g₂) :
    IsBooleanFunc (fun Z ↦ bihimp (g₁ Z) (g₂ Z)) := by
  intro Z
  dsimp only
  rw [h₁ Z, h₂ Z, mcf_bihimp]

/-- Boole–Shannon / Minterm Canonical Form theorem (Eq. 7): every syntactic Boolean expression
defines a Boolean function equal to its Minterm Canonical Form. -/
theorem BoolExpr.eval_isBooleanFunc {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (e : BoolExpr B n) : IsBooleanFunc e.eval := by
  induction e with
  | const c => exact isBooleanFunc_const c
  | var i => exact isBooleanFunc_var i
  | sup e₁ e₂ ih₁ ih₂ => exact ih₁.sup ih₂
  | inf e₁ e₂ ih₁ ih₂ => exact ih₁.inf ih₂
  | compl e ih => exact ih.compl

private def literalExpr {B : Type u} {n : ℕ} (i : Fin n) (a : Bool) : BoolExpr B n :=
  if a then .var i else .compl (.var i)

private def mintermExprList {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (A : BitString n) : List (Fin n) → BoolExpr B n
  | [] => .const ⊤
  | i :: l => .inf (literalExpr i (A i)) (mintermExprList A l)

private theorem eval_mintermExprList {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (A : BitString n) (Z : Fin n → B) :
    ∀ l : List (Fin n),
      (mintermExprList A l).eval Z = l.toFinset.inf (fun j ↦ literal (Z j) (A j))
  | [] => by simp [mintermExprList]
  | i :: l => by
      simp only [mintermExprList, BoolExpr.eval_inf, eval_mintermExprList A Z l,
        List.toFinset_cons, Finset.inf_insert]
      congr 1
      cases A i <;> rfl

private def supExprList {B : Type u} [BooleanAlgebra B] {n : ℕ} :
    List (BoolExpr B n) → BoolExpr B n
  | [] => .const ⊥
  | e :: l => .sup e (supExprList l)

private theorem eval_supExprList {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (Z : Fin n → B) :
    ∀ l : List (BoolExpr B n),
      (supExprList l).eval Z = l.foldr (fun e acc ↦ e.eval Z ⊔ acc) ⊥
  | [] => rfl
  | e :: l => by
      simp only [supExprList, BoolExpr.eval_sup, eval_supExprList Z l, List.foldr_cons]

/-- Exact equivalence between semantic Boolean functions (`IsBooleanFunc`) and functions
expressible by a syntactic Boolean expression `BoolExpr B n`. -/
theorem isBooleanFunc_iff_exists_boolExpr {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) :
    IsBooleanFunc g ↔ ∃ e : BoolExpr B n, g = e.eval := by
  constructor
  · intro hg
    let As : List (BitString n) := Finset.univ.toList
    let e : BoolExpr B n :=
      supExprList (As.map fun A ↦
        .inf (.const (g (ofBitString A))) (mintermExprList A (List.finRange n)))
    refine ⟨e, ?_⟩
    ext Z
    rw [hg Z, eval_supExprList]
    have hmin : ∀ A : BitString n,
        (mintermExprList A (List.finRange n)).eval Z = minterm Z A := by
      intro A
      rw [eval_mintermExprList]
      unfold minterm
      congr 1
      ext j
      simp
    have hfold : ∀ l : List (BitString n),
        (l.map fun A ↦
          BoolExpr.inf (.const (g (ofBitString A))) (mintermExprList A (List.finRange n))).foldr
          (fun e' acc ↦ e'.eval Z ⊔ acc) ⊥ =
        l.toFinset.sup (fun A ↦ g (ofBitString A) ⊓ minterm Z A) := by
      intro l
      induction l with
      | nil => simp
      | cons A t ih =>
          simp only [List.map_cons, List.foldr_cons, BoolExpr.eval_inf, BoolExpr.eval_const,
            hmin A, ih, List.toFinset_cons, Finset.sup_insert]
    rw [hfold As]
    unfold mcf
    congr 1
    ext A
    simp [As]
  · rintro ⟨e, rfl⟩
    exact e.eval_isBooleanFunc

/-- Every two-valued function `BitString n → Bool` is automatically a Boolean function. -/
theorem isBooleanFunc_bool {n : ℕ} (g : BitString n → Bool) :
    IsBooleanFunc g := by
  intro Z
  unfold mcf
  have hself : minterm Z Z = true := by
    simpa using minterm_ofBitString_self (B := Bool) Z
  apply le_antisymm
  · calc
      g Z = g (ofBitString Z) ⊓ minterm Z Z := by simp [hself]
      _ ≤ Finset.univ.sup (fun A : BitString n ↦ g (ofBitString A) ⊓ minterm Z A) :=
            Finset.le_sup (f := fun A ↦ g (ofBitString A) ⊓ minterm Z A) (Finset.mem_univ Z)
  · refine Finset.sup_le fun A _ ↦ ?_
    have hm : minterm Z A = if Z = A then true else false := by
      simpa using minterm_ofBitString (B := Bool) Z A
    rw [hm]
    split_ifs with h
    · subst h
      simp
    · simp

/-- Partial substitution in the first variable preserves `IsBooleanFunc`. -/
theorem IsBooleanFunc.fixHead {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin (n + 1) → B) → B} (hg : IsBooleanFunc g) (c : Bool) :
    IsBooleanFunc (fun Z : Fin n → B ↦ g (Fin.cons (ofBool c) Z)) := by
  intro Z
  dsimp only
  rw [hg (Fin.cons (ofBool c) Z)]
  unfold mcf
  apply le_antisymm
  · refine Finset.sup_le fun A _ ↦ ?_
    let A' : BitString n := fun i ↦ A i.succ
    have hA : A = Fin.cons (A 0) A' := by
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hA, minterm_cons, literal_ofBool]
    cases hEq : (c == A 0)
    · simp
    · have hc : A 0 = c := (beq_iff_eq.mp hEq).symm
      rw [hc, ofBool_true, top_inf_eq]
      have hof : ofBitString (B := B) (Fin.cons c A') = Fin.cons (ofBool c) (ofBitString A') := by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      dsimp only
      rw [hof]
      exact Finset.le_sup
        (f := fun A'' : BitString n ↦ g (Fin.cons (ofBool c) (ofBitString A'')) ⊓ minterm Z A'')
        (Finset.mem_univ A')
  · refine Finset.sup_le fun A' _ ↦ ?_
    have hof : Fin.cons (ofBool c) (ofBitString (B := B) A') = ofBitString (Fin.cons c A') := by
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    dsimp only
    rw [hof]
    have hm : minterm (Fin.cons (ofBool c) Z) (Fin.cons c A') = minterm Z A' := by
      rw [minterm_cons, literal_ofBool]
      simp
    rw [← hm]
    exact Finset.le_sup (s := (Finset.univ : Finset (BitString (n + 1))))
      (f := fun A ↦ g (ofBitString A) ⊓ minterm (Fin.cons (ofBool c) Z) A)
      (b := Fin.cons c A') (Finset.mem_univ _)

/-! ### Finite atomic Boolean algebras: cardinality and generator counts (Section 1) -/

/-- The type of atoms of a Boolean algebra `B`. -/
abbrev Atom (B : Type u) [Preorder B] [OrderBot B] : Type u :=
  {a : B // IsAtom a}

/-- Every finite Boolean algebra has cardinality `2 ^ |Atom B|` (Section 1). -/
theorem card_eq_two_pow_card_atoms (B : Type u) [Fintype B] [BooleanAlgebra B]
    [DecidablePred (IsAtom (α := B))] :
    Fintype.card B = 2 ^ Fintype.card (Atom B) := by
  classical
  let _ : CompleteAtomicBooleanAlgebra B := Fintype.toCompleteAtomicBooleanAlgebra B
  let e : B ≃ Set (Atom B) := CompleteAtomicBooleanAlgebra.toSetOfIsAtom.toEquiv
  rw [Fintype.card_congr e, Fintype.card_set]

/-- Every element of a finite Boolean algebra is the finite supremum of the atoms below it. -/
theorem eq_sup_atoms_le {B : Type u} [Fintype B] [BooleanAlgebra B] (x : B)
    [DecidablePred (IsAtom (α := B))] [DecidableRel ((· ≤ ·) : B → B → Prop)] :
    x = (Finset.univ.filter (fun T : Atom B ↦ T.val ≤ x)).sup Subtype.val := by
  classical
  let _ : CompleteAtomicBooleanAlgebra B := Fintype.toCompleteAtomicBooleanAlgebra B
  have hsup : sSup {a : B | IsAtom a ∧ a ≤ x} = x := sSup_atoms_le_eq x
  conv_lhs => rw [← hsup]
  apply le_antisymm
  · refine sSup_le fun a ha ↦ ?_
    exact Finset.le_sup (s := Finset.univ.filter (fun T : Atom B ↦ T.val ≤ x))
      (f := Subtype.val) (b := ⟨a, ha.1⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩)
  · refine Finset.sup_le fun T hT ↦ ?_
    exact le_sSup ⟨T.prop, (Finset.mem_filter.mp hT).2⟩

/-- Atom-wise decision of `a ≤ b ⊔ c` in a Boolean algebra. -/
theorem atom_le_sup_iff {B : Type u} [BooleanAlgebra B] {a b c : B} (ha : IsAtom a) :
    a ≤ b ⊔ c ↔ a ≤ b ∨ a ≤ c := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have h1 : Disjoint a b := ha.not_le_iff_disjoint.mp hnot.1
    have h2 : Disjoint a c := ha.not_le_iff_disjoint.mp hnot.2
    have h3 : Disjoint a (b ⊔ c) := h1.sup_right h2
    exact ha.ne_bot (disjoint_self.mp (h3.mono_right h))
  · rintro (hb | hc)
    · exact hb.trans le_sup_left
    · exact hc.trans le_sup_right

/-- Atom-wise decision of `a ≤ Finset.sup s f` in a Boolean algebra. -/
theorem atom_le_finset_sup_iff {B : Type u} [BooleanAlgebra B] {ι : Type*}
    {a : B} (ha : IsAtom a) (s : Finset ι) (f : ι → B) :
    a ≤ s.sup f ↔ ∃ i ∈ s, a ≤ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [ha.ne_bot]
  | @insert j s hj ih =>
      rw [Finset.sup_insert, atom_le_sup_iff ha, ih]
      simp

/-- Atom-wise decision of `a ≤ xᶜ` in a Boolean algebra. -/
private theorem atom_le_compl_iff {B : Type u} [BooleanAlgebra B] {a x : B} (ha : IsAtom a) :
    a ≤ xᶜ ↔ ¬ a ≤ x := by
  rw [le_compl_iff_disjoint_right, ← ha.not_le_iff_disjoint]

/-- Atom-wise decision of `a ≤ minterm Z A` in a Boolean algebra: an atom lies below `Z^A` iff
for every coordinate `j`, `A j = true ↔ a ≤ Z j`. -/
theorem atom_le_minterm_iff {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {a : B} (ha : IsAtom a) (Z : Fin n → B) (A : BitString n) :
    a ≤ minterm Z A ↔ ∀ j, (A j = true ↔ a ≤ Z j) := by
  rw [le_minterm_iff]
  refine forall_congr' fun j ↦ ?_
  cases hAj : A j
  · simp [atom_le_compl_iff ha]
  · simp

/-- Atom-wise evaluation of an MCF: an atom `a` lies below `mcf d Z` iff `a ≤ d A ∧ a ≤ Z^A`
for some corner `A`. -/
theorem atom_le_mcf_iff {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {a : B} (ha : IsAtom a) (d : BitString n → B) (Z : Fin n → B) :
    a ≤ mcf d Z ↔ ∃ A : BitString n, a ≤ d A ∧ a ≤ minterm Z A := by
  unfold mcf
  rw [atom_le_finset_sup_iff ha]
  simp [le_inf_iff]

/-- If a finite set `G` generates a finite Boolean algebra `B` (`closure G = ⊤`), then the number
of atoms of `B` is at most `2 ^ G.card` (Section 1 upper bound `N ≤ 2ⁿ`). -/
theorem card_atoms_le_two_pow_of_closure_eq_top {B : Type u} [Fintype B] [BooleanAlgebra B]
    (G : Finset B) [DecidablePred (IsAtom (α := B))]
    (hgen : BooleanSubalgebra.closure (G : Set B) = ⊤) :
    Fintype.card (Atom B) ≤ 2 ^ G.card := by
  classical
  let sig : Atom B → (G → Bool) := fun T g ↦ decide (T.val ≤ g.val)
  let L : BooleanSubalgebra B :=
    { carrier := {x : B | ∀ T₁ T₂ : Atom B, sig T₁ = sig T₂ → (T₁.val ≤ x ↔ T₂.val ≤ x)}
      supClosed' := by
        intro x hx y hy T₁ T₂ hsig
        rw [atom_le_sup_iff T₁.prop, atom_le_sup_iff T₂.prop, hx T₁ T₂ hsig, hy T₁ T₂ hsig]
      infClosed' := by
        intro x hx y hy T₁ T₂ hsig
        rw [le_inf_iff, le_inf_iff, hx T₁ T₂ hsig, hy T₁ T₂ hsig]
      bot_mem' := by
        intro T₁ T₂ _
        simp [T₁.prop.ne_bot, T₂.prop.ne_bot]
      compl_mem' := by
        intro x hx T₁ T₂ hsig
        rw [atom_le_compl_iff T₁.prop, atom_le_compl_iff T₂.prop, hx T₁ T₂ hsig] }
  have hGL : (G : Set B) ⊆ L := by
    intro g hg T₁ T₂ hsig
    have hg' := congr_fun hsig ⟨g, hg⟩
    simp only [sig, decide_eq_decide] at hg'
    exact hg'
  have htop : (⊤ : BooleanSubalgebra B) ≤ L := by
    rw [← hgen]
    exact BooleanSubalgebra.closure_le.mpr hGL
  have hinj : Function.Injective sig := by
    intro T₁ T₂ hsig
    have hmem : T₁.val ∈ L := htop trivial
    have hle : T₂.val ≤ T₁.val := (hmem T₁ T₂ hsig).mp le_rfl
    exact Subtype.ext ((T₁.prop.le_iff_eq T₂.prop.ne_bot).mp hle).symm
  calc
    Fintype.card (Atom B) ≤ Fintype.card (G → Bool) := Fintype.card_le_of_injective sig hinj
    _ = 2 ^ G.card := by simp

/-- Cardinality of `BitString n` is `2 ^ n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Every finite Boolean algebra with `N = |Atom B|` atoms can be generated by `n = Nat.clog 2 N`
generators (Section 1: `n` generators with `2ⁿ⁻¹ < N ≤ 2ⁿ` for `n ≥ 1`). -/
theorem exists_generators_card_clog (B : Type u) [Fintype B] [BooleanAlgebra B]
    [DecidablePred (IsAtom (α := B))] :
    ∃ G : Finset B, G.card ≤ Nat.clog 2 (Fintype.card (Atom B)) ∧
      BooleanSubalgebra.closure (G : Set B) = ⊤ := by
  classical
  let N := Fintype.card (Atom B)
  let n := Nat.clog 2 N
  have hle : N ≤ Fintype.card (BitString n) := by
    rw [card_bitString]
    exact Nat.le_pow_clog (by decide : 1 < 2) N
  obtain ⟨e, he⟩ := Function.Embedding.nonempty_of_card_le hle
  let emb : Atom B ↪ BitString n := ⟨e, he⟩
  let gen : Fin n → B := fun j ↦
    (Finset.univ.filter (fun T : Atom B ↦ emb T j = true)).sup Subtype.val
  let G : Finset B := Finset.univ.image gen
  refine ⟨G, ?_, ?_⟩
  · calc
      G.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  · rw [eq_top_iff]
    intro x _
    have hatom : ∀ T : Atom B, T.val ∈ BooleanSubalgebra.closure (G : Set B) := by
      intro T
      have hmin_eq : minterm gen (emb T) = T.val := by
        apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
        intro a ha
        let Ta : Atom B := ⟨a, ha⟩
        rw [atom_le_minterm_iff ha]
        have hgen_le : ∀ j, a ≤ gen j ↔ emb Ta j = true := by
          intro j
          rw [atom_le_finset_sup_iff ha]
          constructor
          · rintro ⟨T', hT', hle'⟩
            have hEq : Ta = T' :=
              Subtype.ext ((T'.prop.le_iff_eq ha.ne_bot).mp hle')
            simpa [hEq] using (Finset.mem_filter.mp hT').2
          · intro hj
            exact ⟨Ta, Finset.mem_filter.mpr ⟨Finset.mem_univ Ta, hj⟩, le_rfl⟩
        simp_rw [hgen_le]
        constructor
        · intro hall
          have hEq : emb Ta = emb T := by
            ext j
            exact Bool.eq_iff_iff.mpr (hall j).symm
          have hT : Ta = T := emb.injective hEq
          exact (congrArg Subtype.val hT).le
        · intro hle' j
          have hEq : Ta = T := Subtype.ext ((T.prop.le_iff_eq ha.ne_bot).mp hle')
          simp [hEq]
      rw [← hmin_eq]
      unfold minterm
      have hmem : ∀ j : Fin n, literal (gen j) (emb T j) ∈ BooleanSubalgebra.closure (G : Set B) :=
        fun j ↦ by
          have hgj : gen j ∈ BooleanSubalgebra.closure (G : Set B) :=
            BooleanSubalgebra.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen
              (Finset.mem_univ j)))
          cases emb T j
          · exact BooleanSubalgebra.compl_mem hgj
          · exact hgj
      have hfin : ∀ s : Finset (Fin n),
          s.inf (fun j ↦ literal (gen j) (emb T j)) ∈ BooleanSubalgebra.closure (G : Set B) := by
        intro s
        induction s using Finset.induction with
        | empty =>
            simp
        | @insert j s hj ih =>
            rw [Finset.inf_insert]
            exact (BooleanSubalgebra.closure (G : Set B)).inf_mem (hmem j) ih
      exact hfin Finset.univ
    rw [eq_sup_atoms_le x]
    have hsup : ∀ s : Finset (Atom B),
        s.sup Subtype.val ∈ BooleanSubalgebra.closure (G : Set B) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simp
      | @insert T s hT ih =>
          rw [Finset.sup_insert]
          exact (BooleanSubalgebra.closure (G : Set B)).sup_mem (hatom T) ih
    exact hsup _

/-- For `N ≥ 2` atoms, the minimum generator count `n = Nat.clog 2 N` satisfies `n ≥ 1` and
`2 ^ (n - 1) < N ≤ 2 ^ n` (Section 1). -/
theorem pow_pred_clog_lt_and_le {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Nat.clog 2 N ∧ 2 ^ (Nat.clog 2 N - 1) < N ∧ N ≤ 2 ^ Nat.clog 2 N := by
  have hpos : 1 ≤ Nat.clog 2 N := by
    have h1 : 0 < Nat.clog 2 N := Nat.clog_pos (by decide : 1 < 2) (by omega)
    omega
  refine ⟨hpos, ?_, Nat.le_pow_clog (by decide : 1 < 2) N⟩
  by_contra hle
  push Not at hle
  have hclog : Nat.clog 2 N ≤ Nat.clog 2 N - 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
  omega

/-! ### Free Boolean algebra `FB(X₁, …, Xₖ)` (Eq. 10) -/

/-- The free Boolean algebra `FB(X₁, …, Xₖ) = B_{2^{2^k}}` on `k` generators, realized canonically
as `Cslib.BooleanFunction k` (`BitString k → Bool`). -/
abbrev FreeBoolAlg (k : ℕ) : Type :=
  Cslib.BooleanFunction k

/-- The `j`-th generator `Xⱼ` of `FB(X₁, …, Xₖ)`. -/
@[expose] def freeGen (k : ℕ) (j : Fin k) : FreeBoolAlg k :=
  fun x ↦ x j

/-- Pointwise evaluation of generator `freeGen k j`. -/
theorem freeGen_apply (k : ℕ) (j : Fin k) (x : BitString k) : freeGen k j x = x j := by
  unfold freeGen
  rfl

/-- The atom `T_c` of `FB(X₁, …, Xₖ)` corresponding to `c ∈ {0, 1}ᵏ` (Eq. 10). -/
@[expose] def freeAtom (k : ℕ) (c : BitString k) : FreeBoolAlg k :=
  fun x ↦ decide (x = c)

/-- The minterm of the `k` generators `(X₁, …, Xₖ)` at `c` is literally `freeAtom k c` (Eq. 10). -/
theorem minterm_freeGen_eq_freeAtom (k : ℕ) (c : BitString k) :
    minterm (freeGen k) c = freeAtom k c := by
  ext x
  unfold minterm freeAtom
  have heval : ∀ (s : Finset (Fin k)) (f : Fin k → FreeBoolAlg k),
      (s.inf f) x = s.inf (fun j ↦ f j x) := by
    intro s f
    induction s using Finset.induction with
    | empty => rfl
    | @insert j s hj ih =>
        simp only [Finset.inf_insert, Pi.inf_apply, ih]
  rw [heval]
  cases h : decide (x = c)
  · have hne : x ≠ c := by simpa using h
    have ⟨j, hj⟩ : ∃ j, x j ≠ c j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hle : Finset.univ.inf (fun j ↦ literal (freeGen k j) (c j) x) ≤
        literal (freeGen k j) (c j) x := Finset.inf_le (Finset.mem_univ j)
    have hlit : literal (freeGen k j) (c j) x = false := by
      cases hcj : c j <;> cases hxj : x j <;> simp_all [freeGen]
    rw [hlit] at hle
    exact le_bot_iff.mp hle
  · have heq : x = c := by simpa using h
    subst heq
    change (Finset.univ.inf fun j ↦ literal (freeGen k j) (x j) x) = ⊤
    rw [Finset.inf_eq_top_iff]
    intro j _
    cases hxj : x j <;> simp [freeGen, hxj]

theorem isAtom_freeAtom (k : ℕ) (c : BitString k) : IsAtom (freeAtom k c) := by
  constructor
  · intro hbot
    have h := congr_fun hbot c
    simp [freeAtom] at h
  · intro f hlt
    ext x
    by_cases hxc : x = c
    · subst hxc
      by_contra hfx
      have hfx' : f x = true := by simpa using hfx
      have hge : freeAtom k x ≤ f := by
        intro y
        by_cases hy : y = x
        · subst hy
          simp [freeAtom, hfx']
        · simp [freeAtom, hy]
      exact not_le_of_gt hlt hge
    · have hle : f x ≤ freeAtom k c x := hlt.le x
      exact le_bot_iff.mp (by simpa [freeAtom, hxc] using hle)

theorem freeAtom_le_iff {k : ℕ} (c : BitString k) (f : FreeBoolAlg k) :
    freeAtom k c ≤ f ↔ f c = true := by
  constructor
  · intro h
    have hc := h c
    exact top_le_iff.mp (by simpa [freeAtom] using hc)
  · intro hf x
    by_cases hxc : x = c
    · subst hxc
      simp [freeAtom, hf]
    · simp [freeAtom, hxc]

theorem isAtom_freeBoolAlg_iff {k : ℕ} (f : FreeBoolAlg k) :
    IsAtom f ↔ ∃ c : BitString k, f = freeAtom k c := by
  constructor
  · intro hf
    have hne : f ≠ ⊥ := hf.ne_bot
    obtain ⟨c, hc⟩ : ∃ c, f c = true := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      have := hall x
      simpa using this
    refine ⟨c, ?_⟩
    have hle : freeAtom k c ≤ f := (freeAtom_le_iff c f).mpr hc
    exact ((hf.le_iff_eq (isAtom_freeAtom k c).ne_bot).mp hle).symm
  · rintro ⟨c, rfl⟩
    exact isAtom_freeAtom k c

/-- Equivalence between `BitString k` and the atoms of `FB(X₁, …, Xₖ)`. -/
noncomputable def freeAtomEquiv (k : ℕ) : BitString k ≃ Atom (FreeBoolAlg k) where
  toFun c := ⟨freeAtom k c, isAtom_freeAtom k c⟩
  invFun T := Classical.choose ((isAtom_freeBoolAlg_iff T.val).mp T.prop)
  left_inv c := by
    have hspec := Classical.choose_spec
      ((isAtom_freeBoolAlg_iff (freeAtom k c)).mp (isAtom_freeAtom k c))
    have hval := congr_fun hspec c
    exact (by simpa [freeAtom] using hval : c = _).symm
  right_inv T := by
    apply Subtype.ext
    exact (Classical.choose_spec ((isAtom_freeBoolAlg_iff T.val).mp T.prop)).symm

@[simp]
theorem freeAtomEquiv_apply (k : ℕ) (c : BitString k) :
    (freeAtomEquiv k c).val = freeAtom k c := by
  unfold freeAtomEquiv
  rfl

theorem card_atoms_freeBoolAlg (k : ℕ) [DecidablePred (IsAtom (α := FreeBoolAlg k))] :
    Fintype.card (Atom (FreeBoolAlg k)) = 2 ^ k := by
  rw [← Fintype.card_congr (freeAtomEquiv k), card_bitString]

theorem card_freeBoolAlg (k : ℕ) :
    Fintype.card (FreeBoolAlg k) = 2 ^ (2 ^ k) := by
  rw [Fintype.card_fun, Fintype.card_bool, card_bitString]

/-- The `k` generators `freeGen k` generate `FreeBoolAlg k`. -/
theorem closure_freeGen_eq_top (k : ℕ) :
    BooleanSubalgebra.closure (Set.range (freeGen k)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hatom :
      ∀ c : BitString k, freeAtom k c ∈ BooleanSubalgebra.closure (Set.range (freeGen k)) :=
    fun c ↦ by
      rw [← minterm_freeGen_eq_freeAtom]
      unfold minterm
      have hmem : ∀ j : Fin k,
          literal (freeGen k j) (c j) ∈ BooleanSubalgebra.closure (Set.range (freeGen k)) := by
        intro j
        have hj : freeGen k j ∈ BooleanSubalgebra.closure (Set.range (freeGen k)) :=
          BooleanSubalgebra.subset_closure ⟨j, rfl⟩
        cases c j
        · exact BooleanSubalgebra.compl_mem hj
        · exact hj
      have hfin : ∀ s : Finset (Fin k),
          s.inf (fun j ↦ literal (freeGen k j) (c j)) ∈
            BooleanSubalgebra.closure (Set.range (freeGen k)) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert j s hj ih =>
            rw [Finset.inf_insert]
            exact (BooleanSubalgebra.closure (Set.range (freeGen k))).inf_mem (hmem j) ih
      exact hfin Finset.univ
  have hf : f = (Finset.univ.filter (fun c : BitString k ↦ f c = true)).sup (freeAtom k) := by
    ext x
    have heval : ∀ (s : Finset (BitString k)),
        (s.sup (freeAtom k)) x = s.sup (fun c ↦ freeAtom k c x) := by
      intro s
      induction s using Finset.induction with
      | empty => rfl
      | @insert c s hc ih => simp only [Finset.sup_insert, Pi.sup_apply, ih]
    rw [heval]
    cases hfx : f x
    · symm
      change ((Finset.univ.filter (fun c : BitString k ↦ f c = true)).sup
        (fun c ↦ freeAtom k c x)) = ⊥
      rw [Finset.sup_eq_bot_iff]
      intro c hc
      have hfc : f c = true := (Finset.mem_filter.mp hc).2
      have hne : x ≠ c := by
        rintro rfl
        simp [hfx] at hfc
      simp [freeAtom, hne]
    · symm
      apply le_antisymm le_top
      calc
        true = freeAtom k x x := by simp [freeAtom]
        _ ≤ (Finset.univ.filter (fun c : BitString k ↦ f c = true)).sup
              (fun c ↦ freeAtom k c x) :=
              Finset.le_sup (f := fun c ↦ freeAtom k c x)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
  rw [hf]
  have hsup : ∀ s : Finset (BitString k),
      s.sup (freeAtom k) ∈ BooleanSubalgebra.closure (Set.range (freeGen k)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert c s hc ih =>
        rw [Finset.sup_insert]
        exact (BooleanSubalgebra.closure (Set.range (freeGen k))).sup_mem (hatom c) ih
  exact hsup _

/-- Pointwise lifting of a two-valued function `g₀ : BitString k → BitString n → Bool` to a
big Boolean function `g : (Fin n → FreeBoolAlg k) → FreeBoolAlg k` (Section 3.3, Eq. 6). -/
def liftToFreeBoolAlg {k n : ℕ} (g₀ : BitString k → BitString n → Bool)
    (Z : Fin n → FreeBoolAlg k) : FreeBoolAlg k :=
  fun x ↦ g₀ x (fun j ↦ Z j x)

@[simp]
theorem liftToFreeBoolAlg_apply {k n : ℕ} (g₀ : BitString k → BitString n → Bool)
    (Z : Fin n → FreeBoolAlg k) (x : BitString k) :
    liftToFreeBoolAlg g₀ Z x = g₀ x (fun j ↦ Z j x) := by
  unfold liftToFreeBoolAlg
  rfl

theorem liftToFreeBoolAlg_ofBitString {k n : ℕ} (g₀ : BitString k → BitString n → Bool)
    (A : BitString n) (x : BitString k) :
    liftToFreeBoolAlg g₀ (ofBitString A) x = g₀ x A := by
  simp only [liftToFreeBoolAlg_apply, ofBitString_apply]
  congr 1
  ext j
  cases A j <;> rfl

/-- Pointwise evaluation commutes with `minterm` in `FreeBoolAlg k`. -/
theorem minterm_freeBoolAlg_apply {k n : ℕ} (Z : Fin n → FreeBoolAlg k)
    (A : BitString n) (x : BitString k) :
    minterm Z A x = decide ((fun j ↦ Z j x) = A) := by
  unfold minterm
  have heval : ∀ (s : Finset (Fin n)) (f : Fin n → FreeBoolAlg k),
      (s.inf f) x = s.inf (fun j ↦ f j x) := by
    intro s f
    induction s using Finset.induction with
    | empty => rfl
    | @insert j s hj ih => simp only [Finset.inf_insert, Pi.inf_apply, ih]
  rw [heval]
  cases h : decide ((fun j ↦ Z j x) = A)
  · have hne : (fun j ↦ Z j x) ≠ A := by simpa using h
    have ⟨j, hj⟩ : ∃ j, Z j x ≠ A j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hle : Finset.univ.inf (fun j ↦ literal (Z j) (A j) x) ≤ literal (Z j) (A j) x :=
      Finset.inf_le (Finset.mem_univ j)
    have hlit : literal (Z j) (A j) x = false := by
      cases hAj : A j <;> cases hZj : Z j x <;> simp_all
    rw [hlit] at hle
    exact le_bot_iff.mp hle
  · have heq : (fun j ↦ Z j x) = A := by simpa using h
    change (Finset.univ.inf fun j ↦ literal (Z j) (A j) x) = ⊤
    rw [Finset.inf_eq_top_iff]
    intro j _
    have hZj : Z j x = A j := congr_fun heq j
    cases hAj : A j <;> simp [hZj, hAj]

/-- Every lifted two-valued function `g₀ : B₂ᵏ × B₂ⁿ → B₂` is a Boolean function over
`FB(X₁, …, Xₖ)` (Eq. 7). -/
theorem liftToFreeBoolAlg_isBooleanFunc {k n : ℕ} (g₀ : BitString k → BitString n → Bool) :
    IsBooleanFunc (liftToFreeBoolAlg g₀) := by
  intro Z
  ext x
  unfold mcf
  have heval : ∀ (s : Finset (BitString n)) (f : BitString n → FreeBoolAlg k),
      (s.sup f) x = s.sup (fun A ↦ f A x) := by
    intro s f
    induction s using Finset.induction with
    | empty => rfl
    | @insert A s hA ih => simp only [Finset.sup_insert, Pi.sup_apply, ih]
  rw [heval]
  have hof : ∀ A : BitString n, (fun j ↦ ofBitString (B := FreeBoolAlg k) A j x) = A := by
    intro A
    ext j
    simp only [ofBitString_apply]
    cases A j <;> rfl
  simp only [Pi.inf_apply, minterm_freeBoolAlg_apply, liftToFreeBoolAlg_apply, hof]
  apply le_antisymm
  · let A₀ : BitString n := fun j ↦ Z j x
    calc
      g₀ x A₀ = g₀ x A₀ ⊓ decide (A₀ = A₀) := by simp
      _ ≤ Finset.univ.sup (fun A ↦ g₀ x A ⊓ decide (A₀ = A)) :=
            Finset.le_sup (f := fun A ↦ g₀ x A ⊓ decide (A₀ = A)) (Finset.mem_univ A₀)
  · refine Finset.sup_le fun A _ ↦ ?_
    by_cases h : (fun j ↦ Z j x) = A
    · subst h
      simp
    · simp [h]

/-! ### Collapsed Boolean algebras (nullifying forbidden atoms; Fig. 1, §3.3, §5.1) -/

/-- The collapsed Boolean algebra obtained from a Boolean algebra `B` by enforcing the consistency
condition `c = ⊤` (equivalently nullifying `cᶜ = ⊥`), modeled canonically as the principal ideal
`{x : B | x ≤ c}` with top element `c` and relative complement `x ↦ c \ x`. -/
@[ext]
structure CollapsedAlg {B : Type u} [LE B] (c : B) : Type u where
  /-- The underlying element of the ambient Boolean algebra `B`. -/
  val : B
  /-- Proof that `val` lies below the consistency bound `c`. -/
  le_bound : val ≤ c

namespace CollapsedAlg

variable {B : Type u}

instance instDecidableEq [LE B] [DecidableEq B] (c : B) : DecidableEq (CollapsedAlg c) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) CollapsedAlg.ext_iff.symm

instance instFinite [LE B] [Finite B] (c : B) : Finite (CollapsedAlg c) :=
  Finite.of_injective CollapsedAlg.val (fun _ _ h ↦ CollapsedAlg.ext h)

instance instFintype [LE B] [Fintype B] (c : B) [DecidablePred (· ≤ c)] :
    Fintype (CollapsedAlg c) :=
  Fintype.ofEquiv {x : B // x ≤ c}
    { toFun := fun x ↦ ⟨x.val, x.prop⟩
      invFun := fun x ↦ ⟨x.val, x.le_bound⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instBooleanAlgebra [BooleanAlgebra B] (c : B) : BooleanAlgebra (CollapsedAlg c) where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := CollapsedAlg.ext (le_antisymm h₁ h₂)
  sup x y := ⟨x.val ⊔ y.val, sup_le x.le_bound y.le_bound⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, inf_le_left.trans x.le_bound⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨c, le_rfl⟩
  le_top x := x.le_bound
  bot := ⟨⊥, bot_le⟩
  bot_le _ := bot_le
  compl x := ⟨c \ x.val, sdiff_le⟩
  sdiff x y := ⟨x.val \ y.val, sdiff_le.trans x.le_bound⟩
  himp x y := ⟨(c \ x.val) ⊔ y.val, sup_le sdiff_le y.le_bound⟩
  inf_compl_le_bot x := by
    change x.val ⊓ (c \ x.val) ≤ ⊥
    simp
  top_le_sup_compl x := by
    change c ≤ x.val ⊔ (c \ x.val)
    rw [sup_sdiff_cancel_right x.le_bound]
  sdiff_eq x y := by
    apply CollapsedAlg.ext
    change x.val \ y.val = x.val ⊓ (c \ y.val)
    rw [sdiff_eq, sdiff_eq, ← inf_assoc, inf_eq_left.mpr x.le_bound]
  himp_eq x y := by
    apply CollapsedAlg.ext
    change (c \ x.val) ⊔ y.val = y.val ⊔ (c \ x.val)
    exact sup_comm _ _

@[simp]
theorem val_bot [BooleanAlgebra B] (c : B) : (⊥ : CollapsedAlg c).val = ⊥ := rfl

@[simp]
theorem val_top [BooleanAlgebra B] (c : B) : (⊤ : CollapsedAlg c).val = c := rfl

@[simp]
theorem val_sup [BooleanAlgebra B] {c : B} (x y : CollapsedAlg c) :
    (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp]
theorem val_inf [BooleanAlgebra B] {c : B} (x y : CollapsedAlg c) :
    (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp]
theorem val_compl [BooleanAlgebra B] {c : B} (x : CollapsedAlg c) :
    xᶜ.val = c \ x.val := rfl

@[simp]
theorem val_sdiff [BooleanAlgebra B] {c : B} (x y : CollapsedAlg c) :
    (x \ y).val = x.val \ y.val := rfl

theorem le_iff [BooleanAlgebra B] {c : B} {x y : CollapsedAlg c} :
    x ≤ y ↔ x.val ≤ y.val := Iff.rfl

theorem lt_iff [BooleanAlgebra B] {c : B} {x y : CollapsedAlg c} :
    x < y ↔ x.val < y.val := Iff.rfl

/-- Canonical Boolean algebra quotient projection `B ↠ CollapsedAlg c` sending `x ↦ x ⊓ c`. -/
def proj [BooleanAlgebra B] (c : B) (x : B) : CollapsedAlg c :=
  ⟨x ⊓ c, inf_le_right⟩

@[simp]
theorem val_proj [BooleanAlgebra B] (c x : B) : (proj c x).val = x ⊓ c := by
  unfold proj
  rfl

@[simp]
theorem proj_bot [BooleanAlgebra B] (c : B) : proj c ⊥ = ⊥ := by
  ext
  simp

@[simp]
theorem proj_top [BooleanAlgebra B] (c : B) : proj c ⊤ = ⊤ := by
  ext
  simp

@[simp]
theorem proj_self [BooleanAlgebra B] (c : B) : proj c c = ⊤ := by
  ext
  simp

@[simp]
theorem proj_compl_self [BooleanAlgebra B] (c : B) : proj c cᶜ = ⊥ := by
  ext
  simp

@[simp]
theorem proj_sup [BooleanAlgebra B] (c x y : B) :
    proj c (x ⊔ y) = proj c x ⊔ proj c y := by
  ext
  exact inf_sup_right x y c

@[simp]
theorem proj_inf [BooleanAlgebra B] (c x y : B) :
    proj c (x ⊓ y) = proj c x ⊓ proj c y := by
  ext
  simp only [val_proj, val_inf]
  ac_rfl

@[simp]
theorem proj_compl [BooleanAlgebra B] (c x : B) :
    proj c xᶜ = (proj c x)ᶜ := by
  ext
  simp only [val_proj, val_compl, sdiff_eq]
  rw [inf_comm, compl_inf, inf_sup_left, inf_compl_eq_bot, sup_bot_eq]

@[simp]
theorem proj_ofBool [BooleanAlgebra B] (c : B) (b : Bool) :
    proj c (ofBool b) = ofBool b := by
  cases b <;> simp

@[simp]
theorem proj_val [BooleanAlgebra B] {c : B} (x : CollapsedAlg c) :
    proj c x.val = x := by
  ext
  exact inf_eq_left.mpr x.le_bound

theorem proj_surjective [BooleanAlgebra B] (c : B) : Function.Surjective (proj c) :=
  fun x ↦ ⟨x.val, proj_val x⟩

theorem proj_eq_bot_iff [BooleanAlgebra B] {c x : B} :
    proj c x = ⊥ ↔ x ≤ cᶜ := by
  rw [CollapsedAlg.ext_iff, val_proj, val_bot, ← le_bot_iff, ← disjoint_iff_inf_le,
    ← le_compl_iff_disjoint_right]

theorem proj_eq_top_iff [BooleanAlgebra B] {c x : B} :
    proj c x = ⊤ ↔ c ≤ x := by
  rw [CollapsedAlg.ext_iff, val_proj, val_top, inf_eq_right]

theorem proj_finset_sup [BooleanAlgebra B] {ι : Type*} (c : B) (s : Finset ι) (f : ι → B) :
    proj c (s.sup f) = s.sup (fun i ↦ proj c (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sup_insert, proj_sup, ih]

theorem proj_finset_inf [BooleanAlgebra B] {ι : Type*} (c : B) (s : Finset ι) (f : ι → B) :
    proj c (s.inf f) = s.inf (fun i ↦ proj c (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.inf_insert, proj_inf, ih]

theorem proj_minterm [BooleanAlgebra B] {n : ℕ} (c : B) (Z : Fin n → B) (A : BitString n) :
    proj c (minterm Z A) = minterm (fun j ↦ proj c (Z j)) A := by
  unfold minterm
  rw [proj_finset_inf]
  refine Finset.inf_congr rfl fun j _ ↦ ?_
  cases A j <;> simp

/-- A Boolean function `g : (Fin n → B) → B` descends canonically to a Boolean function on the
collapsed algebra `CollapsedAlg c`. -/
def collapseFunc [BooleanAlgebra B] {n : ℕ} (c : B) (g : (Fin n → B) → B)
    (Z : Fin n → CollapsedAlg c) : CollapsedAlg c :=
  mcf (fun A ↦ proj c (g (ofBitString A))) Z

theorem collapseFunc_isBooleanFunc [BooleanAlgebra B] {n : ℕ}
    (c : B) (g : (Fin n → B) → B) :
    IsBooleanFunc (collapseFunc c g) :=
  isBooleanFunc_mcf _

@[simp]
theorem collapseFunc_ofBitString [BooleanAlgebra B] {n : ℕ}
    (c : B) (g : (Fin n → B) → B) (A : BitString n) :
    collapseFunc c g (ofBitString A) = proj c (g (ofBitString A)) :=
  mcf_ofBitString _ A

theorem collapseFunc_proj [BooleanAlgebra B] {n : ℕ}
    (c : B) {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (Z : Fin n → B) :
    collapseFunc c g (fun j ↦ proj c (Z j)) = proj c (g Z) := by
  rw [hg Z]
  unfold collapseFunc mcf
  rw [proj_finset_sup]
  refine Finset.sup_congr rfl fun A _ ↦ ?_
  rw [proj_inf, proj_minterm]

/-- Atoms of `CollapsedAlg c` are precisely the atoms of `B` lying below `c`. -/
theorem isAtom_iff [BooleanAlgebra B] {c : B} (x : CollapsedAlg c) :
    IsAtom x ↔ IsAtom x.val := by
  constructor
  · rintro ⟨hne, hlt⟩
    refine ⟨fun hbot ↦ hne (CollapsedAlg.ext hbot), fun y hy ↦ ?_⟩
    have hyc : y ≤ c := hy.le.trans x.le_bound
    exact congrArg CollapsedAlg.val (hlt ⟨y, hyc⟩ hy)
  · rintro ⟨hne, hlt⟩
    refine ⟨fun hbot ↦ hne (congrArg CollapsedAlg.val hbot), fun y hy ↦ ?_⟩
    exact CollapsedAlg.ext (hlt y.val hy)

/-- Equivalence between atoms of `CollapsedAlg c` and `{T : Atom B // T.val ≤ c}`. -/
def atomEquiv [BooleanAlgebra B] (c : B) :
    Atom (CollapsedAlg c) ≃ {T : Atom B // T.val ≤ c} where
  toFun a := ⟨⟨a.val.val, (isAtom_iff a.val).mp a.prop⟩, a.val.le_bound⟩
  invFun T := ⟨⟨T.val.val, T.prop⟩, (isAtom_iff ⟨T.val.val, T.prop⟩).mpr T.val.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem atomEquiv_apply_val [BooleanAlgebra B] (c : B) (a : Atom (CollapsedAlg c)) :
    (atomEquiv c a).val.val = a.val.val := by
  unfold atomEquiv
  rfl

/-- Cardinality of a collapsed finite Boolean algebra: `2 ^ |{T : Atom B | T ≤ c}|`. -/
theorem card_eq_two_pow [Fintype B] [BooleanAlgebra B] (c : B)
    [DecidablePred (IsAtom (α := B))] [DecidableRel ((· ≤ ·) : B → B → Prop)] :
    Fintype.card (CollapsedAlg c) =
      2 ^ (Finset.univ.filter (fun T : Atom B ↦ T.val ≤ c)).card := by
  classical
  rw [card_eq_two_pow_card_atoms, Fintype.card_congr (atomEquiv c), Fintype.card_subtype]

end CollapsedAlg

end Papers.arxiv_2302_09118
