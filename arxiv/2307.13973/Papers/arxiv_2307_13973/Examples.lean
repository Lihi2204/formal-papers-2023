module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Generalizing
   Weighted Path Orders", arXiv:2307.13973, https://arxiv.org/abs/2307.13973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13973.Defs
public import Papers.arxiv_2307_13973.GWPO
public import Papers.arxiv_2307_13973.SPO
public import Papers.arxiv_2307_13973.WPO

import Cslib.Foundations.Relation.Termination
import Mathlib.Tactic.FinCases

/-!
# Examples and Counterexamples for Generalized Weighted Path Orders

This module formalizes all five worked examples and Footnote 1 of Teppei Saito and Nao Hirokawa,
*Generalizing Weighted Path Orders* (`arXiv:2307.13973`), serving simultaneously as concrete
illustrations of `WPO`, `SPO`, and `GWPO` and as non-degenerate intended-domain witnesses for
the main theorems.

## Main results

- **Example 3 (`ex:wpo`, `main.tex:266-295`) and Example 12 (`ex:spo`, `main.tex:426-452`)**:
  `exWpo_rule1_wpo`, `exWpo_rule2_wpo`, `exWpo_terminating`, `exSpo_rule1_spo`,
  `exSpo_orients_trs`.
- **Example 10 (`main.tex:402-413`)**: `exDouble_not_strict_part` proving that `⊐` is not the
  strict part of `⊐∼`.
- **Example 17 (`ex:div`, `main.tex:508-541`)**: `exDiv_orients_all_rules`, `exDiv_terminating`,
  and `exDiv_not_simplyTerminating` for round-up division.
- **Example 18 (`ex:bits`, `main.tex:543-579`)**: `exBits_orients_all_rules`,
  `exBits_terminating`, and `exBits_not_simplyTerminating` for `Strategy_removed_AG01_#4.28`.
- **Footnote 1 (`main.tex:595-600`)**: `exInt_gwpo_chain` and `exInt_gwpo_not_terminating`
  showing loss of well-foundedness when extending linear interpretations to `ℤ`.
-/

public section

namespace Papers.arxiv_2307_13973

open FirstOrder FirstOrder.Language

/-! ### Examples 3 (`ex:wpo`) and 12 (`ex:spo`) -/

/-- Unary function symbols `{f, g, h}` for Examples `ex:wpo` and `ex:spo`. -/
inductive ExWpoSym : Type
  | f
  | g
  | h
  deriving DecidableEq

/-- Signature `{ f⁽¹⁾, g⁽¹⁾, h⁽¹⁾ }` for Examples `ex:wpo` and `ex:spo`. -/
@[expose]
def exWpoLang : Language.{0, 0} where
  Functions
    | 1 => ExWpoSym
    | _ => Empty
  Relations _ := Empty

/-- `exWpoLang` is a finite signature (3 unary symbols). -/
theorem exWpoLang_finite : Finite (FuncSym exWpoLang) := by
  have hfin : Finite ExWpoSym := by
    refine Finite.of_equiv (Fin 3) ?_
    exact
      { toFun := fun
          | ⟨0, _⟩ => ExWpoSym.f
          | ⟨1, _⟩ => ExWpoSym.g
          | ⟨2, _⟩ => ExWpoSym.h
        invFun := fun
          | ExWpoSym.f => ⟨0, by omega⟩
          | ExWpoSym.g => ⟨1, by omega⟩
          | ExWpoSym.h => ⟨2, by omega⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by cases s <;> rfl }
  refine Finite.of_equiv ExWpoSym ?_
  exact
    { toFun := fun s ↦ ⟨1, s⟩
      invFun := fun
        | ⟨1, s⟩ => s
        | ⟨0, e⟩ => Empty.elim e
        | ⟨_ + 2, e⟩ => Empty.elim e
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨1, _⟩ => rfl
        | ⟨0, e⟩ => Empty.elim e
        | ⟨_ + 2, e⟩ => Empty.elim e }

/-- Unary term application for `f` in `exWpoLang`. -/
@[expose]
def exWpoF (t : exWpoLang.Term Unit) : exWpoLang.Term Unit :=
  Term.func (l := 1) ExWpoSym.f ![t]

/-- Unary term application for `g` in `exWpoLang`. -/
@[expose]
def exWpoG (t : exWpoLang.Term Unit) : exWpoLang.Term Unit :=
  Term.func (l := 1) ExWpoSym.g ![t]

/-- Unary term application for `h` in `exWpoLang`. -/
@[expose]
def exWpoH (t : exWpoLang.Term Unit) : exWpoLang.Term Unit :=
  Term.func (l := 1) ExWpoSym.h ![t]

/-- The TRS `{ f(g(x)) → g(f(f(x))), f(h(x)) → h(h(f(x))) }` from Example 3 (`ex:wpo`). -/
def exWpoTRS : exWpoLang.Term Unit → exWpoLang.Term Unit → Prop :=
  fun s t ↦
    (s = exWpoF (exWpoG (Term.var ())) ∧ t = exWpoG (exWpoF (exWpoF (Term.var ())))) ∨
    (s = exWpoF (exWpoH (Term.var ())) ∧ t = exWpoH (exWpoH (exWpoF (Term.var ()))))

/-- Simple monotone algebra on `ℕ` with `f_A(x) = h_A(x) = x`, `g_A(x) = x + 1`. -/
def exWpoAlg : OrderedAlgebra exWpoLang ℕ where
  toStructure :=
    { funMap := fun {n} fn a ↦
        match n, fn with
        | 1, ExWpoSym.f => a 0
        | 1, ExWpoSym.g => a 0 + 1
        | 1, ExWpoSym.h => a 0
        | 0, e => Empty.elim e
        | _ + 2, e => Empty.elim e
      RelMap := fun _ _ ↦ False }
  gt := fun a b ↦ b < a
  gt_irrefl := Nat.lt_irrefl
  gt_trans := fun hab hbc ↦ Nat.lt_trans hbc hab

/-- Precedence `f ≻ g ≻ h` for `exWpoLang`. -/
def exWpoPrec : Precedence exWpoLang where
  ge f g :=
    let rank : FuncSym exWpoLang → ℕ
      | ⟨1, ExWpoSym.f⟩ => 2
      | ⟨1, ExWpoSym.g⟩ => 1
      | ⟨1, ExWpoSym.h⟩ => 0
      | ⟨0, e⟩ => Empty.elim e
      | ⟨_ + 2, e⟩ => Empty.elim e
    rank g ≤ rank f
  ge_refl _ := Nat.le_refl _
  ge_trans h1 h2 := Nat.le_trans h2 h1

theorem exWpoAlg_isSimpleMonotone : exWpoAlg.IsSimpleMonotone := by
  constructor
  · intro n fn a i
    match n, fn with
    | 1, ExWpoSym.f =>
      fin_cases i
      exact Or.inr rfl
    | 1, ExWpoSym.g =>
      fin_cases i
      exact Or.inl (Nat.lt_succ_self _)
    | 1, ExWpoSym.h =>
      fin_cases i
      exact Or.inr rfl
    | 0, e => exact Empty.elim e
    | _ + 2, e => exact Empty.elim e
  · intro n fn a b i _ hgt
    match n, fn with
    | 1, ExWpoSym.f =>
      fin_cases i
      exact Or.inl hgt
    | 1, ExWpoSym.g =>
      fin_cases i
      exact Or.inl (Nat.succ_lt_succ hgt)
    | 1, ExWpoSym.h =>
      fin_cases i
      exact Or.inl hgt
    | 0, e => exact Empty.elim e
    | _ + 2, e => exact Empty.elim e

theorem exWpoAlg_isWellFounded : exWpoAlg.IsWellFounded :=
  Nat.lt_wfRel.wf

/-- **Example 3 (`ex:wpo`, Rule 1, `main.tex:278-289`)**:
`f(g(x)) >_{wpo} g(f(f(x)))`. -/
theorem exWpo_rule1_wpo :
    WPO exWpoAlg exWpoPrec
      (exWpoF (exWpoG (Term.var ())))
      (exWpoG (exWpoF (exWpoF (Term.var ())))) := by
  refine WPO.prec_gt (fun _ ↦ Or.inr rfl) (fun j ↦ ?_) ⟨by simp [exWpoPrec], by simp [exWpoPrec]⟩
  fin_cases j
  exact WPO.alg (fun α ↦ Nat.lt_succ_self (α ()))

/-- **Example 3 (`ex:wpo`, Rule 2, `main.tex:292-293`)**:
`f(h(x)) >_{wpo} h(h(f(x)))`. -/
theorem exWpo_rule2_wpo :
    WPO exWpoAlg exWpoPrec
      (exWpoF (exWpoH (Term.var ())))
      (exWpoH (exWpoH (exWpoF (Term.var ())))) := by
  have h_fh_x : WPO exWpoAlg exWpoPrec (exWpoF (exWpoH (Term.var ()))) (Term.var ()) :=
    WPO.subterm_gt (0 : Fin 1) (fun _ ↦ Or.inr rfl)
      (WPO.subterm_eq (0 : Fin 1) (fun _ ↦ Or.inr rfl))
  have h_hx : WPO exWpoAlg exWpoPrec (exWpoH (Term.var ())) (Term.var ()) :=
    WPO.subterm_eq (0 : Fin 1) (fun _ ↦ Or.inr rfl)
  have h_fh_fx : WPO exWpoAlg exWpoPrec
      (exWpoF (exWpoH (Term.var ()))) (exWpoF (Term.var ())) := by
    refine WPO.prec_ge_lex (fun _ ↦ Or.inr rfl) (fun j ↦ ?_) (by simp [exWpoPrec]) ?_
    · fin_cases j
      exact h_fh_x
    · exact Or.inl ⟨0, Nat.zero_lt_one, Nat.zero_lt_one,
        fun _ h ↦ False.elim (Nat.not_lt_zero _ h), h_hx⟩
  have h_fh_hfx : WPO exWpoAlg exWpoPrec
      (exWpoF (exWpoH (Term.var ()))) (exWpoH (exWpoF (Term.var ()))) := by
    refine WPO.prec_gt (fun _ ↦ Or.inr rfl) (fun j ↦ ?_) ⟨by simp [exWpoPrec], by simp [exWpoPrec]⟩
    fin_cases j
    exact h_fh_fx
  refine WPO.prec_gt (fun _ ↦ Or.inr rfl) (fun j ↦ ?_) ⟨by simp [exWpoPrec], by simp [exWpoPrec]⟩
  fin_cases j
  exact h_fh_hfx

/-- **Example 3 (`ex:wpo`, `main.tex:294`)**: `exWpoTRS` is terminating. -/
theorem exWpo_terminating : IsTerminatingTRS exWpoTRS := by
  have _ : Finite (FuncSym exWpoLang) := exWpoLang_finite
  rw [terminating_iff_exists_reductionOrder]
  refine ⟨WPO exWpoAlg exWpoPrec,
    wpo_isReductionOrder exWpoAlg exWpoAlg_isSimpleMonotone exWpoAlg_isWellFounded exWpoPrec, ?_⟩
  rintro s t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact exWpo_rule1_wpo
  · exact exWpo_rule2_wpo

/-- **Example 12 (`ex:spo`, Rule 1, `main.tex:428-448`)**: Direct SPO derivation of
`f(g(x)) >_{spo} g(f(f(x)))` using SPO 1 and SPO 2a. -/
theorem exSpo_rule1_spo :
    SPO (wpoOrderPair exWpoAlg exWpoPrec)
      (exWpoF (exWpoG (Term.var ())))
      (exWpoG (exWpoF (exWpoF (Term.var ())))) := by
  have h_fg_x : SPO (wpoOrderPair exWpoAlg exWpoPrec)
      (exWpoF (exWpoG (Term.var ()))) (Term.var ()) :=
    SPO.subterm_gt (0 : Fin 1) (SPO.subterm_eq (0 : Fin 1))
  have h_fg_fx : SPO (wpoOrderPair exWpoAlg exWpoPrec)
      (exWpoF (exWpoG (Term.var ()))) (exWpoF (Term.var ())) := by
    refine SPO.gt (fun j ↦ ?_) ?_
    · fin_cases j
      exact h_fg_x
    · rw [wpoOrderPair_gt, wpoPairGt_iff]
      exact Or.inl (fun α ↦ Nat.lt_succ_self (α ()))
  have h_fg_ffx : SPO (wpoOrderPair exWpoAlg exWpoPrec)
      (exWpoF (exWpoG (Term.var ()))) (exWpoF (exWpoF (Term.var ()))) := by
    refine SPO.gt (fun j ↦ ?_) ?_
    · fin_cases j
      exact h_fg_fx
    · rw [wpoOrderPair_gt, wpoPairGt_iff]
      exact Or.inl (fun α ↦ Nat.lt_succ_self (α ()))
  refine SPO.gt (fun j ↦ ?_) ?_
  · fin_cases j
    exact h_fg_ffx
  · rw [wpoOrderPair_gt, wpoPairGt_iff]
    exact Or.inr ⟨fun _ ↦ Or.inr rfl,
      ⟨by change (1 : ℕ) ≤ 2; omega, by change ¬ (2 : ℕ) ≤ 1; omega⟩⟩

/-- **Example 12 (`ex:spo`, Rule 2, `main.tex:449-450`)**: `f(h(x)) >_{spo} h(h(f(x)))`
and hence `exWpoTRS ⊆ >_{spo}`. -/
theorem exSpo_orients_trs :
    ∀ s t, exWpoTRS s t → SPO (wpoOrderPair exWpoAlg exWpoPrec) s t := by
  rintro s t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact exSpo_rule1_spo
  · exact (wpo_iff_spo exWpoAlg exWpoAlg_isSimpleMonotone.1 exWpoPrec _ _).mp exWpo_rule2_wpo

/-! ### Example 10 (`main.tex:402-413`): `⊐` Is Not the Strict Part of `⊐∼` -/

/-- Signature `{ f⁽¹⁾ }` for Example 10 (`main.tex:402-413`). -/
@[expose]
def exDoubleLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- Algebra on `ℕ` with `f_A(x) = 2x` (`main.tex:405-406`). -/
def exDoubleAlg : OrderedAlgebra exDoubleLang ℕ where
  toStructure :=
    { funMap := fun {n} fn a ↦
        match n, fn with
        | 1, () => 2 * a 0
        | 0, e => Empty.elim e
        | _ + 2, e => Empty.elim e
      RelMap := fun _ _ ↦ False }
  gt := fun a b ↦ b < a
  gt_irrefl := Nat.lt_irrefl
  gt_trans := fun hab hbc ↦ Nat.lt_trans hbc hab

/-- Trivial precedence `f ≽ f` on `exDoubleLang`. -/
def exDoublePrec : Precedence exDoubleLang where
  ge _ _ := True
  ge_refl _ := trivial
  ge_trans _ _ := trivial

/-- **Example 10 (`main.tex:402-413`)**: For `f_A(x) = 2x` on `ℕ` and trivial precedence,
`f(f(x)) ⊐∼ f(x)` and `¬(f(x) ⊐∼ f(f(x)))`, yet `¬(f(f(x)) ⊐ f(x))`. Thus `⊐` is not the
strict part of `⊐∼`. -/
theorem exDouble_not_strict_part :
    let fx : NonVarTerm exDoubleLang Unit := ⟨1, (), ![Term.var ()]⟩
    let ffx : NonVarTerm exDoubleLang Unit := ⟨1, (), ![fx.toTerm]⟩
    (wpoOrderPair exDoubleAlg exDoublePrec).ge ffx fx ∧
    ¬ (wpoOrderPair exDoubleAlg exDoublePrec).ge fx ffx ∧
    ¬ (wpoOrderPair exDoubleAlg exDoublePrec).gt ffx fx := by
  intro fx ffx
  refine ⟨?_, ?_, ?_⟩
  · rw [wpoOrderPair_ge, wpoPairGe_iff]
    refine Or.inr ⟨fun α ↦ ?_, trivial⟩
    change 2 * α () < 2 * (2 * α ()) ∨ 2 * (2 * α ()) = 2 * α ()
    omega
  · intro h
    rw [wpoOrderPair_ge, wpoPairGe_iff] at h
    have hge : exDoubleAlg.algGe fx.toTerm ffx.toTerm := by
      rcases h with hgt | ⟨hge, _⟩
      · exact exDoubleAlg.algGe_of_algGt hgt
      · exact hge
    have h1 := hge (fun _ ↦ 1)
    change 2 * (2 * 1) < 2 * 1 ∨ 2 * 1 = 2 * (2 * 1) at h1
    omega
  · intro h
    rw [wpoOrderPair_gt, wpoPairGt_iff] at h
    rcases h with hgt | ⟨_, hprec⟩
    · have h0 := hgt (fun _ ↦ 0)
      change 2 * 0 < 2 * (2 * 0) at h0
      omega
    · exact hprec.2 trivial

/-! ### Example 17 (`ex:div`, `main.tex:508-541`): Round-Up Division -/

/-- Unary symbols `{s, p}` of the round-up division signature. -/
inductive ExDivUnary : Type
  | s
  | p
  deriving DecidableEq

/-- Binary symbols `{-, ÷}` of the round-up division signature. -/
inductive ExDivBinary : Type
  | sub
  | div
  deriving DecidableEq

/-- Signature `{ 0⁽⁰⁾, s⁽¹⁾, p⁽¹⁾, -⁽²⁾, ÷⁽²⁾ }` for Example 17 (`ex:div`). -/
@[expose]
def exDivLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => ExDivUnary
    | 2 => ExDivBinary
    | _ => Empty
  Relations _ := Empty

/-- `exDivLang` is a finite signature (5 symbols). -/
theorem exDivLang_finite : Finite (FuncSym exDivLang) := by
  refine Finite.of_equiv (Fin 5) ?_
  exact
    { toFun := fun
        | ⟨0, _⟩ => ⟨0, ()⟩
        | ⟨1, _⟩ => ⟨1, ExDivUnary.s⟩
        | ⟨2, _⟩ => ⟨1, ExDivUnary.p⟩
        | ⟨3, _⟩ => ⟨2, ExDivBinary.sub⟩
        | ⟨4, _⟩ => ⟨2, ExDivBinary.div⟩
      invFun := fun
        | ⟨0, ()⟩ => ⟨0, by omega⟩
        | ⟨1, ExDivUnary.s⟩ => ⟨1, by omega⟩
        | ⟨1, ExDivUnary.p⟩ => ⟨2, by omega⟩
        | ⟨2, ExDivBinary.sub⟩ => ⟨3, by omega⟩
        | ⟨2, ExDivBinary.div⟩ => ⟨4, by omega⟩
        | ⟨_ + 3, e⟩ => Empty.elim e
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨n, fn⟩
        match n, fn with
        | 0, () => rfl
        | 1, ExDivUnary.s => rfl
        | 1, ExDivUnary.p => rfl
        | 2, ExDivBinary.sub => rfl
        | 2, ExDivBinary.div => rfl
        | _ + 3, e => exact Empty.elim e }

/-- Constant `0` in `exDivLang`. -/
@[expose]
def divZero : exDivLang.Term (Fin 2) :=
  Term.func (l := 0) () Fin.elim0

/-- Successor `s(t)` in `exDivLang`. -/
@[expose]
def divS (t : exDivLang.Term (Fin 2)) : exDivLang.Term (Fin 2) :=
  Term.func (l := 1) ExDivUnary.s ![t]

/-- Predecessor `p(t)` in `exDivLang`. -/
@[expose]
def divP (t : exDivLang.Term (Fin 2)) : exDivLang.Term (Fin 2) :=
  Term.func (l := 1) ExDivUnary.p ![t]

/-- Subtraction `t₁ - t₂` in `exDivLang`. -/
@[expose]
def divSub (t₁ t₂ : exDivLang.Term (Fin 2)) : exDivLang.Term (Fin 2) :=
  Term.func (l := 2) ExDivBinary.sub ![t₁, t₂]

/-- Division `t₁ ÷ t₂` in `exDivLang`. -/
@[expose]
def divDiv (t₁ t₂ : exDivLang.Term (Fin 2)) : exDivLang.Term (Fin 2) :=
  Term.func (l := 2) ExDivBinary.div ![t₁, t₂]

/-- The 6-rule round-up division TRS from Example 17 (`ex:div`, `main.tex:511-523`). -/
def exDivTRS : exDivLang.Term (Fin 2) → exDivLang.Term (Fin 2) → Prop :=
  let vx : exDivLang.Term (Fin 2) := Term.var 0
  let vy : exDivLang.Term (Fin 2) := Term.var 1
  fun s t ↦
    (s = divP divZero ∧ t = divZero) ∨
    (s = divP (divS vx) ∧ t = vx) ∨
    (s = divSub vx divZero ∧ t = vx) ∨
    (s = divSub vx (divS vy) ∧ t = divSub (divP vx) vy) ∨
    (s = divDiv divZero (divS vy) ∧ t = divZero) ∨
    (s = divDiv (divS vx) (divS vy) ∧ t = divS (divDiv (divSub vx vy) (divS vy)))

/-- Weakly monotone `(F ∪ F♯)`-algebra on `ℕ` from Example 17 (`ex:div`, `main.tex:524-538`). -/
def exDivAlg : OrderedAlgebra (exDivLang.sum exDivLang) ℕ where
  toStructure :=
    { funMap := fun {n} fn a ↦
        match n, fn with
        | 0, Sum.inl () => 0
        | 1, Sum.inl ExDivUnary.s => a 0 + 1
        | 1, Sum.inl ExDivUnary.p => a 0
        | 2, Sum.inl ExDivBinary.sub => a 0
        | 2, Sum.inl ExDivBinary.div => a 0
        | 0, Sum.inr () => 0
        | 1, Sum.inr ExDivUnary.s => 0
        | 1, Sum.inr ExDivUnary.p => 0
        | 2, Sum.inr ExDivBinary.sub => a 1
        | 2, Sum.inr ExDivBinary.div => a 0 + a 1
        | _ + 3, Sum.inl e => Empty.elim e
        | _ + 3, Sum.inr e => Empty.elim e
      RelMap := fun _ _ ↦ False }
  gt := fun a b ↦ b < a
  gt_irrefl := Nat.lt_irrefl
  gt_trans := fun hab hbc ↦ Nat.lt_trans hbc hab

theorem exDivAlg_isWeaklyMonotone : exDivAlg.IsWeaklyMonotone := by
  intro n fn a b i hne hgt
  match n, fn with
  | 0, Sum.inl () => exact Fin.elim0 i
  | 0, Sum.inr () => exact Fin.elim0 i
  | 1, Sum.inl ExDivUnary.s =>
    fin_cases i
    exact Or.inl (Nat.succ_lt_succ hgt)
  | 1, Sum.inl ExDivUnary.p =>
    fin_cases i
    exact Or.inl hgt
  | 1, Sum.inr ExDivUnary.s =>
    exact Or.inr rfl
  | 1, Sum.inr ExDivUnary.p =>
    exact Or.inr rfl
  | 2, Sum.inl ExDivBinary.sub =>
    fin_cases i
    · exact Or.inl hgt
    · exact Or.inr (hne 0 (by decide))
  | 2, Sum.inl ExDivBinary.div =>
    fin_cases i
    · exact Or.inl hgt
    · exact Or.inr (hne 0 (by decide))
  | 2, Sum.inr ExDivBinary.sub =>
    fin_cases i
    · exact Or.inr (hne 1 (by decide))
    · exact Or.inl hgt
  | 2, Sum.inr ExDivBinary.div =>
    fin_cases i
    · have h1 := hne 1 (by decide)
      have hlt : b 0 < a 0 := hgt
      exact Or.inl (by change b 0 + b 1 < a 0 + a 1; rw [h1]; omega)
    · have h0 := hne 0 (by decide)
      have hlt : b 1 < a 1 := hgt
      exact Or.inl (by change b 0 + b 1 < a 0 + a 1; rw [h0]; omega)
  | _ + 3, Sum.inl e => exact Empty.elim e
  | _ + 3, Sum.inr e => exact Empty.elim e

theorem exDivAlg_isWellFounded : exDivAlg.IsWellFounded :=
  Nat.lt_wfRel.wf

/-- **Example 17 (`ex:div`, `main.tex:539-540`)**: For any precedence `prec`, the GWPO
induced from `exDivAlg` and `prec` orients all 6 rules of `exDivTRS`. -/
theorem exDiv_orients_all_rules (prec : Precedence exDivLang) :
    ∀ s t, exDivTRS s t → GWPO exDivAlg prec s t := by
  intro s t hrule
  rcases hrule with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Rule 1: p(0) → 0
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    exact SPO.subterm_eq (0 : Fin 1)
  · -- Rule 2: p(s(x)) → x
    refine ⟨fun α ↦ Or.inl (Nat.lt_succ_self (α 0)), ?_⟩
    exact SPO.subterm_gt (0 : Fin 1) (SPO.subterm_eq (0 : Fin 1))
  · -- Rule 3: x - 0 → x
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    exact SPO.subterm_eq (0 : Fin 2)
  · -- Rule 4: x - s(y) → p(x) - y
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    have h_px : SPO (gwpoOrderPair exDivAlg prec)
        (divSub (Term.var 0) (divS (Term.var 1))) (divP (Term.var 0)) := by
      refine SPO.gt (fun j ↦ ?_) ?_
      · fin_cases j
        exact SPO.subterm_eq (0 : Fin 2)
      · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
        exact Or.inl (fun α ↦ Nat.zero_lt_succ (α 1))
    have h_y : SPO (gwpoOrderPair exDivAlg prec)
        (divSub (Term.var 0) (divS (Term.var 1))) (Term.var 1) :=
      SPO.subterm_gt (1 : Fin 2) (SPO.subterm_eq (0 : Fin 1))
    refine SPO.gt (fun j ↦ ?_) ?_
    · fin_cases j
      · exact h_px
      · exact h_y
    · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
      exact Or.inl (fun α ↦ Nat.lt_succ_self (α 1))
  · -- Rule 5: 0 ÷ s(y) → 0
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    exact SPO.subterm_eq (0 : Fin 2)
  · -- Rule 6: s(x) ÷ s(y) → s((x - y) ÷ s(y))
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    have h_x : SPO (gwpoOrderPair exDivAlg prec)
        (divDiv (divS (Term.var 0)) (divS (Term.var 1))) (Term.var 0) :=
      SPO.subterm_gt (0 : Fin 2) (SPO.subterm_eq (0 : Fin 1))
    have h_y : SPO (gwpoOrderPair exDivAlg prec)
        (divDiv (divS (Term.var 0)) (divS (Term.var 1))) (Term.var 1) :=
      SPO.subterm_gt (1 : Fin 2) (SPO.subterm_eq (0 : Fin 1))
    have h_sub : SPO (gwpoOrderPair exDivAlg prec)
        (divDiv (divS (Term.var 0)) (divS (Term.var 1))) (divSub (Term.var 0) (Term.var 1)) := by
      refine SPO.gt (fun j ↦ ?_) ?_
      · fin_cases j
        · exact h_x
        · exact h_y
      · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
        exact Or.inl (fun α ↦ by change α 1 < (α 0 + 1) + (α 1 + 1); omega)
    have h_sy : SPO (gwpoOrderPair exDivAlg prec)
        (divDiv (divS (Term.var 0)) (divS (Term.var 1))) (divS (Term.var 1)) :=
      SPO.subterm_eq (1 : Fin 2)
    have h_inner : SPO (gwpoOrderPair exDivAlg prec)
        (divDiv (divS (Term.var 0)) (divS (Term.var 1)))
        (divDiv (divSub (Term.var 0) (Term.var 1)) (divS (Term.var 1))) := by
      refine SPO.gt (fun j ↦ ?_) ?_
      · fin_cases j
        · exact h_sub
        · exact h_sy
      · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
        exact Or.inl (fun α ↦ by change α 0 + (α 1 + 1) < (α 0 + 1) + (α 1 + 1); omega)
    refine SPO.gt (fun j ↦ ?_) ?_
    · fin_cases j
      exact h_inner
    · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
      exact Or.inl (fun α ↦ by change 0 < (α 0 + 1) + (α 1 + 1); omega)

/-- **Example 17 (`ex:div`, `main.tex:540`)**: The round-up division TRS is terminating. -/
theorem exDiv_terminating : IsTerminatingTRS exDivTRS := by
  have _ : Finite (FuncSym exDivLang) := exDivLang_finite
  let prec : Precedence exDivLang := ⟨fun _ _ ↦ True, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  rw [terminating_iff_exists_reductionOrder]
  exact ⟨GWPO exDivAlg prec,
    gwpo_isReductionOrder exDivAlg exDivAlg_isWeaklyMonotone exDivAlg_isWellFounded prec,
    exDiv_orients_all_rules prec⟩

/-- **Example 17 (`ex:div`, `main.tex:505-506`)**: The round-up division TRS is not simply
terminating, so its termination cannot be shown by any WPO. -/
theorem exDiv_not_simplyTerminating : ¬ IsSimplyTerminating exDivTRS := by
  rintro ⟨gt, ⟨⟨hstrict, hctx, hsub⟩, hsubterm⟩, hR⟩
  let vx : exDivLang.Term (Fin 2) := Term.var 0
  let vy : exDivLang.Term (Fin 2) := Term.var 1
  have hrule6 : gt (divDiv (divS vx) (divS vy))
      (divS (divDiv (divSub vx vy) (divS vy))) :=
    hR _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  let σ : Fin 2 → exDivLang.Term (Fin 2) := fun i ↦ if i = 0 then vx else divS vx
  have h1 : gt (divDiv (divS vx) (divS (divS vx)))
      (divS (divDiv (divSub vx (divS vx)) (divS (divS vx)))) := by
    have hsubst := hsub σ hrule6
    have hl : (divDiv (divS vx) (divS vy)).subst σ = divDiv (divS vx) (divS (divS vx)) := by
      simp only [divDiv, divS, vx, vy, σ, Term.subst]
      congr 1
      funext j
      fin_cases j
      · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Term.subst]
        congr 1
        funext k
        fin_cases k
        rfl
      · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Term.subst]
        congr 1
        funext k
        fin_cases k
        rfl
    have hr : (divS (divDiv (divSub vx vy) (divS vy))).subst σ =
        divS (divDiv (divSub vx (divS vx)) (divS (divS vx))) := by
      simp only [divS, divDiv, divSub, vx, vy, σ, Term.subst]
      congr 1
      funext i
      fin_cases i
      dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Term.subst]
      congr 1
      funext j
      fin_cases j
      · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Term.subst]
        congr 1
        funext k
        fin_cases k <;> rfl
      · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Term.subst]
        congr 1
        funext k
        fin_cases k
        rfl
    rw [hl, hr] at hsubst
    exact hsubst
  have h2 : gt (divS (divDiv (divSub vx (divS vx)) (divS (divS vx))))
      (divDiv (divSub vx (divS vx)) (divS (divS vx))) := by
    simpa [divS] using hsubterm (IsProperSubterm.arg (n := 1)
      (ExDivUnary.s : exDivLang.Functions 1)
      ![divDiv (divSub vx (divS vx)) (divS (divS vx))] (0 : Fin 1))
  have h3 : gt (divSub vx (divS vx)) (divS vx) := by
    simpa [divSub] using hsubterm (IsProperSubterm.arg (n := 2)
      (ExDivBinary.sub : exDivLang.Functions 2) ![vx, divS vx] (1 : Fin 2))
  have h4 : gt (divDiv (divSub vx (divS vx)) (divS (divS vx)))
      (divDiv (divS vx) (divS (divS vx))) := by
    refine hctx (n := 2) ExDivBinary.div ![divSub vx (divS vx), divS (divS vx)]
      ![divS vx, divS (divS vx)] (0 : Fin 2) ?_ h3
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
  have hcycle := hstrict.toIsTrans.trans _ _ _ (hstrict.toIsTrans.trans _ _ _ h1 h2) h4
  exact hstrict.toIrrefl.irrefl _ hcycle

/-! ### Example 18 (`ex:bits`, `main.tex:543-579`): `Strategy_removed_AG01_#4.28` -/

/-- Unary symbols `{s, half, bits}` for Example 18 (`ex:bits`). -/
inductive ExBitsUnary : Type
  | s
  | half
  | bits
  deriving DecidableEq

/-- Signature `{ 0⁽⁰⁾, s⁽¹⁾, half⁽¹⁾, bits⁽¹⁾ }` for Example 18 (`ex:bits`). -/
@[expose]
def exBitsLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => ExBitsUnary
    | _ => Empty
  Relations _ := Empty

/-- `exBitsLang` is a finite signature (4 symbols). -/
theorem exBitsLang_finite : Finite (FuncSym exBitsLang) := by
  refine Finite.of_equiv (Fin 4) ?_
  exact
    { toFun := fun
        | ⟨0, _⟩ => ⟨0, ()⟩
        | ⟨1, _⟩ => ⟨1, ExBitsUnary.s⟩
        | ⟨2, _⟩ => ⟨1, ExBitsUnary.half⟩
        | ⟨3, _⟩ => ⟨1, ExBitsUnary.bits⟩
      invFun := fun
        | ⟨0, ()⟩ => ⟨0, by omega⟩
        | ⟨1, ExBitsUnary.s⟩ => ⟨1, by omega⟩
        | ⟨1, ExBitsUnary.half⟩ => ⟨2, by omega⟩
        | ⟨1, ExBitsUnary.bits⟩ => ⟨3, by omega⟩
        | ⟨_ + 2, e⟩ => Empty.elim e
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨n, fn⟩
        match n, fn with
        | 0, () => rfl
        | 1, ExBitsUnary.s => rfl
        | 1, ExBitsUnary.half => rfl
        | 1, ExBitsUnary.bits => rfl
        | _ + 2, e => exact Empty.elim e }

/-- Constant `0` in `exBitsLang`. -/
@[expose]
def bitsZero : exBitsLang.Term Unit :=
  Term.func (l := 0) () Fin.elim0

/-- Successor `s(t)` in `exBitsLang`. -/
@[expose]
def bitsS (t : exBitsLang.Term Unit) : exBitsLang.Term Unit :=
  Term.func (l := 1) ExBitsUnary.s ![t]

/-- `half(t)` in `exBitsLang`. -/
@[expose]
def bitsHalf (t : exBitsLang.Term Unit) : exBitsLang.Term Unit :=
  Term.func (l := 1) ExBitsUnary.half ![t]

/-- `bits(t)` in `exBitsLang`. -/
@[expose]
def bitsBits (t : exBitsLang.Term Unit) : exBitsLang.Term Unit :=
  Term.func (l := 1) ExBitsUnary.bits ![t]

/-- The 5-rule TRS `Strategy_removed_AG01_#4.28` from Example 18 (`ex:bits`, `main.tex:547-557`). -/
def exBitsTRS : exBitsLang.Term Unit → exBitsLang.Term Unit → Prop :=
  let vx : exBitsLang.Term Unit := Term.var ()
  fun s t ↦
    (s = bitsHalf bitsZero ∧ t = bitsZero) ∨
    (s = bitsHalf (bitsS bitsZero) ∧ t = bitsZero) ∨
    (s = bitsHalf (bitsS (bitsS vx)) ∧ t = bitsS (bitsHalf vx)) ∨
    (s = bitsBits bitsZero ∧ t = bitsZero) ∨
    (s = bitsBits (bitsS vx) ∧ t = bitsS (bitsBits (bitsHalf (bitsS vx))))

/-- Weakly monotone max/plus `(F ∪ F♯)`-algebra on `ℕ` from Example 18 (`ex:bits`,
`main.tex:558-576`), where `half_A(x) = max {0, x - 1}` is truncated subtraction `x - 1` on `ℕ`. -/
def exBitsAlg : OrderedAlgebra (exBitsLang.sum exBitsLang) ℕ where
  toStructure :=
    { funMap := fun {n} fn a ↦
        match n, fn with
        | 0, Sum.inl () => 0
        | 1, Sum.inl ExBitsUnary.s => a 0 + 1
        | 1, Sum.inl ExBitsUnary.half => a 0 - 1
        | 1, Sum.inl ExBitsUnary.bits => a 0
        | 0, Sum.inr () => 0
        | 1, Sum.inr ExBitsUnary.s => a 0 + 1
        | 1, Sum.inr ExBitsUnary.half => a 0 - 1
        | 1, Sum.inr ExBitsUnary.bits => a 0
        | _ + 2, Sum.inl e => Empty.elim e
        | _ + 2, Sum.inr e => Empty.elim e
      RelMap := fun _ _ ↦ False }
  gt := fun a b ↦ b < a
  gt_irrefl := Nat.lt_irrefl
  gt_trans := fun hab hbc ↦ Nat.lt_trans hbc hab

theorem exBitsAlg_isWeaklyMonotone : exBitsAlg.IsWeaklyMonotone := by
  intro n fn a b i _ hgt
  match n, fn with
  | 0, Sum.inl () => exact Fin.elim0 i
  | 0, Sum.inr () => exact Fin.elim0 i
  | 1, Sum.inl ExBitsUnary.s =>
    fin_cases i
    exact Or.inl (Nat.succ_lt_succ hgt)
  | 1, Sum.inr ExBitsUnary.s =>
    fin_cases i
    exact Or.inl (Nat.succ_lt_succ hgt)
  | 1, Sum.inl ExBitsUnary.half =>
    fin_cases i
    have hlt : b 0 < a 0 := hgt
    change b 0 - 1 < a 0 - 1 ∨ a 0 - 1 = b 0 - 1
    omega
  | 1, Sum.inr ExBitsUnary.half =>
    fin_cases i
    have hlt : b 0 < a 0 := hgt
    change b 0 - 1 < a 0 - 1 ∨ a 0 - 1 = b 0 - 1
    omega
  | 1, Sum.inl ExBitsUnary.bits =>
    fin_cases i
    exact Or.inl hgt
  | 1, Sum.inr ExBitsUnary.bits =>
    fin_cases i
    exact Or.inl hgt
  | _ + 2, Sum.inl e => exact Empty.elim e
  | _ + 2, Sum.inr e => exact Empty.elim e

theorem exBitsAlg_isWellFounded : exBitsAlg.IsWellFounded :=
  Nat.lt_wfRel.wf

/-- **Example 18 (`ex:bits`, `main.tex:577-578`)**: For any precedence satisfying
`half ≻ s` and `bits ≻ s`, the GWPO induced from `exBitsAlg` orients all 5 rules of `exBitsTRS`. -/
theorem exBits_orients_all_rules (prec : Precedence exBitsLang)
    (hhalf : prec.gt ⟨1, ExBitsUnary.half⟩ ⟨1, ExBitsUnary.s⟩)
    (hbits : prec.gt ⟨1, ExBitsUnary.bits⟩ ⟨1, ExBitsUnary.s⟩) :
    ∀ s t, exBitsTRS s t → GWPO exBitsAlg prec s t := by
  intro s t hrule
  rcases hrule with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Rule 1: half(0) → 0
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    exact SPO.subterm_eq (0 : Fin 1)
  · -- Rule 2: half(s(0)) → 0
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    exact SPO.subterm_gt (0 : Fin 1) (SPO.subterm_eq (0 : Fin 1))
  · -- Rule 3: half(s(s(x))) → s(half(x))
    refine ⟨fun α ↦ by
      change (α () - 1) + 1 < ((α () + 1) + 1) - 1 ∨ ((α () + 1) + 1) - 1 = (α () - 1) + 1
      omega, ?_⟩
    have h_x : SPO (gwpoOrderPair exBitsAlg prec)
        (bitsHalf (bitsS (bitsS (Term.var ())))) (Term.var ()) :=
      SPO.subterm_gt (0 : Fin 1) (SPO.subterm_gt (0 : Fin 1) (SPO.subterm_eq (0 : Fin 1)))
    have h_half : SPO (gwpoOrderPair exBitsAlg prec)
        (bitsHalf (bitsS (bitsS (Term.var ())))) (bitsHalf (Term.var ())) := by
      refine SPO.gt (fun j ↦ ?_) ?_
      · fin_cases j
        exact h_x
      · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
        exact Or.inl (fun α ↦ by change α () - 1 < ((α () + 1) + 1) - 1; omega)
    refine SPO.gt (fun j ↦ ?_) ?_
    · fin_cases j
      exact h_half
    · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
      exact Or.inr ⟨fun α ↦ by
        change (α () - 1) + 1 < ((α () + 1) + 1) - 1 ∨ ((α () + 1) + 1) - 1 = (α () - 1) + 1
        omega, hhalf⟩
  · -- Rule 4: bits(0) → 0
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    exact SPO.subterm_eq (0 : Fin 1)
  · -- Rule 5: bits(s(x)) → s(bits(half(s(x))))
    refine ⟨fun α ↦ by
      change ((α () + 1) - 1) + 1 < α () + 1 ∨ α () + 1 = ((α () + 1) - 1) + 1
      omega, ?_⟩
    have h_sx : SPO (gwpoOrderPair exBitsAlg prec)
        (bitsBits (bitsS (Term.var ()))) (bitsS (Term.var ())) :=
      SPO.subterm_eq (0 : Fin 1)
    have h_half_sx : SPO (gwpoOrderPair exBitsAlg prec)
        (bitsBits (bitsS (Term.var ()))) (bitsHalf (bitsS (Term.var ()))) := by
      refine SPO.gt (fun j ↦ ?_) ?_
      · fin_cases j
        exact h_sx
      · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
        exact Or.inl (fun α ↦ by change (α () + 1) - 1 < α () + 1; omega)
    have h_bits_half : SPO (gwpoOrderPair exBitsAlg prec)
        (bitsBits (bitsS (Term.var ()))) (bitsBits (bitsHalf (bitsS (Term.var ())))) := by
      refine SPO.gt (fun j ↦ ?_) ?_
      · fin_cases j
        exact h_half_sx
      · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
        exact Or.inl (fun α ↦ by change (α () + 1) - 1 < α () + 1; omega)
    refine SPO.gt (fun j ↦ ?_) ?_
    · fin_cases j
      exact h_bits_half
    · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
      exact Or.inr ⟨fun α ↦ by
        change ((α () + 1) - 1) + 1 < α () + 1 ∨ α () + 1 = ((α () + 1) - 1) + 1
        omega, hbits⟩

/-- Concrete precedence for Example 18 with `half, bits ≻ s`. -/
def exBitsPrec : Precedence exBitsLang where
  ge f g :=
    let rank : FuncSym exBitsLang → ℕ
      | ⟨1, ExBitsUnary.half⟩ => 1
      | ⟨1, ExBitsUnary.bits⟩ => 1
      | ⟨1, ExBitsUnary.s⟩ => 0
      | ⟨0, ()⟩ => 0
      | ⟨_ + 2, e⟩ => Empty.elim e
    rank g ≤ rank f
  ge_refl _ := Nat.le_refl _
  ge_trans h1 h2 := Nat.le_trans h2 h1

/-- **Example 18 (`ex:bits`, `main.tex:578`)**: `Strategy_removed_AG01_#4.28` is terminating. -/
theorem exBits_terminating : IsTerminatingTRS exBitsTRS := by
  have _ : Finite (FuncSym exBitsLang) := exBitsLang_finite
  rw [terminating_iff_exists_reductionOrder]
  exact ⟨GWPO exBitsAlg exBitsPrec,
    gwpo_isReductionOrder exBitsAlg exBitsAlg_isWeaklyMonotone exBitsAlg_isWellFounded exBitsPrec,
    exBits_orients_all_rules exBitsPrec ⟨by simp [exBitsPrec], by simp [exBitsPrec]⟩
      ⟨by simp [exBitsPrec], by simp [exBitsPrec]⟩⟩

/-- **Example 18 (`ex:bits`, `main.tex:505-506`)**: `Strategy_removed_AG01_#4.28` is not
simply terminating, so its termination cannot be shown by any WPO. -/
theorem exBits_not_simplyTerminating : ¬ IsSimplyTerminating exBitsTRS := by
  rintro ⟨gt, ⟨⟨hstrict, hctx, _⟩, hsubterm⟩, hR⟩
  let vx : exBitsLang.Term Unit := Term.var ()
  have h1 : gt (bitsBits (bitsS vx)) (bitsS (bitsBits (bitsHalf (bitsS vx)))) :=
    hR _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have h2 : gt (bitsS (bitsBits (bitsHalf (bitsS vx)))) (bitsBits (bitsHalf (bitsS vx))) := by
    simpa [bitsS] using hsubterm (IsProperSubterm.arg (n := 1)
      (ExBitsUnary.s : exBitsLang.Functions 1) ![bitsBits (bitsHalf (bitsS vx))] (0 : Fin 1))
  have h3 : gt (bitsHalf (bitsS vx)) (bitsS vx) := by
    simpa [bitsHalf] using hsubterm (IsProperSubterm.arg (n := 1)
      (ExBitsUnary.half : exBitsLang.Functions 1) ![bitsS vx] (0 : Fin 1))
  have h4 : gt (bitsBits (bitsHalf (bitsS vx))) (bitsBits (bitsS vx)) := by
    refine hctx (n := 1) ExBitsUnary.bits ![bitsHalf (bitsS vx)] ![bitsS vx] (0 : Fin 1) ?_ h3
    intro j hj
    fin_cases j
    exact False.elim (hj rfl)
  have hcycle := hstrict.toIsTrans.trans _ _ _ (hstrict.toIsTrans.trans _ _ _ h1 h2) h4
  exact hstrict.toIrrefl.irrefl _ hcycle

/-! ### Footnote 1 (`main.tex:595-600`): Failure of Well-Foundedness Over `ℤ` -/

/-- Signature `{ f⁽¹⁾, g⁽¹⁾ }` for Footnote 1 (`main.tex:595-600`). -/
@[expose]
def exIntLang : Language.{0, 0} where
  Functions
    | 1 => Bool
    | _ => Empty
  Relations _ := Empty

/-- Non-well-founded algebra on `(ℤ, >)` with `f_A(x) = f♯_A(x) = x - 1` and
`g_A(x) = g♯_A(x) = x - 2` (`main.tex:598-599`). -/
def exIntAlg : OrderedAlgebra (exIntLang.sum exIntLang) ℤ where
  toStructure :=
    { funMap := fun {n} fn a ↦
        match n, fn with
        | 1, Sum.inl true => a 0 - 1
        | 1, Sum.inl false => a 0 - 2
        | 1, Sum.inr true => a 0 - 1
        | 1, Sum.inr false => a 0 - 2
        | 0, Sum.inl e => Empty.elim e
        | 0, Sum.inr e => Empty.elim e
        | _ + 2, Sum.inl e => Empty.elim e
        | _ + 2, Sum.inr e => Empty.elim e
      RelMap := fun _ _ ↦ False }
  gt := fun a b ↦ b < a
  gt_irrefl := Int.lt_irrefl
  gt_trans := fun hab hbc ↦ Int.lt_trans hbc hab

/-- Iterated application `g^k(x)` in `exIntLang`. -/
@[expose]
def exIntGIter : ℕ → exIntLang.Term Unit
  | 0 => Term.var ()
  | k + 1 => Term.func (l := 1) false ![exIntGIter k]

/-- Term sequence `f(g^k(x))` for Footnote 1 (`main.tex:600`). -/
@[expose]
def exIntChain (k : ℕ) : exIntLang.Term Unit :=
  Term.func (l := 1) true ![exIntGIter k]

private theorem exInt_eval_gIter (α : Unit → ℤ) (k : ℕ) :
    (exIntAlg.reduct LHom.sumInl).eval α (exIntGIter k) = α () - 2 * (k : ℤ) := by
  induction k with
  | zero =>
    change α () = α () - 2 * (0 : ℤ)
    omega
  | succ k ih =>
    change (exIntAlg.reduct LHom.sumInl).eval α (exIntGIter k) - 2 = α () - 2 * ((k + 1 : ℕ) : ℤ)
    rw [ih]
    omega

/-- **Footnote 1 (`main.tex:595-600`)**: Over `ℤ` with `f_A(x) = x - 1` and `g_A(x) = x - 2`,
every step `f(g^k(x)) >_{gwpo} f(g^{k+1}(x))` holds for any precedence `prec`. -/
theorem exInt_gwpo_chain (prec : Precedence exIntLang) (k : ℕ) :
    GWPO exIntAlg prec (exIntChain k) (exIntChain (k + 1)) := by
  have hgk_lt : ∀ α : Unit → ℤ,
      exIntAlg.eval α (NonVarTerm.mk 1 false ![exIntGIter k]).markRoot <
      exIntAlg.eval α (NonVarTerm.mk 1 true ![exIntGIter k]).markRoot := by
    intro α
    have hev : ∀ t : exIntLang.Term Unit,
        exIntAlg.eval α (LHom.sumInl.onTerm t) = (exIntAlg.reduct LHom.sumInl).eval α t :=
      fun t ↦ (exIntAlg.eval_reduct LHom.sumInl α t).symm
    change exIntAlg.eval α (LHom.sumInl.onTerm (exIntGIter k)) - 2 <
      exIntAlg.eval α (LHom.sumInl.onTerm (exIntGIter k)) - 1
    rw [hev]
    omega
  have hfg_lt : ∀ α : Unit → ℤ,
      exIntAlg.eval α (NonVarTerm.mk 1 true ![exIntGIter (k + 1)]).markRoot <
      exIntAlg.eval α (NonVarTerm.mk 1 true ![exIntGIter k]).markRoot := by
    intro α
    have hev : ∀ t : exIntLang.Term Unit,
        exIntAlg.eval α (LHom.sumInl.onTerm t) = (exIntAlg.reduct LHom.sumInl).eval α t :=
      fun t ↦ (exIntAlg.eval_reduct LHom.sumInl α t).symm
    change exIntAlg.eval α (LHom.sumInl.onTerm (exIntGIter (k + 1))) - 1 <
      exIntAlg.eval α (LHom.sumInl.onTerm (exIntGIter k)) - 1
    rw [hev, hev, exInt_eval_gIter, exInt_eval_gIter]
    omega
  refine ⟨fun α ↦ Or.inl ?_, ?_⟩
  · change (exIntAlg.reduct LHom.sumInl).eval α (exIntGIter (k + 1)) - 1 <
      (exIntAlg.reduct LHom.sumInl).eval α (exIntGIter k) - 1
    rw [exInt_eval_gIter, exInt_eval_gIter]
    omega
  · have h_step_g : SPO (gwpoOrderPair exIntAlg prec) (exIntChain k) (exIntGIter (k + 1)) := by
      refine SPO.gt (fun j ↦ ?_) ?_
      · fin_cases j
        exact SPO.subterm_eq (0 : Fin 1)
      · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
        exact Or.inl hgk_lt
    refine SPO.gt (fun j ↦ ?_) ?_
    · fin_cases j
      exact h_step_g
    · rw [gwpoOrderPair_gt, gwpoPairGt_iff]
      exact Or.inl hfg_lt

/-- **Footnote 1 (`main.tex:595-600`)**: Extending the carrier to `ℤ` destroys termination
(well-foundedness) of GWPO. -/
theorem exInt_gwpo_not_terminating (prec : Precedence exIntLang) :
    ¬ Relation.Terminating (GWPO exIntAlg prec (V := Unit)) := by
  intro hterm
  rw [Relation.Terminating.iff_isEmpty_chain] at hterm
  exact hterm.false ⟨exIntChain, exInt_gwpo_chain prec⟩

end Papers.arxiv_2307_13973
