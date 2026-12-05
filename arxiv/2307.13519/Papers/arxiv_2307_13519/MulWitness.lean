module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Cynthia Kop, "Higher-Order LCTRSs
   and Their Termination", arXiv:2307.13519, https://arxiv.org/abs/2307.13519. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13519.Termination

import Mathlib.Data.List.Perm.Basic

/-!
# Multiset-Status (`Status.mul 2`) Joint Non-Vacuity Witness

This module constructs a concrete, non-degenerate LCSTRS rule
`swap n m → swap m (n - 1) [n > 0]` that cannot be oriented with lexicographic status but IS
oriented by HORPO using multiset status `Status.mul 2` (`HorpoRel.untypedMul`), providing a full
joint non-vacuity witness for the multiset branch of `HorpoRel` and `terminating_of_horpo`.

## Main definitions

- `MulWitnessSort`, `MulWitnessFun`, `mulWitnessSig`, `mulWitnessInterp`: signature and standard
  integer/Boolean interpretation for the swap rule.
- `mulWitnessRule`: the rule `swap n m → swap m (n - 1) [n > 0]`.
- `mulWitnessParams`: `HorpoParams` assigning `Status.mul 2` to `swap`.

## Main results

- `mulWitnessRule_horpo`: symbolic HORPO orientation via `HorpoRel.untypedMul`.
- `mulWitness_terminating`: unconditional termination via `terminating_of_horpo`.
-/

public section

namespace Papers.arxiv_2307_13519

/-- Base sorts for the multiset-status witness LCSTRS. -/
inductive MulWitnessSort : Type
  /-- Boolean theory sort. -/
  | bool : MulWitnessSort
  /-- Integer theory sort. -/
  | int : MulWitnessSort
  /-- Non-theory result sort. -/
  | res : MulWitnessSort
  deriving DecidableEq

/-- Function symbols for the multiset-status witness LCSTRS
(`swap n m → swap m (n - 1) [n > 0]`). -/
inductive MulWitnessFun : Type
  /-- Boolean value `⊥`. -/
  | bot : MulWitnessFun
  /-- Boolean value `⊤`. -/
  | top : MulWitnessFun
  /-- Integer value `z : ℤ`. -/
  | intVal : ℤ → MulWitnessFun
  /-- Integer subtraction `-`. -/
  | sub : MulWitnessFun
  /-- Integer comparison `>`. -/
  | gt : MulWitnessFun
  /-- Well-founded theory order `⊐_𝔹`. -/
  | gtBool : MulWitnessFun
  /-- Reflexive closure `⊒_𝔹`. -/
  | geBool : MulWitnessFun
  /-- Well-founded theory order `⊐_ℤ`. -/
  | gtInt : MulWitnessFun
  /-- Reflexive closure `⊒_ℤ`. -/
  | geInt : MulWitnessFun
  /-- Non-theory symbol `swap : ℤ → ℤ → res` assigned multiset status `m_2`. -/
  | swap : MulWitnessFun
  deriving DecidableEq

/-- Theory-sort predicate for `MulWitnessSort`. -/
abbrev mulWitnessIsTheorySort : MulWitnessSort → Prop
  | .bool => True
  | .int => True
  | .res => False

/-- Theory-symbol predicate for `MulWitnessFun`. -/
abbrev mulWitnessIsTheoryFun : MulWitnessFun → Prop
  | .swap => False
  | _ => True

/-- Function-symbol types for `MulWitnessFun`. -/
abbrev mulWitnessFunTy : MulWitnessFun → Ty MulWitnessSort
  | .bot | .top => .sort .bool
  | .intVal _ => .sort .int
  | .sub => .arr (.sort .int) (.arr (.sort .int) (.sort .int))
  | .gt | .gtInt | .geInt => .arr (.sort .int) (.arr (.sort .int) (.sort .bool))
  | .gtBool | .geBool => .arr (.sort .bool) (.arr (.sort .bool) (.sort .bool))
  | .swap => .arr (.sort .int) (.arr (.sort .int) (.sort .res))

/-- Signature for the multiset-status witness LCSTRS. -/
abbrev mulWitnessSig : Signature.{0} where
  BaseSort := MulWitnessSort
  isTheorySort := mulWitnessIsTheorySort
  FunSym := MulWitnessFun
  isTheoryFun := mulWitnessIsTheoryFun
  Var := Bool
  funTy := mulWitnessFunTy
  varTy _ := .sort .int
  boolSort := .bool
  boolSort_theory := trivial
  botSym := .bot
  topSym := .top
  botSym_theory := trivial
  topSym_theory := trivial
  botSym_ty := rfl
  topSym_ty := rfl
  theoryFun_isTheoryTy f hf := by
    cases f <;> first | exact hf.elim | exact .sort trivial |
      exact .arr trivial (.arr trivial (.sort trivial))

/-- The integer theory sort of `mulWitnessSig`. -/
abbrev mulWitnessIntSort : mulWitnessSig.TheorySort := ⟨.int, trivial⟩

/-- Carrier sets for `mulWitnessSig`. -/
abbrev mulWitnessCarrier : mulWitnessSig.TheorySort → Type
  | ⟨.bool, _⟩ => Bool
  | ⟨.int, _⟩ => ℤ
  | ⟨.res, h⟩ => False.elim h

/-- Standard interpretation of theory symbols for `mulWitnessSig`. -/
abbrev mulWitnessFunInterp :
    ∀ (f : MulWitnessFun) (hf : mulWitnessIsTheoryFun f),
      ((mulWitnessFunTy f).toTheoryTy (mulWitnessSig.theoryFun_isTheoryTy f hf)).interp
        mulWitnessCarrier
  | .bot, _ => false
  | .top, _ => true
  | .intVal z, _ => z
  | .sub, _ => fun (a b : ℤ) ↦ a - b
  | .gt, _ => fun (a b : ℤ) ↦ decide (a > b)
  | .gtBool, _ => fun (_ _ : Bool) ↦ false
  | .geBool, _ => fun (a b : Bool) ↦ decide (a = b)
  | .gtInt, _ => fun (a b : ℤ) ↦ decide (a > 0 ∧ a > b)
  | .geInt, _ => fun (a b : ℤ) ↦ decide (a = b ∨ (a > 0 ∧ a > b))
  | .swap, hf => False.elim hf

/-- Standard interpretation for the multiset-status witness LCSTRS. -/
abbrev mulWitnessInterp : Interpretation.{0, 0} mulWitnessSig where
  Carrier := mulWitnessCarrier
  funInterp := mulWitnessFunInterp
  value_bijective s := by
    rcases s with ⟨srt, hsrt⟩
    cases srt with
    | res => exact hsrt.elim
    | bool =>
      constructor
      · rintro ⟨f₁, hf₁, hty₁⟩ ⟨f₂, hf₂, hty₂⟩ heq
        apply Subtype.ext
        change mulWitnessFunTy f₁ = .sort .bool at hty₁
        change mulWitnessFunTy f₂ = .sort .bool at hty₂
        cases f₁ <;> cases hty₁
        all_goals (cases f₂ <;> cases hty₂)
        · rfl
        · have hne : false = true := heq; cases hne
        · have hne : true = false := heq; cases hne
        · rfl
      · intro b
        cases b with
        | false => exact ⟨⟨.bot, trivial, rfl⟩, rfl⟩
        | true => exact ⟨⟨.top, trivial, rfl⟩, rfl⟩
    | int =>
      constructor
      · rintro ⟨f₁, hf₁, hty₁⟩ ⟨f₂, hf₂, hty₂⟩ heq
        apply Subtype.ext
        change mulWitnessFunTy f₁ = .sort .int at hty₁
        change mulWitnessFunTy f₂ = .sort .int at hty₂
        cases f₁ <;> cases hty₁
        cases f₂ <;> cases hty₂
        rename_i z₁ z₂
        change z₁ = z₂ at heq
        exact congrArg MulWitnessFun.intVal heq
      · intro z
        exact ⟨⟨.intVal z, trivial, rfl⟩, rfl⟩
  boolEquiv := Equiv.refl Bool
  bot_interp := rfl
  top_interp := rfl

private def mwInt (z : ℤ) : Term mulWitnessSig := Term.funSym mulWitnessSig (.intVal z)
private def mwVarN : Term mulWitnessSig := Term.var mulWitnessSig false
private def mwVarM : Term mulWitnessSig := Term.var mulWitnessSig true

private theorem ty_mwInt (z : ℤ) : (mwInt z).ty = .sort .int := Term.ty_funSym _
private theorem ty_mwVarN : mwVarN.ty = .sort .int := Term.ty_var (sig := mulWitnessSig) false
private theorem ty_mwVarM : mwVarM.ty = .sort .int := Term.ty_var (sig := mulWitnessSig) true

private def mwSub (a b : Term mulWitnessSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    Term mulWitnessSig :=
  ((Term.funSym mulWitnessSig .sub).app a (by rw [Term.ty_funSym, ha])).app b
    (by rw [Term.ty_app, hb])

private def mwSwap (a b : Term mulWitnessSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    Term mulWitnessSig :=
  ((Term.funSym mulWitnessSig .swap).app a (by rw [Term.ty_funSym, ha])).app b
    (by rw [Term.ty_app, hb])

private def mwGt (a b : Term mulWitnessSig) (ha : a.ty = .sort .int) (hb : b.ty = .sort .int) :
    Term mulWitnessSig :=
  ((Term.funSym mulWitnessSig .gt).app a (by rw [Term.ty_funSym, ha])).app b
    (by rw [Term.ty_app, hb])

private theorem ty_mwSub (a b : Term mulWitnessSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) : (mwSub a b ha hb).ty = .sort .int := by
  unfold mwSub; exact Term.ty_app _ _ _

private theorem ty_mwSwap (a b : Term mulWitnessSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) : (mwSwap a b ha hb).ty = .sort .res := by
  unfold mwSwap; exact Term.ty_app _ _ _

private theorem ty_mwGt (a b : Term mulWitnessSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) : (mwGt a b ha hb).ty = .sort .bool := by
  unfold mwGt; exact Term.ty_app _ _ _

private theorem evalSort_mwGt (a b : Term mulWitnessSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) (hgt : (mwGt a b ha hb).IsGroundTheory)
    (hgta : a.IsGroundTheory) (hgtb : b.IsGroundTheory) :
    mulWitnessInterp.evalSort (mwGt a b ha hb) hgt mulWitnessSig.boolTheorySort
      (ty_mwGt a b ha hb) =
      decide ((mulWitnessInterp.evalSort a hgta mulWitnessIntSort ha : ℤ) >
        (mulWitnessInterp.evalSort b hgtb mulWitnessIntSort hb : ℤ)) := by
  unfold mwGt
  exact mulWitnessInterp.evalSort_app₂ (f := .gt) (s₁ := mulWitnessIntSort)
    (s₂ := mulWitnessIntSort) (r := mulWitnessSig.boolTheorySort) trivial rfl ha hb _ _
    hgt hgta hgtb

private theorem evalSort_mwSub (a b : Term mulWitnessSig) (ha : a.ty = .sort .int)
    (hb : b.ty = .sort .int) (hgt : (mwSub a b ha hb).IsGroundTheory)
    (hgta : a.IsGroundTheory) (hgtb : b.IsGroundTheory) :
    (mulWitnessInterp.evalSort (mwSub a b ha hb) hgt mulWitnessIntSort (ty_mwSub a b ha hb) : ℤ) =
      (mulWitnessInterp.evalSort a hgta mulWitnessIntSort ha : ℤ) -
        (mulWitnessInterp.evalSort b hgtb mulWitnessIntSort hb : ℤ) := by
  unfold mwSub
  exact mulWitnessInterp.evalSort_app₂ (f := .sub) (s₁ := mulWitnessIntSort)
    (s₂ := mulWitnessIntSort) (r := mulWitnessIntSort) trivial rfl ha hb _ _ hgt hgta hgtb

private theorem isValue_mwInt (z : ℤ) : (mwInt z).IsValue :=
  (Term.isValue_iff _).mpr ⟨.intVal z, rfl, ⟨trivial, trivial⟩⟩

/-- Rewrite rule `swap n m → swap m (n - 1) [n > 0]`. -/
def mulWitnessRule : RewriteRule mulWitnessSig where
  lhs := mwSwap mwVarN mwVarM ty_mwVarN ty_mwVarM
  rhs := mwSwap mwVarM (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)) ty_mwVarM (ty_mwSub ..)
  constraint :=
    { term := mwGt mwVarN (mwInt 0) ty_mwVarN (ty_mwInt 0)
      is_theory := by
        unfold mwGt mwVarN mwInt
        rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym,
          Term.isTheory_funSym]
        exact ⟨⟨trivial, Term.isTheory_var (sig := mulWitnessSig) false⟩, trivial⟩
      ty_eq := ty_mwGt ..
      vars_theory_sort _ _ := trivial }
  ty_eq := (ty_mwSwap ..).trans (ty_mwSwap ..).symm
  lhs_not_theory := by
    unfold mwSwap
    rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym]
    rintro ⟨⟨h, _⟩, _⟩
    exact h
  fresh_vars_theory_sort _ _ := trivial

/-- HORPO parameters assigning multiset status `m_2` to `swap`. -/
def mulWitnessParams : HorpoParams mulWitnessInterp where
  gtSym s := match s with
    | ⟨.bool, _⟩ => .gtBool
    | ⟨.int, _⟩ => .gtInt
    | ⟨.res, h⟩ => False.elim h
  geSym s := match s with
    | ⟨.bool, _⟩ => .geBool
    | ⟨.int, _⟩ => .geInt
    | ⟨.res, h⟩ => False.elim h
  gtSym_theory s := by rcases s with ⟨srt, h⟩; cases srt <;> [trivial; trivial; exact h.elim]
  geSym_theory s := by rcases s with ⟨srt, h⟩; cases srt <;> [trivial; trivial; exact h.elim]
  gtSym_ty s := by rcases s with ⟨srt, h⟩; cases srt <;> [rfl; rfl; exact h.elim]
  geSym_ty s := by rcases s with ⟨srt, h⟩; cases srt <;> [rfl; rfl; exact h.elim]
  gt_wf s := by
    rcases s with ⟨srt, h⟩
    cases srt with
    | res => exact h.elim
    | bool =>
      refine WellFounded.intro fun b ↦ Acc.intro b fun _ hrel ↦ ?_
      rw [relOfTheorySym_iff] at hrel
      cases hrel
    | int =>
      refine Subrelation.wf (r := InvImage (· < ·) Int.toNat) (fun {x y} hrel ↦ ?_)
        (InvImage.wf Int.toNat wellFounded_lt)
      rw [relOfTheorySym_iff] at hrel
      have hxy : y > 0 ∧ y > x := of_decide_eq_true hrel
      change x.toNat < y.toNat
      omega
  ge_refl_closure s x y := by
    rcases s with ⟨srt, h⟩
    cases srt with
    | res => exact h.elim
    | bool =>
      rw [relOfTheorySym_iff, relOfTheorySym_iff]
      change (decide (x = y) = true) ↔ x = y ∨ (false = true)
      simp only [decide_eq_true_eq, Bool.false_eq_true, or_false]
    | int =>
      rw [relOfTheorySym_iff, relOfTheorySym_iff]
      change (decide (x = y ∨ (x > 0 ∧ x > y)) = true) ↔
        x = y ∨ (decide (x > 0 ∧ x > y) = true)
      simp only [decide_eq_true_eq]
  prec f g := f = .swap ∧ g ≠ .swap
  prec_wf := WellFounded.intro fun f ↦ Acc.intro f fun g ⟨_, hgne⟩ ↦
    Acc.intro g fun _ ⟨hgeq, _⟩ ↦ (hgne hgeq).elim
  prec_non_theory_theory f g hnt hth := by
    cases f with
    | swap =>
      refine ⟨rfl, ?_⟩
      rintro rfl
      exact hth
    | bot | top | intVal _ | sub | gt | gtBool | geBool | gtInt | geInt =>
      exact (hnt trivial).elim
  stat f := match f with
    | .swap => .mul 2 (le_refl 2)
    | _ => .lex

/-- Symbolic HORPO orientation of `swap n m → swap m (n - 1) [n > 0]` via `HorpoRel.untypedMul`
with `Status.mul 2`. -/
theorem mulWitnessRule_horpo :
    HorpoStrict mulWitnessParams mulWitnessRule.constraint
      mulWitnessRule.lhs mulWitnessRule.rhs := by
  have hhd_l : mulWitnessRule.lhs.spineHead = .inl .swap := by
    dsimp only [mulWitnessRule, mwSwap]; simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hhd_r : mulWitnessRule.rhs.spineHead = .inl .swap := by
    dsimp only [mulWitnessRule, mwSwap]; simp only [Term.spineHead_app, Term.spineHead_funSym]
  have hargs_l : mulWitnessRule.lhs.spineArgs = [mwVarN, mwVarM] := by
    dsimp only [mulWitnessRule, mwSwap]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
  have hargs_r : mulWitnessRule.rhs.spineArgs =
      [mwVarM, mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)] := by
    dsimp only [mulWitnessRule, mwSwap]
    simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
  have hlen_l : mulWitnessRule.lhs.spineArgs.length = 2 := by
    simp only [hargs_l, List.length_cons, List.length_nil]
  have hu_n :
      HorpoUntyped mulWitnessParams mulWitnessRule.constraint mulWitnessRule.lhs mwVarN := by
    refine .untypedArg .swap mulWitnessRule.lhs_not_theory hhd_l ⟨0, by omega⟩ ?_
    have heq : mulWitnessRule.lhs.spineArgs[0]'(by omega) = mwVarN := by
      simp only [hargs_l, List.getElem_cons_zero]
    rw [heq]; exact horpoWeak_refl mulWitnessParams _ _
  have hu_m :
      HorpoUntyped mulWitnessParams mulWitnessRule.constraint mulWitnessRule.lhs mwVarM := by
    refine .untypedArg .swap mulWitnessRule.lhs_not_theory hhd_l ⟨1, by omega⟩ ?_
    have heq : mulWitnessRule.lhs.spineArgs[1]'(by omega) = mwVarM := by
      simp only [hargs_l, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [heq]; exact horpoWeak_refl mulWitnessParams _ _
  refine .strictOfUntyped mulWitnessRule.ty_eq
    (.untypedMul .swap 2 (le_refl 2) mulWitnessRule.lhs_not_theory hhd_l hhd_r rfl
      (by simp only [hargs_r, List.length_cons, List.length_nil]; omega)
      [mwVarM] [mwVarN] [mwVarM]
      [mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)]
      (by rw [hargs_l]; exact List.Perm.swap mwVarM mwVarN [])
      (by rw [hargs_r]; exact List.Perm.refl _)
      (by intro h; cases h) rfl
      (fun j ↦ by
        rcases j with ⟨_ | m, hm⟩
        · exact horpoWeak_refl mulWitnessParams _ _
        · simp only [List.length_cons, List.length_nil] at hm; omega)
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) ?_ ?_)
  · intro j
    rcases j with ⟨_ | m, hm⟩
    · simp only [List.getElem_cons_zero]
      have hs_th : mwVarN.IsTheory := by
        unfold mwVarN; exact Term.isTheory_var (sig := mulWitnessSig) false
      have ht_th : (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)).IsTheory := by
        unfold mwSub mwVarN mwInt
        rw [Term.isTheory_app_iff, Term.isTheory_app_iff, Term.isTheory_funSym,
          Term.isTheory_funSym]
        exact ⟨⟨trivial, Term.isTheory_var (sig := mulWitnessSig) false⟩, trivial⟩
      have hvars : mwVarN.vars ∪ (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)).vars ⊆
          mulWitnessRule.constraint.term.vars := by
        intro v hv
        dsimp only [mulWitnessRule, mwGt, mwSub, mwVarN, mwInt] at hv ⊢
        simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union, Set.union_empty,
          Set.mem_union, Set.mem_singleton_iff] at hv ⊢
        rcases hv with rfl | rfl <;> rfl
      refine .strictTheory mulWitnessIntSort hs_th ht_th ty_mwVarN (ty_mwSub ..) hvars ⟨?_, ?_⟩
      · rw [HorpoParams.vars_mkGtConstraint]
        exact hvars
      · intro σ hval hsat
        have hvn : (σ.toFun false).IsValue := hval false (by
          dsimp only [mulWitnessRule, mwGt, mwVarN, mwInt]
          simp only [Term.vars_app, Term.vars_funSym, Term.vars_var, Set.empty_union,
            Set.union_empty, Set.mem_singleton_iff])
        rcases (Term.isValue_iff (σ.toFun false)).mp hvn with ⟨f, hf_eq, _, _⟩
        have hfty : mulWitnessSig.funTy f = .sort .int := by
          have := σ.ty_eq false; rw [hf_eq, Term.ty_funSym] at this; exact this
        cases f with
        | bot | top | sub | gt | gtBool | geBool | gtInt | geInt | swap => cases hfty
        | intVal z =>
          have hzv : (mwInt z).IsValue := isValue_mwInt z
          have hz1 : (mwInt 1).IsValue := isValue_mwInt 1
          have hz0 : (mwInt 0).IsValue := isValue_mwInt 0
          have hev_z : ∀ hgt, mulWitnessInterp.evalSort (mwInt z) hgt mulWitnessIntSort
              (ty_mwInt z) = z := fun hgt ↦
            mulWitnessInterp.evalSort_funSym (.intVal z) trivial mulWitnessIntSort rfl hgt
          have hev_1 : ∀ hgt, mulWitnessInterp.evalSort (mwInt 1) hgt mulWitnessIntSort
              (ty_mwInt 1) = 1 := fun hgt ↦
            mulWitnessInterp.evalSort_funSym (.intVal 1) trivial mulWitnessIntSort rfl hgt
          have hev_0 : ∀ hgt, mulWitnessInterp.evalSort (mwInt 0) hgt mulWitnessIntSort
              (ty_mwInt 0) = 0 := fun hgt ↦
            mulWitnessInterp.evalSort_funSym (.intVal 0) trivial mulWitnessIntSort rfl hgt
          have hpos : z > 0 := by
            rw [mulWitnessInterp.evalConstraint_eq] at hsat
            have happ : σ.apply mulWitnessRule.constraint.term =
                mwGt (mwInt z) (mwInt 0) (ty_mwInt z) (ty_mwInt 0) := by
              apply Term.ext
              dsimp only [mulWitnessRule, mwGt]
              simp only [Subst.pre_apply, Term.pre_app, PreTerm.subst_app]
              dsimp only [mwVarN, mwInt]
              simp only [Term.pre_funSym, Term.pre_var, PreTerm.subst_funSym, PreTerm.subst_var,
                hf_eq]
            have hgt_r :
                (mwGt (mwInt z) (mwInt 0) (ty_mwInt z) (ty_mwInt 0)).IsGroundTheory := by
              unfold mwGt
              exact Term.IsGroundTheory.app _ (Term.IsGroundTheory.app _
                (Term.IsGroundTheory.funSym trivial) hzv.isGroundTheory) hz0.isGroundTheory
            rw [mulWitnessInterp.evalSort_congr happ mulWitnessSig.boolTheorySort _ hgt_r _
              (ty_mwGt ..),
              evalSort_mwGt _ _ _ _ hgt_r hzv.isGroundTheory hz0.isGroundTheory,
              hev_z, hev_0] at hsat
            exact of_decide_eq_true hsat
          refine (mulWitnessParams.evalConstraint_mkGtConstraint _ _ _ _ _ _ _ _ _ σ
            (fun v hv ↦ hval v (hvars hv))).mpr ?_
          have hgt_mw :
              ∀ a b : ℤ, mulWitnessParams.gtRel mulWitnessIntSort a b ↔ a > 0 ∧ a > b :=
            fun a b ↦ by
              rw [HorpoParams.gtRel_iff, relOfTheorySym_iff]
              change (decide (a > 0 ∧ a > b) = true) ↔ _
              simp only [decide_eq_true_eq]
          rw [hgt_mw]
          have hsn : σ.apply mwVarN = mwInt z := by rw [mwVarN, Subst.apply_var, hf_eq]; rfl
          have hsub : σ.apply (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)) =
              mwSub (mwInt z) (mwInt 1) (ty_mwInt z) (ty_mwInt 1) := by
            apply Term.ext
            dsimp only [mwSub]
            simp only [Subst.pre_apply, Term.pre_app, PreTerm.subst_app]
            dsimp only [mwVarN, mwInt]
            simp only [Term.pre_funSym, Term.pre_var, PreTerm.subst_funSym, PreTerm.subst_var,
              hf_eq]
          have hgt_sub :
              (mwSub (mwInt z) (mwInt 1) (ty_mwInt z) (ty_mwInt 1)).IsGroundTheory := by
            unfold mwSub
            exact Term.IsGroundTheory.app _ (Term.IsGroundTheory.app _
              (Term.IsGroundTheory.funSym trivial) hzv.isGroundTheory) hz1.isGroundTheory
          rw [mulWitnessInterp.evalSort_congr hsn mulWitnessIntSort _ hzv.isGroundTheory _
                (ty_mwInt z),
              mulWitnessInterp.evalSort_congr hsub mulWitnessIntSort _ hgt_sub _ (ty_mwSub ..),
              hev_z,
              evalSort_mwSub _ _ _ _ hgt_sub hzv.isGroundTheory hz1.isGroundTheory,
              hev_z, hev_1]
          exact ⟨hpos, by omega⟩
    · simp only [List.length_cons, List.length_nil] at hm; omega
  · intro j
    have hlen_r : mulWitnessRule.rhs.spineArgs.length = 2 := by
      simp only [hargs_r, List.length_cons, List.length_nil]
    rcases j with ⟨_ | _ | m, hj_lt⟩
    · have hr0 : mulWitnessRule.rhs.spineArgs[0] = mwVarM := by
        simp only [hargs_r, List.getElem_cons_zero]
      rw [hr0]; exact hu_m
    · have hr1 : mulWitnessRule.rhs.spineArgs[1] =
          mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1) := by
        simp only [hargs_r, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hr1]
      have hsp_sub : (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)).spineArgs =
          [mwVarN, mwInt 1] := by
        unfold mwSub
        simp only [Term.spineArgs_app, Term.spineArgs_funSym, List.nil_append, List.cons_append]
      have hlen_sub : (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)).spineArgs.length = 2 := by
        simp only [hsp_sub, List.length_cons, List.length_nil]
      refine .untypedPrec .swap .sub mulWitnessRule.lhs_not_theory hhd_l
        (by unfold mwSub; simp only [Term.spineHead_app, Term.spineHead_funSym])
        ⟨rfl, by intro h; cases h⟩ fun k ↦ ?_
      rcases k with ⟨_ | _ | r, hk_lt⟩
      · have hk0 : (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)).spineArgs[0] = mwVarN := by
          simp only [hsp_sub, List.getElem_cons_zero]
        rw [hk0]; exact hu_n
      · have hk1 : (mwSub mwVarN (mwInt 1) ty_mwVarN (ty_mwInt 1)).spineArgs[1] = mwInt 1 := by
          simp only [hsp_sub, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hk1]
        exact .untypedVal .swap mulWitnessRule.lhs_not_theory hhd_l (isValue_mwInt 1)
      · omega
    · omega

/-- Unconditional termination of the multiset-status witness LCSTRS via `terminating_of_horpo`. -/
theorem mulWitness_terminating :
    Relation.Terminating (RewriteStep mulWitnessInterp {mulWitnessRule}) :=
  terminating_of_horpo mulWitnessParams fun ρ hρ ↦ by
    rw [Set.mem_singleton_iff.mp hρ]
    exact mulWitnessRule_horpo

end Papers.arxiv_2307_13519
