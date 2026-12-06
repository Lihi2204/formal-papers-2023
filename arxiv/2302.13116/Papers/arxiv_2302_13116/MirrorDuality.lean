module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.ExtRecognition
public import Mathlib.Data.FinEnum
import Mathlib.Tactic.Linarith

/-!
# Mirror Duality for Visibly Pushdown Alphabets and Ext-Algebras

This module formalizes reversal (mirror) duality for visibly pushdown alphabets, well-matched
words, contexts, and finite $\mathrm{Ext}$-algebras, used in `Effectivity.lean` to decide both
symmetric halves of weak length-synchronicity via a single construction.

## Main definitions

* `revVPAlphabet`: mirror alphabet swapping calls and returns
* `WellMatchedWord.rev`, `Context.rev`: mirror well-matched words and contexts
* `RevMonoid`, `revOpFn`, `revExtAlgebra`, `revOpElem`, `revFreeExtHom`: opposite
  $\mathrm{Ext}$-algebra and mirror morphism

## Main results

* `wellMatched_reverse_iff`: reversal preserves well-matchedness
* `Context.rev_delta`, `Context.rev_mul`, `Context.rev_apply`: homomorphic properties of
  `Context.rev`
* `revFreeExtHom_toFunR`, `revFreeExtHom_toFunO`: evaluation of `revFreeExtHom` on mirrored words
  and contexts
-/

public section

namespace Papers.arxiv_2302_13116

/-- The mirror visibly pushdown alphabet $\overline{\Sigma}$ swapping calls and returns. -/
@[expose] def revVPAlphabet {α : Type*} (V : VPAlphabet α) : VPAlphabet α where
  kind a :=
    match V.kind a with
    | .call => .ret
    | .ret => .call
    | .int => .int

@[simp] theorem revVPAlphabet_isCall {α : Type*} (V : VPAlphabet α) (a : α) :
    (revVPAlphabet V).IsCall a ↔ V.IsRet a := by
  rw [VPAlphabet.isCall_iff, VPAlphabet.isRet_iff]; unfold revVPAlphabet; dsimp only
  cases V.kind a <;> simp
@[simp] theorem revVPAlphabet_isRet {α : Type*} (V : VPAlphabet α) (a : α) :
    (revVPAlphabet V).IsRet a ↔ V.IsCall a := by
  rw [VPAlphabet.isRet_iff, VPAlphabet.isCall_iff]; unfold revVPAlphabet; dsimp only
  cases V.kind a <;> simp
@[simp] theorem revVPAlphabet_isInt {α : Type*} (V : VPAlphabet α) (a : α) :
    (revVPAlphabet V).IsInt a ↔ V.IsInt a := by
  rw [VPAlphabet.isInt_iff, VPAlphabet.isInt_iff]; unfold revVPAlphabet; dsimp only
  cases V.kind a <;> simp

/-- Height delta of a reversed word over `revVPAlphabet V` negates the original height delta. -/
theorem heightDelta_revVPAlphabet {α : Type*} (V : VPAlphabet α) (w : List α) :
    heightDelta (revVPAlphabet V) w.reverse = -heightDelta V w := by
  induction w with
  | nil => simp [WellMatched.nil.heightDelta_eq_zero]
  | cons a w ih =>
    rw [List.reverse_cons, heightDelta_append, heightDelta_singleton, ih, heightDelta_cons]
    have ha : (revVPAlphabet V).letterDelta a = -V.letterDelta a := by
      rw [VPAlphabet.letterDelta_eq, VPAlphabet.letterDelta_eq]; unfold revVPAlphabet; dsimp only
      cases V.kind a <;> decide
    omega

/-- Reversing a word preserves well-matchedness between `V` and `revVPAlphabet V`. -/
theorem wellMatched_reverse_iff {α : Type*} {V : VPAlphabet α} {w : List α} :
    WellMatched (revVPAlphabet V) w.reverse ↔ WellMatched V w := by
  have hfwd : ∀ (V₁ : VPAlphabet α) (x : List α),
      WellMatched V₁ x → WellMatched (revVPAlphabet V₁) x.reverse := by
    intro V₁ x hx
    induction hx with
    | nil => exact .nil
    | @int c hc => exact .int ((revVPAlphabet_isInt V₁ c).mpr hc)
    | @wrap a b u ha hb _ ih =>
      have ha' : (revVPAlphabet V₁).IsRet a := (revVPAlphabet_isRet V₁ a).mpr ha
      have hb' : (revVPAlphabet V₁).IsCall b := (revVPAlphabet_isCall V₁ b).mpr hb
      simpa [List.append_assoc] using WellMatched.wrap hb' ha' ih
    | append _ _ ih1 ih2 =>
      rw [List.reverse_append]
      exact .append ih2 ih1
  have hrev_rev : revVPAlphabet (revVPAlphabet V) = V := by
    cases V with
    | mk k =>
      dsimp only [revVPAlphabet]
      congr 1; funext a; cases k a <;> rfl
  constructor
  · intro h
    have h' := hfwd (revVPAlphabet V) w.reverse h
    rw [hrev_rev, List.reverse_reverse] at h'
    exact h'
  · exact hfwd V w

/-- Mirror well-matched word `w.reverse` over `revVPAlphabet V`. -/
@[expose] def WellMatchedWord.rev {α : Type*} {V : VPAlphabet α} (w : WellMatchedWord V) :
    WellMatchedWord (revVPAlphabet V) :=
  ⟨w.val.reverse, wellMatched_reverse_iff.mpr w.prop⟩

/-- Mirror context `(v.reverse, u.reverse)` over `revVPAlphabet V`. -/
@[expose] def Context.rev {α : Type*} {V : VPAlphabet α} (c : Context V) :
    Context (revVPAlphabet V) :=
  ⟨c.right.reverse, c.left.reverse, by
    rw [← List.reverse_append]
    exact wellMatched_reverse_iff.mpr c.wellMatched⟩

@[simp] theorem Context.rev_left {α : Type*} {V : VPAlphabet α} (c : Context V) :
    c.rev.left = c.right.reverse := rfl
@[simp] theorem Context.rev_right {α : Type*} {V : VPAlphabet α} (c : Context V) :
    c.rev.right = c.left.reverse := rfl

/-- `Context.rev` preserves height delta $\Delta$. -/
theorem Context.rev_delta {α : Type*} {V : VPAlphabet α} (c : Context V) :
    c.rev.delta = c.delta := by
  rw [Context.delta_eq, Context.delta_eq]
  change heightDelta (revVPAlphabet V) c.right.reverse = heightDelta V c.left
  rw [heightDelta_revVPAlphabet]
  have h0 := c.wellMatched.heightDelta_eq_zero
  rw [heightDelta_append] at h0
  omega

/-- `Context.rev` preserves context multiplication. -/
theorem Context.rev_mul {α : Type*} {V : VPAlphabet α} (c₁ c₂ : Context V) :
    (c₁ * c₂).rev = c₁.rev * c₂.rev :=
  Context.ext (by simp [Context.rev, List.reverse_append])
    (by simp [Context.rev, List.reverse_append])

/-- `Context.rev` commutes with application to well-matched words. -/
theorem Context.rev_apply {α : Type*} {V : VPAlphabet α} (c : Context V)
    (w : WellMatchedWord V) :
    (c.apply w).rev = c.rev.apply w.rev := by
  have _ := c.left
  exact WellMatchedWord.ext (by
    simp [WellMatchedWord.rev, Context.rev, Context.apply_val, List.reverse_append,
      List.append_assoc])

/-- Opposite monoid wrapper `RevMonoid R` with reversed multiplication
`x * y = ⟨y.unop * x.unop⟩`. -/
@[ext]
structure RevMonoid (R : Type) where
  /-- Underlying element of `R`. -/
  unop : R
  deriving DecidableEq

/-- Explicit `FinEnum` instance on `RevMonoid R`. -/
instance instFinEnumRevMonoid (R : Type) [FinEnum R] : FinEnum (RevMonoid R) :=
  FinEnum.ofEquiv R
    { toFun := RevMonoid.unop
      invFun := RevMonoid.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Opposite monoid structure on `RevMonoid R`. -/
instance instMonoidRevMonoid (R : Type) [Monoid R] : Monoid (RevMonoid R) where
  one := ⟨1⟩
  mul x y := ⟨y.unop * x.unop⟩
  mul_assoc x y z := RevMonoid.ext (mul_assoc z.unop y.unop x.unop).symm
  one_mul x := RevMonoid.ext (mul_one x.unop)
  mul_one x := RevMonoid.ext (one_mul x.unop)

/-- Operator on `RevMonoid R` induced by `e : E.O`: `⟨r⟩ ↦ ⟨e(r)⟩`. -/
@[expose] def revOpFn {R : Type} [Monoid R] {E : ExtAlgebra R} (e : E.O) :
    Function.End (RevMonoid R) :=
  fun x => ⟨e.1 x.unop⟩

/-- Mirror $\mathrm{Ext}$-algebra on `RevMonoid R`. -/
@[expose] def revExtAlgebra {R : Type} [Monoid R] (E : ExtAlgebra R) :
    ExtAlgebra (RevMonoid R) where
  O := {
    carrier := { g | ∃ e : E.O, revOpFn e = g }
    one_mem' := ⟨1, funext fun x => by cases x; rfl⟩
    mul_mem' := by
      rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
      exact ⟨e₁ * e₂, rfl⟩
  }
  leftMul_mem x := ⟨E.rightMulElem x.unop, funext fun _ => rfl⟩
  rightMul_mem x := ⟨E.leftMulElem x.unop, funext fun _ => rfl⟩

/-- Canonical element of `(revExtAlgebra E).O` corresponding to `e : E.O`. -/
@[expose] def revOpElem {R : Type} [Monoid R] {E : ExtAlgebra R} (e : E.O) :
    (revExtAlgebra E).O :=
  ⟨revOpFn e, e, rfl⟩

/-- `revOpElem` is injective. -/
theorem revOpElem_injective {R : Type} [Monoid R] {E : ExtAlgebra R} :
    Function.Injective (revOpElem (E := E)) := by
  intro e₁ e₂ h
  apply Subtype.ext
  funext r
  exact congrArg RevMonoid.unop (congrFun (congrArg Subtype.val h) ⟨r⟩)

/-- Computable `DecidableEq` on `(revExtAlgebra E).O` when `R` is finite. -/
instance instDecidableEqRevExtO {R : Type} [Monoid R] [FinEnum R] [DecidableEq R]
    {E : ExtAlgebra R} : DecidableEq (revExtAlgebra E).O := fun g₁ g₂ =>
  if h : (FinEnum.toList R).all (fun r => decide (g₁.1 ⟨r⟩ = g₂.1 ⟨r⟩)) then
    isTrue (Subtype.ext (funext fun x => by
      have hall := List.all_eq_true.mp h x.unop (FinEnum.mem_toList x.unop)
      exact decide_eq_true_eq.mp hall))
  else
    isFalse fun heq => h (List.all_eq_true.mpr fun r _ => by rw [heq]; exact decide_eq_true rfl)

/-- Explicit `FinEnum` instance on `(revExtAlgebra E).O` via bijection with `E.O`. -/
instance instFinEnumRevExtO {R : Type} [Monoid R] [FinEnum R] [DecidableEq R]
    {E : ExtAlgebra R} [FinEnum E.O] : FinEnum (revExtAlgebra E).O :=
  FinEnum.ofList ((FinEnum.toList E.O).map revOpElem) fun g => by
    rcases g with ⟨fn, e, rfl⟩
    exact List.mem_map.mpr ⟨e, FinEnum.mem_toList e, rfl⟩

/-- Mirror morphism `revFreeExtHom f : FreeExtHom (revVPAlphabet V) (revExtAlgebra E)`. -/
def revFreeExtHom {α R : Type} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) : FreeExtHom (revVPAlphabet V) (revExtAlgebra E) :=
  freeExtHomOfGenerators
    (fun c =>
      let hc : V.IsInt c.1 := (revVPAlphabet_isInt V c.1).mp c.2
      ⟨f.toFunR ⟨[c.1], .int hc⟩⟩)
    (fun a b =>
      let ha : V.IsRet a.1 := (revVPAlphabet_isCall V a.1).mp a.2
      let hb : V.IsCall b.1 := (revVPAlphabet_isRet V b.1).mp b.2
      revOpElem (f.toFunO (Context.ofCallRet hb ha)))

/-- Evaluation of `revFreeExtHom f` on mirrored well-matched words. -/
theorem revFreeExtHom_toFunR {α R : Type} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (w : WellMatchedWord V) :
    (revFreeExtHom f).toFunR w.rev = ⟨f.toFunR w⟩ := by
  have hmain : ∀ {val : List α} (prop : WellMatched V val),
      (revFreeExtHom f).toFunR (⟨val, prop⟩ : WellMatchedWord V).rev =
        ⟨f.toFunR ⟨val, prop⟩⟩ := by
    intro val prop
    induction prop with
    | nil =>
      change (revFreeExtHom f).toFunR 1 = ⟨f.toFunR 1⟩
      rw [map_one, map_one]; rfl
    | @int c hc =>
      have hc' : (revVPAlphabet V).IsInt c := (revVPAlphabet_isInt V c).mpr hc
      have hw : (⟨[c], .int hc⟩ : WellMatchedWord V).rev = ⟨[c], .int hc'⟩ := rfl
      rw [hw]
      unfold revFreeExtHom
      rw [freeExtHomOfGenerators_int _ _ c hc']
    | @wrap a b u ha hb hu ih =>
      have ha' : (revVPAlphabet V).IsRet a := (revVPAlphabet_isRet V a).mpr ha
      have hb' : (revVPAlphabet V).IsCall b := (revVPAlphabet_isCall V b).mpr hb
      have hw : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord V) =
          (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
        WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
      have hcr : (Context.ofCallRet ha hb).rev = Context.ofCallRet hb' ha' :=
        Context.ext (by simp) (by simp)
      rw [hw, Context.rev_apply, hcr, ← (revFreeExtHom f).map_apply, ih, ← f.map_apply]
      unfold revFreeExtHom
      rw [freeExtHomOfGenerators_callRet _ _ b a hb' ha']
      rfl
    | @append u v hu hv ih1 ih2 =>
      have hw : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
      have hrev_mul : (⟨u, hu⟩ * ⟨v, hv⟩ : WellMatchedWord V).rev =
          (⟨v, hv⟩ : WellMatchedWord V).rev * (⟨u, hu⟩ : WellMatchedWord V).rev :=
        WellMatchedWord.ext List.reverse_append
      rw [hw, hrev_mul, map_mul, map_mul, ih1, ih2]
      rfl
  exact hmain w.prop

/-- Evaluation of `revFreeExtHom f` on mirrored contexts. -/
theorem revFreeExtHom_toFunO {α R : Type} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (c : Context V) :
    (revFreeExtHom f).toFunO c.rev = revOpElem (f.toFunO c) := by
  have hgen : ∀ s : StairFactorization V,
      (revFreeExtHom f).toFunO s.toContext.rev = revOpElem (f.toFunO s.toContext) := by
    intro s
    induction s with
    | base x y =>
      have hctx : (StairFactorization.base x y).toContext =
          Context.ofLeft x * Context.ofRight y :=
        Context.ext (by simp) (by simp)
      have hrl : (Context.ofLeft x).rev = Context.ofRight x.rev :=
        Context.ext (by simp [WellMatchedWord.rev]) (by simp [WellMatchedWord.rev])
      have hrr : (Context.ofRight y).rev = Context.ofLeft y.rev :=
        Context.ext (by simp [WellMatchedWord.rev]) (by simp [WellMatchedWord.rev])
      rw [hctx, Context.rev_mul, hrl, hrr, map_mul, map_mul,
        (revFreeExtHom f).map_rightMul, (revFreeExtHom f).map_leftMul,
        f.map_leftMul, f.map_rightMul, revFreeExtHom_toFunR, revFreeExtHom_toFunR]
      rfl
    | step x y a b ha hb rest ih =>
      have ha' : (revVPAlphabet V).IsRet a := (revVPAlphabet_isRet V a).mpr ha
      have hb' : (revVPAlphabet V).IsCall b := (revVPAlphabet_isCall V b).mpr hb
      have hctx : (StairFactorization.step x y a b ha hb rest).toContext =
          Context.ofLeft x * Context.ofRight y * Context.ofCallRet ha hb * rest.toContext :=
        Context.ext (by simp [List.append_assoc]) (by simp)
      have hrl : (Context.ofLeft x).rev = Context.ofRight x.rev :=
        Context.ext (by simp [WellMatchedWord.rev]) (by simp [WellMatchedWord.rev])
      have hrr : (Context.ofRight y).rev = Context.ofLeft y.rev :=
        Context.ext (by simp [WellMatchedWord.rev]) (by simp [WellMatchedWord.rev])
      have hcr : (Context.ofCallRet ha hb).rev = Context.ofCallRet hb' ha' :=
        Context.ext (by simp) (by simp)
      rw [hctx, Context.rev_mul, Context.rev_mul, Context.rev_mul, hrl, hrr, hcr,
        map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        (revFreeExtHom f).map_rightMul, (revFreeExtHom f).map_leftMul,
        f.map_leftMul, f.map_rightMul, revFreeExtHom_toFunR, revFreeExtHom_toFunR, ih]
      have hcall : (revFreeExtHom f).toFunO (Context.ofCallRet hb' ha') =
          revOpElem (f.toFunO (Context.ofCallRet ha hb)) := by
        unfold revFreeExtHom
        rw [freeExtHomOfGenerators_callRet _ _ b a hb' ha']
      rw [hcall]
      rfl
  simpa [stairFactor_toContext] using hgen (stairFactor c)

end Papers.arxiv_2302_13116
