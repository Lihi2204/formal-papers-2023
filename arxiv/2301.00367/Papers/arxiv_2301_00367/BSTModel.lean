module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import PaperLib.Order.Filter.GoodUltrafilter.Basic
public import Mathlib.ModelTheory.Ultraproducts
public import Papers.arxiv_2301_00367.BSTDefs

import PaperLib.ModelTheory.Saturation.GoodUltraproduct
import PaperLib.ModelTheory.Saturation.KappaOneStep
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Consistency Model of Bounded Set Theory (`BST`)

This module constructs a genuine, non-vacuous standard-based model of Bounded Set Theory (`BST`)
under standard Lean axioms, and proves the existence of nonstandard natural numbers in any `BST`
extension.

Specifically, for any index type `J : Type v` and ultrafilter `U : Ultrafilter J`, we form the
*bounded ultrapower* `BoundedUltrapower U` consisting of those elements of the ultrapower
`FirstOrder.Language.Ultrapower U ZFSet.{u}` that lie inside a standard set `Ultrapower.const U A`.
Using Tarski–Vaught (`FirstOrder.Language.Embedding.toElementaryEmbedding`), we show that
`BoundedUltrapower U` is an elementary substructure of `Ultrapower U ZFSet.{u}`, so the diagonal
map `ZFSet.{u} → BoundedUltrapower U` is an elementary embedding satisfying Boundedness (`B`).
When `J : Type (u + 1)` and `U` is sequentially countably incomplete and `(#ZFSet.{u})⁺`-good,
Keisler's saturation theorem (`Ultrafilter.isLambdaSaturated_ultrapower_of_isKappaGood`) yields
Bounded Idealization (`BI`).

## Main declarations

- `Papers.arxiv_2301_00367.BoundedUltrapower` : Elements of `Ultrapower U ZFSet.{u}` bounded
  by a standard set.
- `Papers.arxiv_2301_00367.boundedUltrapowerIncl` : Elementary inclusion of
  `BoundedUltrapower U` into `Ultrapower U ZFSet.{u}`.
- `Papers.arxiv_2301_00367.boundedUltrapowerEmb` : Canonical elementary embedding of `ZFSet.{u}`
  into `BoundedUltrapower U`.
- `Papers.arxiv_2301_00367.isBSTExtension_boundedUltrapowerEmb` : `BoundedUltrapower U` models
  `IsBSTExtension` whenever `U` is sequentially countably incomplete and `(#ZFSet.{u})⁺`-good.
- `Papers.arxiv_2301_00367.exists_isBSTExtension` : Unconditional existence of a `BST` extension
  of `ZFSet.{u}`.
- `Papers.arxiv_2301_00367.exists_nonstandard_nat` : Every `BST` extension contains a nonstandard
  element of `ZFSet.omega`.

## Source correspondence

- `main.tex` (`arXiv:2301.00367`):
  - Section 2 (, lines 294–321): axioms `B`, `T`, `S`, `BI` (consistency model).
  - Subsection 3.1 (lines 428–434): existence of nonstandard integers in `ℕ`.

## Formalization Notes

None.
-/

public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Papers.arxiv_2301_00367

private lemma relMap_ultrapower_memSymb_iff {J : Type v} (U : Ultrafilter J)
    (f g : J → ZFSet.{u}) :
    RelMap (L := Language.set) memSymb
      ![(f : Ultrapower U ZFSet.{u}), (g : Ultrapower U ZFSet.{u})] ↔
        ∀ᶠ j in (U : Filter J), f j ∈ g j := by
  let xs : Fin 2 → J → ZFSet.{u} := ![f, g]
  have hxs : (fun i : Fin 2 ↦ (xs i : Ultrapower U ZFSet.{u})) =
      ![(f : Ultrapower U ZFSet.{u}), (g : Ultrapower U ZFSet.{u})] := by
    ext i; fin_cases i <;> rfl
  rw [← hxs]
  refine (relMap_quotient_mk' ((U : Filter J).productSetoid fun _ ↦ ZFSet.{u})
    memSymb xs).trans ?_
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun j ↦ ?_)
  have h0 : (fun i : Fin 2 ↦ xs i j) = ![f j, g j] := by
    ext i; fin_cases i <;> rfl
  rw [h0, ZFSet.relMap_memSymb]
  rfl

private lemma relMap_ultrapower_const_iff {J : Type v} (U : Ultrafilter J)
    (f : J → ZFSet.{u}) (A : ZFSet.{u}) :
    RelMap (L := Language.set) memSymb
      ![(f : Ultrapower U ZFSet.{u}), Ultrapower.const U A] ↔
        ∀ᶠ j in (U : Filter J), f j ∈ A :=
  relMap_ultrapower_memSymb_iff U f (fun _ ↦ A)

private lemma nat_toZFSet_injective :
    Function.Injective (fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet) :=
  Ordinal.toZFSet_injective.comp Nat.cast_injective

private lemma nat_toZFSet_mem_omega (n : ℕ) :
    (n : Ordinal.{u}).toZFSet ∈ ZFSet.omega.{u} := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  exact ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, rfl⟩

private lemma aleph0_le_card_zfSet : (ℵ₀ : Cardinal.{u + 1}) ≤ #ZFSet.{u} := by
  have : Infinite ZFSet.{u} :=
    Infinite.of_injective (fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet) nat_toZFSet_injective
  exact Cardinal.aleph0_le_mk ZFSet.{u}

/-- The *bounded ultrapower* of `ZFSet.{u}` along an ultrafilter `U : Ultrafilter J`, consisting
of those elements of `Ultrapower U ZFSet.{u}` bounded above in membership by a standard set. -/
@[expose] def BoundedUltrapower {J : Type v} (U : Ultrafilter J) : Type (max (u + 1) v) :=
  { x : Ultrapower U ZFSet.{u} //
    ∃ A : ZFSet.{u}, RelMap (L := Language.set) memSymb ![x, Ultrapower.const U A] }

/-- Membership structure on `BoundedUltrapower U` induced from `Ultrapower U ZFSet.{u}`. -/
@[instance_reducible]
instance instSetStructureBoundedUltrapower {J : Type v} (U : Ultrafilter J) :
    Language.set.Structure (BoundedUltrapower.{u} U) :=
  Language.setStructureOfRel fun x y ↦ RelMap (L := Language.set) memSymb ![x.1, y.1]

/-- Membership in `BoundedUltrapower U` reduces to membership in `Ultrapower U ZFSet.{u}`. -/
@[simp]
lemma memM_boundedUltrapower_iff {J : Type v} {U : Ultrafilter J}
    {x y : BoundedUltrapower.{u} U} :
    memM x y ↔ RelMap (L := Language.set) memSymb ![x.1, y.1] := by
  rw [memM_iff]
  exact Language.relMap_memSymb_setStructureOfRel _ _

private def boundedUltrapowerValEmb {J : Type v} (U : Ultrafilter J) :
    BoundedUltrapower.{u} U ↪[Language.set] Ultrapower U ZFSet.{u} where
  toFun x := x.1
  inj' := Subtype.val_injective
  map_rel' {n} r {xs} := by
    obtain rfl : n = 2 := by
      cases r
      rfl
    obtain rfl : r = memSymb := Language.set.relation_eq_memSymb r
    have hxs : (fun i : Fin 2 ↦ (xs i).1) = ![(xs 0).1, (xs 1).1] := by
      ext i; fin_cases i <;> rfl
    have hxs' : xs = ![xs 0, xs 1] := by
      ext i; fin_cases i <;> rfl
    change RelMap (L := Language.set) memSymb (fun i : Fin 2 ↦ (xs i).1) ↔
      RelMap (L := Language.set) memSymb xs
    rw [hxs]
    conv_rhs => rw [hxs']
    exact (Language.relMap_memSymb_setStructureOfRel
      (fun a b : BoundedUltrapower.{u} U ↦ RelMap (L := Language.set) memSymb ![a.1, b.1])
      ![xs 0, xs 1]).symm

/-- Tarski–Vaught elementary inclusion of `BoundedUltrapower U` into `Ultrapower U ZFSet.{u}`. -/
noncomputable def boundedUltrapowerIncl {J : Type v} (U : Ultrafilter J) :
    BoundedUltrapower.{u} U ↪ₑ[Language.set] Ultrapower U ZFSet.{u} :=
  (boundedUltrapowerValEmb U).toElementaryEmbedding fun n φ x a ha ↦ by
    classical
    have hbound : ∀ k : Fin n, ∃ (f : J → ZFSet.{u}) (B : ZFSet.{u}),
        (x k).1 = (f : Ultrapower U ZFSet.{u}) ∧ ∀ᶠ j in (U : Filter J), f j ∈ B := by
      intro k
      obtain ⟨B, hB⟩ := (x k).2
      refine Filter.Germ.inductionOn (x k).1 (fun f hBf ↦ ⟨f, B, rfl, ?_⟩) hB
      exact (relMap_ultrapower_const_iff U f B).mp hBf
    choose f B hfx hfB using hbound
    refine Filter.Germ.inductionOn a (fun g hga ↦ ?_) ha
    let gU : Ultrapower U ZFSet.{u} := (g : Filter.Germ (U : Filter J) ZFSet.{u})
    have hga0 : φ.Realize Empty.elim (Fin.snoc (boundedUltrapowerValEmb U ∘ x) gU) := by
      rw [Subsingleton.elim Empty.elim (@default (Empty → Ultrapower U ZFSet.{u})
        Unique.instInhabited)]
      exact hga
    have hsnoc : (Fin.snoc (boundedUltrapowerValEmb U ∘ x) gU :
          Fin (n + 1) → Ultrapower U ZFSet.{u}) =
        fun i ↦ (((Fin.snoc f g : Fin (n + 1) → J → ZFSet.{u}) i) :
          Ultrapower U ZFSet.{u}) := by
      ext i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_last]
        rfl
      | cast k =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]
        exact hfx k
    have hdef : (Empty.elim : Empty → Ultrapower U ZFSet.{u}) =
        fun z ↦ (((Empty.elim z : J → ZFSet.{u})) : Ultrapower U ZFSet.{u}) :=
      funext fun z ↦ Empty.elim z
    have hga' : φ.Realize (fun z ↦ (((Empty.elim z : J → ZFSet.{u})) :
          Ultrapower U ZFSet.{u}))
        (fun i ↦ (((Fin.snoc f g : Fin (n + 1) → J → ZFSet.{u}) i) :
          Ultrapower U ZFSet.{u})) := by
      rw [← hdef, ← hsnoc]
      exact hga0
    have hlos := (Ultraproduct.boundedFormula_realize_cast (u := U) φ
      (fun z ↦ (Empty.elim z : J → ZFSet.{u})) (Fin.snoc f g)).mp hga'
    have hall_ev : ∀ᶠ j in (U : Filter J), ∀ k : Fin n, f k j ∈ B k :=
      Filter.eventually_all.mpr hfB
    let yChoice : (Π k : Fin n, B k) → ZFSet.{u} := fun b ↦
      if h : ∃ z : ZFSet.{u},
          φ.Realize (default : Empty → ZFSet.{u}) (Fin.snoc (fun k ↦ (b k).1) z)
      then h.choose else ∅
    let D : ZFSet.{u} := ZFSet.range yChoice
    let h : J → ZFSet.{u} := fun j ↦
      if hj : ∀ k : Fin n, f k j ∈ B k then yChoice (fun k ↦ ⟨f k j, hj k⟩) else ∅
    have hhD : ∀ᶠ j in (U : Filter J), h j ∈ D := by
      filter_upwards [hall_ev] with j hj
      dsimp only [h]
      split_ifs
      exact ZFSet.mem_range.mpr ⟨fun k ↦ ⟨f k j, hj k⟩, rfl⟩
    let hU : Ultrapower U ZFSet.{u} := (h : Ultrapower U ZFSet.{u})
    let b : BoundedUltrapower.{u} U :=
      ⟨hU, ⟨D, (relMap_ultrapower_const_iff U h D).mpr hhD⟩⟩
    refine ⟨b, ?_⟩
    have hreal_ev : ∀ᶠ j in (U : Filter J),
        φ.Realize (fun i : Empty ↦ (Empty.elim i : J → ZFSet.{u}) j)
          (fun i : Fin (n + 1) ↦ (Fin.snoc f h : Fin (n + 1) → J → ZFSet.{u}) i j) := by
      filter_upwards [hall_ev, hlos] with j hj hgj
      have hex : ∃ z : ZFSet.{u},
          φ.Realize (default : Empty → ZFSet.{u}) (Fin.snoc (fun k ↦ f k j) z) := by
        refine ⟨g j, ?_⟩
        have hvec : (fun i : Fin (n + 1) ↦
            (Fin.snoc f g : Fin (n + 1) → J → ZFSet.{u}) i j) =
            Fin.snoc (fun k ↦ f k j) (g j) := by
          ext i
          induction i using Fin.lastCases with
          | last => simp
          | cast k => simp
        have heq_empty : (fun i : Empty ↦ (Empty.elim i : J → ZFSet.{u}) j) = default :=
          funext fun z ↦ Empty.elim z
        rw [← hvec, ← heq_empty]
        exact hgj
      have hh_eq : h j = yChoice (fun k ↦ ⟨f k j, hj k⟩) := by
        dsimp only [h]
        split_ifs
        rfl
      have hspec : φ.Realize (default : Empty → ZFSet.{u})
          (Fin.snoc (fun k ↦ f k j) (h j)) := by
        rw [hh_eq]
        dsimp only [yChoice]
        split_ifs
        exact hex.choose_spec
      have hvec : (fun i : Fin (n + 1) ↦
          (Fin.snoc f h : Fin (n + 1) → J → ZFSet.{u}) i j) =
          Fin.snoc (fun k ↦ f k j) (h j) := by
        ext i
        induction i using Fin.lastCases with
        | last => simp
        | cast k => simp
      have heq_empty : (fun i : Empty ↦ (Empty.elim i : J → ZFSet.{u}) j) = default :=
        funext fun z ↦ Empty.elim z
      rw [hvec, heq_empty]
      exact hspec
    have hcast := (Ultraproduct.boundedFormula_realize_cast (u := U) φ
      (fun z ↦ (Empty.elim z : J → ZFSet.{u})) (Fin.snoc f h)).mpr hreal_ev
    have hsnoc_b : (Fin.snoc (boundedUltrapowerValEmb U ∘ x)
        (boundedUltrapowerValEmb U b) : Fin (n + 1) → Ultrapower U ZFSet.{u}) =
        fun i ↦ (((Fin.snoc f h : Fin (n + 1) → J → ZFSet.{u}) i) :
          Ultrapower U ZFSet.{u}) := by
      ext i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_last]
        rfl
      | cast k =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]
        exact hfx k
    have hdef_b : (@default (Empty → Ultrapower U ZFSet.{u}) Unique.instInhabited) =
        fun z ↦ (((Empty.elim z : J → ZFSet.{u})) : Ultrapower U ZFSet.{u}) :=
      funext fun z ↦ Empty.elim z
    rw [hdef_b, hsnoc_b]
    exact hcast

/-- Application of `boundedUltrapowerIncl` is subtype coercion. -/
@[simp]
lemma boundedUltrapowerIncl_apply {J : Type v} (U : Ultrafilter J)
    (x : BoundedUltrapower.{u} U) :
    boundedUltrapowerIncl U x = x.1 := by
  rfl

private def boundedUltrapowerEmbFun {J : Type v} (U : Ultrafilter J) (a : ZFSet.{u}) :
    BoundedUltrapower.{u} U :=
  ⟨Ultrapower.const U a, ⟨{a}, (relMap_ultrapower_const_iff U (fun _ ↦ a) {a}).mpr
    (Filter.Eventually.of_forall fun _ ↦ ZFSet.mem_singleton.mpr rfl)⟩⟩

/-- Canonical elementary embedding of `ZFSet.{u}` into `BoundedUltrapower U`. -/
noncomputable def boundedUltrapowerEmb {J : Type v} (U : Ultrafilter J) :
    ZFSet.{u} ↪ₑ[Language.set] BoundedUltrapower.{u} U where
  toFun := boundedUltrapowerEmbFun U
  map_formula' {n} φ x := by
    have h1 := ((boundedUltrapowerIncl U).map_formula φ
      (boundedUltrapowerEmbFun U ∘ x)).symm
    have hcomp : boundedUltrapowerIncl U ∘ (boundedUltrapowerEmbFun U ∘ x) =
        Ultrapower.const U ∘ x := rfl
    rw [hcomp, Ultrapower.formula_realize_const] at h1
    exact h1

/-- Evaluation of `boundedUltrapowerEmb` in the ambient ultrapower equals `Ultrapower.const`. -/
@[simp]
lemma boundedUltrapowerEmb_val {J : Type v} (U : Ultrafilter J) (a : ZFSet.{u}) :
    (boundedUltrapowerEmb U a).1 = Ultrapower.const U a := by
  rfl

/-- Every element of `BoundedUltrapower U` satisfies Boundedness (`B`) with respect to
`boundedUltrapowerEmb U`. -/
lemma bounded_boundedUltrapowerEmb {J : Type v} (U : Ultrafilter J)
    (x : BoundedUltrapower.{u} U) :
    ∃ A : ZFSet.{u}, memM x (boundedUltrapowerEmb U A) := by
  obtain ⟨A, hA⟩ := x.2
  exact ⟨A, memM_boundedUltrapower_iff.mpr hA⟩

/-- If `J : Type (u + 1)` and `U : Ultrafilter J` is sequentially countably incomplete and
`(#ZFSet.{u})⁺`-good, then `boundedUltrapowerEmb U` is a model of `IsBSTExtension`. -/
theorem isBSTExtension_boundedUltrapowerEmb {J : Type (u + 1)} (U : Ultrafilter J)
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter J))
    (hU_good : PaperLib.Filter.IsKappaGood (U : Filter J) (Order.succ (#ZFSet.{u}))) :
    IsBSTExtension (boundedUltrapowerEmb.{u} U) where
  bounded := bounded_boundedUltrapowerEmb U
  bounded_idealization {n} φ p A := by
    classical
    constructor
    · intro hs
      have hbound : ∀ k : Fin n, ∃ (f : J → ZFSet.{u}) (B : ZFSet.{u}),
          (p k).1 = (f : Ultrapower U ZFSet.{u}) ∧ ∀ᶠ j in (U : Filter J), f j ∈ B := by
        intro k
        obtain ⟨B, hB⟩ := (p k).2
        refine Filter.Germ.inductionOn (p k).1 (fun f hBf ↦ ⟨f, B, rfl, ?_⟩) hB
        exact (relMap_ultrapower_const_iff U f B).mp hBf
      choose f B hpf hfB using hbound
      let _ : Small.{u} (Finset A) := small_of_injective Finset.coe_injective
      let yChoice : Finset A × (Π k : Fin n, B k) → ZFSet.{u} := fun sb ↦
        if h : ∃ z : ZFSet.{u},
            ∀ a ∈ sb.1, φ.Realize (Sum.elim (fun k ↦ (sb.2 k).1) ![a.1, z])
        then h.choose else ∅
      let D : ZFSet.{u} := ZFSet.range yChoice
      have hL : Cardinal.lift.{u + 1} Language.set.card <
          Order.succ (Cardinal.lift.{0} (#ZFSet.{u})) := by
        rw [Language.set.card_eq_one]
        simpa using Order.lt_succ_iff.mpr (le_trans (by norm_num) aleph0_le_card_zfSet)
      have hsat : Language.set.IsLambdaSaturated (Ultrapower U ZFSet.{u})
          (Order.succ (#ZFSet.{u})) :=
        Ultrafilter.isLambdaSaturated_ultrapower_of_isKappaGood ZFSet.{u}
          aleph0_le_card_zfSet hU_inc hU_good hL
      let Idx : Type (u + 1) := Option (Fin n) ⊕ A
      have hIdx : #Idx < Order.succ (#ZFSet.{u}) := by
        rw [Order.lt_succ_iff]
        have hopt : Cardinal.lift.{u + 1} #(Option (Fin n)) ≤ #ZFSet.{u} := by
          have hfin_le : #(Option (Fin n)) ≤ (ℵ₀ : Cardinal.{0}) :=
            (Cardinal.lt_aleph0_of_finite _).le
          have hlift : Cardinal.lift.{u + 1} #(Option (Fin n)) ≤
              (ℵ₀ : Cardinal.{u + 1}) := by
            simp
          exact le_trans hlift aleph0_le_card_zfSet
        have hA_le' : Cardinal.lift.{0, u + 1} #A ≤ #ZFSet.{u} := by
          simpa using Cardinal.mk_subtype_le (fun z : ZFSet.{u} ↦ z ∈ A)
        rw [Cardinal.mk_sum]
        exact Cardinal.add_le_of_le aleph0_le_card_zfSet hopt hA_le'
      let param : Idx → Ultrapower U ZFSet.{u} :=
        Sum.elim (fun o ↦ Option.elim o (Ultrapower.const U D) (fun k ↦ (p k).1))
          (fun a : A ↦ Ultrapower.const U a.1)
      let ψD : Language.set.Formula (Idx ⊕ Unit) :=
        (Term.var (Sum.inl (Sum.inr ()))).bdMem
          (Term.var (Sum.inl (Sum.inl (Sum.inl none))))
      let relabelVar (a : A) : Fin n ⊕ Fin 2 → Idx ⊕ Unit :=
        Sum.elim (fun k ↦ Sum.inl (Sum.inl (some k)))
          ![Sum.inl (Sum.inr a), Sum.inr ()]
      let ψ (a : A) : Language.set.Formula (Idx ⊕ Unit) :=
        φ.relabel (relabelVar a)
      let T : Set (Language.set.Formula (Idx ⊕ Unit)) := insert ψD (Set.range ψ)
      have hrelabel_eq : ∀ (a : A) (y : Ultrapower U ZFSet.{u}),
          Sum.elim param (fun _ : Unit ↦ y) ∘ relabelVar a =
            Sum.elim (fun k ↦ (p k).1) ![Ultrapower.const U a.1, y] := by
        intro a y
        ext z
        rcases z with k | i
        · rfl
        · fin_cases i <;> rfl
      have hfin : Language.set.IsFinitelySatisfiableOver param T := by
        rw [Language.isFinitelySatisfiableOver_iff]
        intro t ht
        let s : Finset A := t.biUnion fun χ ↦
          if h : ∃ a : A, ψ a = χ then {h.choose} else ∅
        obtain ⟨y_s, hy_s⟩ := hs s
        have hy_s' : ∀ a ∈ s, φ.Realize
            (Sum.elim (fun k ↦ (p k).1) ![Ultrapower.const U a.1, y_s.1]) := by
          intro a ha
          have h1 := hy_s a ha
          have h2 := ((boundedUltrapowerIncl U).map_formula φ
            (Sum.elim p ![boundedUltrapowerEmb U a.1, y_s])).mpr h1
          have hcomp : boundedUltrapowerIncl U ∘ Sum.elim p ![boundedUltrapowerEmb U a.1, y_s] =
              Sum.elim (fun k ↦ (p k).1) ![Ultrapower.const U a.1, y_s.1] := by
            ext z
            rcases z with k | i
            · rfl
            · fin_cases i <;> rfl
          rwa [hcomp] at h2
        refine Filter.Germ.inductionOn y_s.1 (fun g hgs ↦ ?_) hy_s'
        have hlos_s : ∀ᶠ j in (U : Filter J),
            ∀ a ∈ s, φ.Realize (Sum.elim (fun k ↦ f k j) ![a.1, g j]) := by
          rw [Filter.eventually_all_finset]
          intro a ha
          have ha' : φ.Realize (Sum.elim (fun k ↦ (p k).1)
              ![Ultrapower.const U a.1, (g : Ultrapower U ZFSet.{u})]) := hgs a ha
          let xvec : Fin n ⊕ Fin 2 → J → ZFSet.{u} :=
            Sum.elim f ![fun _ ↦ a.1, g]
          have hxvec : (fun z ↦ (xvec z : Ultrapower U ZFSet.{u})) =
              Sum.elim (fun k ↦ (p k).1)
                ![Ultrapower.const U a.1, (g : Ultrapower U ZFSet.{u})] := by
            ext z
            rcases z with k | i
            · exact (hpf k).symm
            · fin_cases i <;> rfl
          rw [← hxvec] at ha'
          have hlos := (Ultraproduct.realize_formula_cast (u := U) φ xvec).mp ha'
          refine hlos.mono fun j hj ↦ ?_
          have hjvec : (fun z ↦ xvec z j) = Sum.elim (fun k ↦ f k j) ![a.1, g j] := by
            ext z
            rcases z with k | i
            · rfl
            · fin_cases i <;> rfl
          rwa [← hjvec]
        have hall_ev : ∀ᶠ j in (U : Filter J), ∀ k : Fin n, f k j ∈ B k :=
          Filter.eventually_all.mpr hfB
        let yRep : J → ZFSet.{u} := fun j ↦
          if hj : ∀ k : Fin n, f k j ∈ B k then yChoice (s, fun k ↦ ⟨f k j, hj k⟩) else ∅
        let yU : Ultrapower U ZFSet.{u} := (yRep : Ultrapower U ZFSet.{u})
        refine ⟨fun _ ↦ yU, fun χ hχt ↦ ?_⟩
        have hχT : χ ∈ T := ht hχt
        rcases Set.mem_insert_iff.mp hχT with rfl | ⟨a, rfl⟩
        · have hyD : ∀ᶠ j in (U : Filter J), yRep j ∈ D := by
            filter_upwards [hall_ev] with j hj
            dsimp only [yRep]
            split_ifs
            exact ZFSet.mem_range.mpr ⟨(s, fun k ↦ ⟨f k j, hj k⟩), rfl⟩
          have hyD_rel : RelMap (L := Language.set) memSymb ![yU, Ultrapower.const U D] :=
            (relMap_ultrapower_const_iff U yRep D).mpr hyD
          dsimp only [ψD]
          rw [Formula.Realize, Term.realize_bdMem]
          exact hyD_rel
        · have ha_s : ∃ a₀ : A, ψ a₀ = ψ a := ⟨a, rfl⟩
          have ha0 : ha_s.choose ∈ s := by
            simp only [s, Finset.mem_biUnion]
            exact ⟨ψ a, hχt, by simp [ha_s]⟩
          have ha0_eq : ψ ha_s.choose = ψ a := ha_s.choose_spec
          rw [← ha0_eq]
          dsimp only [ψ]
          rw [Formula.realize_relabel, hrelabel_eq]
          let xvec : Fin n ⊕ Fin 2 → J → ZFSet.{u} :=
            Sum.elim f ![fun _ ↦ ha_s.choose.1, yRep]
          have hxvec : (fun z ↦ (xvec z : Ultrapower U ZFSet.{u})) =
              Sum.elim (fun k ↦ (p k).1) ![Ultrapower.const U ha_s.choose.1, yU] := by
            ext z
            rcases z with k | i
            · exact (hpf k).symm
            · fin_cases i <;> rfl
          rw [← hxvec]
          refine (Ultraproduct.realize_formula_cast (u := U) φ xvec).mpr ?_
          filter_upwards [hall_ev, hlos_s] with j hj hgj
          have hex : ∃ z : ZFSet.{u},
              ∀ a' ∈ s, φ.Realize (Sum.elim (fun k ↦ f k j) ![a'.1, z]) := ⟨g j, hgj⟩
          have hy_eq : yRep j = yChoice (s, fun k ↦ ⟨f k j, hj k⟩) := by
            dsimp only [yRep]
            split_ifs
            rfl
          have hspec : φ.Realize (Sum.elim (fun k ↦ f k j) ![ha_s.choose.1, yRep j]) := by
            rw [hy_eq]
            dsimp only [yChoice]
            split_ifs
            exact hex.choose_spec ha_s.choose ha0
          have hjvec : (fun z ↦ xvec z j) =
              Sum.elim (fun k ↦ f k j) ![ha_s.choose.1, yRep j] := by
            ext z
            rcases z with k | i
            · rfl
            · fin_cases i <;> rfl
          rwa [hjvec]
      rw [Language.isLambdaSaturated_iff_forall_isFinitelySatisfiableOver] at hsat
      obtain ⟨y, hy⟩ := hsat hIdx param T hfin
      have hyD : RelMap (L := Language.set) memSymb ![y, Ultrapower.const U D] := by
        have hψD := hy ψD (Set.mem_insert _ _)
        simpa [ψD, Formula.Realize, Term.realize_bdMem, param] using hψD
      let yB : BoundedUltrapower.{u} U := ⟨y, ⟨D, hyD⟩⟩
      refine ⟨yB, fun a ↦ ?_⟩
      have hψa := hy (ψ a) (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
      dsimp only [ψ] at hψa
      rw [Formula.realize_relabel, hrelabel_eq] at hψa
      have hcomp : boundedUltrapowerIncl U ∘ Sum.elim p ![boundedUltrapowerEmb U a.1, yB] =
          Sum.elim (fun k ↦ (p k).1) ![Ultrapower.const U a.1, y] := by
        ext z
        rcases z with k | i
        · rfl
        · fin_cases i <;> rfl
      rw [← hcomp] at hψa
      exact ((boundedUltrapowerIncl U).map_formula φ
        (Sum.elim p ![boundedUltrapowerEmb U a.1, yB])).mp hψa
    · rintro ⟨y, hy⟩ s
      exact ⟨y, fun a _ ↦ hy a⟩

private lemma exists_indep_finset_family (α : Type*) [Infinite α] :
    ∃ fam : Set α → α → Finset α,
      ∀ (S : Finset (Set α)) (v : Set α → Finset α), ∃ x : α, ∀ A ∈ S, fam A x = v A := by
  classical
  let Y := Σ s : Finset α, (s.powerset → Finset α)
  have hα_inf : ℵ₀ ≤ #α := Cardinal.aleph0_le_mk α
  have hfin_card : #(Finset α) = #α := Cardinal.mk_finset_of_infinite α
  have hY_le : #Y ≤ #α := by
    rw [Cardinal.mk_sigma]
    have hterm : ∀ s : Finset α, #(s.powerset → Finset α) ≤ #α := fun s ↦ by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hfin_card, Cardinal.mk_coe_finset]
      exact Cardinal.pow_le hα_inf Cardinal.natCast_lt_aleph0
    calc Cardinal.sum (fun s : Finset α ↦ #(s.powerset → Finset α))
        ≤ Cardinal.sum (fun _ : Finset α ↦ #α) := Cardinal.sum_le_sum _ _ hterm
      _ = #(Finset α) * #α := Cardinal.sum_const' _ _
      _ = #α * #α := by rw [hfin_card]
      _ = #α := Cardinal.mul_eq_self hα_inf
  have hα_le : #α ≤ #Y :=
    Cardinal.mk_le_of_injective (f := fun a : α ↦ (⟨{a}, fun _ ↦ ∅⟩ : Y)) fun a b hab ↦
      Finset.singleton_injective (congrArg Sigma.fst hab)
  obtain ⟨eY⟩ := Cardinal.eq.mp (le_antisymm hY_le hα_le)
  let fam : Set α → α → Finset α := fun A x ↦
    let p := eY.symm x
    p.2 ⟨p.1.filter (· ∈ A), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  refine ⟨fam, fun S v ↦ ?_⟩
  let aDefault : α := Nonempty.some inferInstance
  let sep : S × S → α := fun p ↦
    if h : ∃ w : α, (w ∈ p.1.1) ≠ (w ∈ p.2.1) then h.choose else aDefault
  let s : Finset α := (Finset.univ : Finset (S × S)).image sep
  have hinj : ∀ A ∈ S, ∀ B ∈ S, s.filter (· ∈ A) = s.filter (· ∈ B) → A = B := by
    intro A hA B hB hfilt
    by_contra hne
    have hex : ∃ w : α, (w ∈ A) ≠ (w ∈ B) := by
      by_contra hall
      push Not at hall
      exact hne (Set.ext fun w ↦ eq_iff_iff.mp (hall w))
    let w := sep (⟨A, hA⟩, ⟨B, hB⟩)
    have hw_mem : w ∈ s := Finset.mem_image.mpr ⟨(⟨A, hA⟩, ⟨B, hB⟩), Finset.mem_univ _, rfl⟩
    have hw_spec : (w ∈ A) ≠ (w ∈ B) := by
      dsimp only [w, sep]
      rw [dite_eq_left hex]
      exact hex.choose_spec
    have hiff : w ∈ s.filter (· ∈ A) ↔ w ∈ s.filter (· ∈ B) := by rw [hfilt]
    simp only [Finset.mem_filter, hw_mem, true_and] at hiff
    exact hw_spec (propext hiff)
  let φ : s.powerset → Finset α := fun t ↦
    if h : ∃ A ∈ S, s.filter (· ∈ A) = t.1 then v h.choose else ∅
  refine ⟨eY ⟨s, φ⟩, fun A hA ↦ ?_⟩
  dsimp only [fam]
  rw [eY.symm_apply_apply]
  dsimp only [φ]
  have hex : ∃ B ∈ S, s.filter (· ∈ B) = s.filter (· ∈ A) := ⟨A, hA, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact hinj hex.choose hex.choose_spec.1 A hA hex.choose_spec.2

private def IsIndepMod {α : Type*} (fam : Set α → α → Finset α)
    (F : Filter α) (H : Set (Set α)) : Prop :=
  ∀ (S : Finset (Set α)), (↑S ⊆ H) → ∀ (v : Set α → Finset α) (A : Set α), A ∈ F →
    ∃ x ∈ A, ∀ a ∈ S, fam a x = v a

private lemma isIndepMod_decide {α : Type*} {fam : Set α → α → Finset α}
    {F : Filter α} {H : Set (Set α)} (hFH : IsIndepMod fam F H) (E : Set α) :
    ∃ (F' : Filter α) (D : Finset (Set α)),
      F' ≤ F ∧ (↑D ⊆ H) ∧ (E ∈ F' ∨ Eᶜ ∈ F') ∧ IsIndepMod fam F' (H \ ↑D) := by
  classical
  by_cases hE : IsIndepMod fam (F ⊓ Filter.principal E) H
  · refine ⟨F ⊓ Filter.principal E, ∅, inf_le_left, by simp, Or.inl ?_, by simpa using hE⟩
    exact Filter.mem_inf_of_right (Filter.mem_principal_self E)
  · unfold IsIndepMod at hE
    push Not at hE
    obtain ⟨D, hDH, v₀, B, hB_mem, hB_no⟩ := hE
    have hA₀ : {x : α | x ∈ E → x ∈ B} ∈ F := Filter.mem_inf_principal.mp hB_mem
    let C : Set α := {x : α | ∀ a ∈ D, fam a x = v₀ a}
    refine ⟨F ⊓ Filter.principal C, D, inf_le_left, hDH, Or.inr ?_, ?_⟩
    · refine Filter.mem_inf_principal.mpr (Filter.mem_of_superset hA₀ fun x hx hxC hxE ↦ ?_)
      obtain ⟨a, haD, hne⟩ := hB_no x (hx hxE)
      exact hne (hxC a haD)
    · intro S hS v W hW
      have hA : {x : α | x ∈ C → x ∈ W} ∈ F := Filter.mem_inf_principal.mp hW
      have hSD_sub : (↑(S ∪ D) : Set (Set α)) ⊆ H := by
        rw [Finset.coe_union]
        exact Set.union_subset (hS.trans Set.sdiff_subset) hDH
      let v' : Set α → Finset α := fun a ↦ if a ∈ D then v₀ a else v a
      obtain ⟨x, hxA, hxf⟩ := hFH (S ∪ D) hSD_sub v' _ hA
      have hxC : x ∈ C := fun a haD ↦ by
        have := hxf a (Finset.mem_union_right S haD)
        simpa [v', haD] using this
      refine ⟨x, hxA hxC, fun a haS ↦ ?_⟩
      have ha_notD : a ∉ D := (hS haS).2
      have := hxf a (Finset.mem_union_left D haS)
      simpa [v', ha_notD] using this

private lemma isIndepMod_good_step {α : Type*} [DecidableEq α] {fam : Set α → α → Finset α}
    {F : Filter α} {H : Set (Set α)} (hFH : IsIndepMod fam F H)
    {a : Set α} (ha : a ∈ H) {g : Finset α → Set α}
    (hg_anti : Antitone g) (hg_mem : ∀ t : Finset α, g t ∈ F) :
    ∃ (F' : Filter α) (h : Finset α → Set α),
      F' ≤ F ∧ (∀ t, h t ⊆ g t) ∧ (∀ t₁ t₂, h (t₁ ∪ t₂) = h t₁ ∩ h t₂) ∧
      (∀ t, h t ∈ F') ∧ IsIndepMod fam F' (H \ {a}) := by
  classical
  let h : Finset α → Set α := fun t ↦ {x : α | t ⊆ fam a x ∧ x ∈ g (fam a x)}
  have hh_sub : ∀ t, h t ⊆ g t := fun t x hx ↦ hg_anti hx.1 hx.2
  have hh_union : ∀ t₁ t₂, h (t₁ ∪ t₂) = h t₁ ∩ h t₂ := fun t₁ t₂ ↦ by
    ext x
    simp only [h, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.union_subset_iff]
    tauto
  have hdir : Directed (· ≥ ·) (fun t : Finset α ↦ Filter.principal (h t)) := by
    intro t₁ t₂
    refine ⟨t₁ ∪ t₂, ?_, ?_⟩ <;>
      simp only [ge_iff_le, Filter.principal_mono, hh_union]
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right
  let F' : Filter α := F ⊓ ⨅ t : Finset α, Filter.principal (h t)
  refine ⟨F', h, inf_le_left, hh_sub, hh_union, fun t ↦ ?_, ?_⟩
  · exact Filter.mem_inf_of_right
      (Filter.mem_iInf_of_mem t (Filter.mem_principal_self (h t)))
  · intro S hS v W hW
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp hW
    obtain ⟨t, htB⟩ := (Filter.mem_iInf_of_directed hdir B).mp hB
    have hAg : A ∩ g t ∈ F := Filter.inter_mem hA (hg_mem t)
    have hsub : (↑(insert a S) : Set (Set α)) ⊆ H := by
      rw [Finset.coe_insert]
      exact Set.insert_subset ha (hS.trans Set.sdiff_subset)
    obtain ⟨x, ⟨hxA, hxg⟩, hxf⟩ := hFH (insert a S) hsub (Function.update v a t) _ hAg
    have hxa : fam a x = t := by
      simpa using hxf a (Finset.mem_insert_self a S)
    have hxh : x ∈ h t := ⟨hxa ▸ Finset.Subset.rfl, hxa.symm ▸ hxg⟩
    refine ⟨x, hAB ▸ ⟨hxA, htB hxh⟩, fun b hbS ↦ ?_⟩
    have hba : b ≠ a := (hS hbS).2
    simpa [hba] using hxf b (Finset.mem_insert_of_mem hbS)

private theorem exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite
    (α : Type u) [Infinite α] :
    ∃ U : Ultrafilter α,
      PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α) ∧
      PaperLib.Filter.IsKappaGood (U : Filter α) (Order.succ #α) := by
  classical
  obtain ⟨fam, hfam_indep⟩ := exists_indep_finset_family α
  have hα_inf : ℵ₀ ≤ #α := Cardinal.aleph0_le_mk α
  have hpow_gt : #α < (2 : Cardinal.{u}) ^ #α := Cardinal.cantor #α
  have hpow_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ #α := hα_inf.trans hpow_gt.le
  let a₀ : Set α := ∅
  let H₀ : Set (Set α) := {a₀}ᶜ
  let K : ℕ → Set α := fun n ↦ {x : α | n ≤ (fam a₀ x).card}
  have hK_dir : Directed (· ≥ ·) (fun n : ℕ ↦ Filter.principal (K n)) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩ <;>
      simp only [ge_iff_le, Filter.principal_mono]
    · exact fun x hx ↦ (le_max_left m n).trans hx
    · exact fun x hx ↦ (le_max_right m n).trans hx
  let F₀ : Filter α := ⨅ n : ℕ, Filter.principal (K n)
  have hF₀_inc : PaperLib.Filter.IsSeqCountablyIncomplete F₀ := by
    refine ⟨K, fun n ↦ Filter.mem_iInf_of_mem n (Filter.mem_principal_self (K n)), ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, K, not_forall,
      not_le]
    exact ⟨(fam a₀ x).card + 1, Nat.lt_succ_self _⟩
  have hF₀_indep : IsIndepMod fam F₀ H₀ := by
    intro S hS v A hA
    obtain ⟨N, hNA⟩ := (Filter.mem_iInf_of_directed hK_dir A).mp hA
    obtain ⟨t₀, -, ht₀⟩ := (Set.infinite_univ (α := α)).exists_subset_card_eq N
    obtain ⟨x, hxf⟩ := hfam_indep (insert a₀ S) (Function.update v a₀ t₀)
    have hxa₀ : fam a₀ x = t₀ := by simpa using hxf a₀ (Finset.mem_insert_self a₀ S)
    refine ⟨x, hNA (by simp [K, hxa₀, ht₀]), fun b hbS ↦ ?_⟩
    have hba₀ : b ≠ a₀ := hS hbS
    simpa [hba₀] using hxf b (Finset.mem_insert_of_mem hbS)
  let θ : Ordinal.{u} := ((2 : Cardinal.{u}) ^ #α).ord
  have hθ_lim : Order.IsSuccLimit θ := Cardinal.isSuccLimit_ord hpow_inf
  have hθ_card : θ.card = (2 : Cardinal.{u}) ^ #α := Cardinal.card_ord _
  let Task := Set α ⊕ (Finset α → Set α)
  have hTask_card : #Task = (2 : Cardinal.{u}) ^ #α := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_set, Cardinal.mk_arrow,
      Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_set, Cardinal.mk_finset_of_infinite α,
      ← Cardinal.power_mul, Cardinal.mul_eq_self hα_inf]
    exact Cardinal.add_eq_left hpow_inf le_rfl
  have hSched_card : #(Set.Iio θ) = #(Set.Iio θ × ULift.{u + 1, u} Task) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
      Ordinal.cardinalMk_Iio, hθ_card, hTask_card]
    have hlift_inf : ℵ₀ ≤ Cardinal.lift.{u + 1} ((2 : Cardinal.{u}) ^ #α) := by
      simpa using Cardinal.lift_le.{u + 1}.mpr hpow_inf
    exact (Cardinal.mul_eq_self hlift_inf).symm
  obtain ⟨eSched⟩ := Cardinal.eq.mp hSched_card
  let sched : Set.Iio θ → Task := fun ξ ↦ (eSched ξ).2.down
  have hsched_cofinal : ∀ (ξ₀ : Ordinal.{u}), ξ₀ < θ → ∀ task : Task,
      ∃ (ξ : Ordinal.{u}) (hξ : ξ < θ), ξ₀ ≤ ξ ∧ sched ⟨ξ, hξ⟩ = task := by
    intro ξ₀ hξ₀ task
    by_contra h
    push Not at h
    have hlt : ∀ η : Set.Iio θ, (eSched.symm (η, ⟨task⟩)).1 < ξ₀ := fun η ↦ by
      by_contra hge
      push Not at hge
      have hspec := h (eSched.symm (η, ⟨task⟩)).1 (eSched.symm (η, ⟨task⟩)).2 hge
      apply hspec
      dsimp only [sched]
      rw [eSched.apply_symm_apply]
    let emb : Set.Iio θ → Set.Iio ξ₀ := fun η ↦ ⟨(eSched.symm (η, ⟨task⟩)).1, hlt η⟩
    have hemb_inj : Function.Injective emb := fun η₁ η₂ heq ↦ by
      have hval : (emb η₁).1 = (emb η₂).1 := congrArg Subtype.val heq
      have h1 : eSched.symm (η₁, ⟨task⟩) = eSched.symm (η₂, ⟨task⟩) := Subtype.ext hval
      exact congrArg Prod.fst (eSched.symm.injective h1)
    have hle : #(Set.Iio θ) ≤ #(Set.Iio ξ₀) := Cardinal.mk_le_of_injective hemb_inj
    rw [Ordinal.cardinalMk_Iio, Ordinal.cardinalMk_Iio, Cardinal.lift_le, hθ_card] at hle
    exact not_lt_of_ge hle (Cardinal.lt_ord.mp hξ₀)
  let step : Ordinal.{u} → Filter α × Set (Set α) → Filter α × Set (Set α) := fun o st ↦
    if ho : o < θ then
      if hI : IsIndepMod fam st.1 (H₀ \ st.2) then
        match sched ⟨o, ho⟩ with
        | Sum.inl E =>
          let ex := isIndepMod_decide hI E
          (ex.choose, st.2 ∪ (ex.choose_spec.choose : Set (Set α)))
        | Sum.inr g =>
          if hga : Antitone g ∧ (∀ t, g t ∈ st.1) ∧ (H₀ \ st.2).Nonempty then
            let ex := isIndepMod_good_step hI hga.2.2.choose_spec hga.1 hga.2.1
            (ex.choose, st.2 ∪ {hga.2.2.choose})
          else st
      else st
    else st
  have hstep_prop : ∀ o st,
      (step o st).1 ≤ st.1 ∧ st.2 ⊆ (step o st).2 ∧
      ∃ D : Finset (Set α), (step o st).2 = st.2 ∪ ↑D := by
    intro o st
    dsimp only [step]
    split_ifs with ho hI
    · cases hsc : sched ⟨o, ho⟩ with
      | inl E =>
        dsimp only
        have hspec := (isIndepMod_decide hI E).choose_spec.choose_spec
        exact ⟨hspec.1, Set.subset_union_left, _, rfl⟩
      | inr g =>
        dsimp only
        split_ifs with hga
        · have hspec :=
            (isIndepMod_good_step hI hga.2.2.choose_spec hga.1 hga.2.1).choose_spec.choose_spec
          exact ⟨hspec.1, Set.subset_union_left, {hga.2.2.choose}, by simp⟩
        · exact ⟨le_rfl, Set.Subset.rfl, ∅, by simp⟩
    · exact ⟨le_rfl, Set.Subset.rfl, ∅, by simp⟩
    · exact ⟨le_rfl, Set.Subset.rfl, ∅, by simp⟩
  have hstep_indep : ∀ o st, IsIndepMod fam st.1 (H₀ \ st.2) →
      IsIndepMod fam (step o st).1 (H₀ \ (step o st).2) := by
    intro o st hI
    dsimp only [step]
    split_ifs with ho
    · cases hsc : sched ⟨o, ho⟩ with
      | inl E =>
        dsimp only
        have hspec := (isIndepMod_decide hI E).choose_spec.choose_spec
        rw [← Set.sdiff_sdiff]
        exact hspec.2.2.2
      | inr g =>
        dsimp only
        split_ifs with hga
        · have hspec :=
            (isIndepMod_good_step hI hga.2.2.choose_spec hga.1 hga.2.1).choose_spec.choose_spec
          rw [← Set.sdiff_sdiff]
          exact hspec.2.2.2.2
        · exact hI
    · exact hI
  let S : Ordinal.{u} → Filter α × Set (Set α) := fun o ↦
    Ordinal.limitRecOn o (F₀, ∅) step fun l _ rec ↦
      (⨅ ξ : Set.Iio l, (rec ξ.1 ξ.2).1, ⋃ ξ : Set.Iio l, (rec ξ.1 ξ.2).2)
  have hS_mono : ∀ o : Ordinal.{u}, ∀ ξ ≤ o, (S o).1 ≤ (S ξ).1 ∧ (S ξ).2 ⊆ (S o).2 := by
    intro o
    refine Ordinal.limitRecOn o (fun ξ hξ ↦ ?_) (fun o ih ξ hξ ↦ ?_) (fun l hl ih ξ hξ ↦ ?_)
    · rw [le_bot_iff.mp hξ]
      exact ⟨le_rfl, Set.Subset.rfl⟩
    · rcases eq_or_lt_of_le hξ with rfl | hlt
      · exact ⟨le_rfl, Set.Subset.rfl⟩
      · rw [show S (o + 1) = step o (S o) from Ordinal.limitRecOn_add_one ..]
        have hle : ξ ≤ o := Order.le_of_lt_add_one hlt
        have h1 := ih ξ hle
        have h2 := hstep_prop o (S o)
        exact ⟨h2.1.trans h1.1, h1.2.trans h2.2.1⟩
    · rcases eq_or_lt_of_le hξ with rfl | hlt
      · exact ⟨le_rfl, Set.Subset.rfl⟩
      · rw [show S l = (⨅ η : Set.Iio l, (S η.1).1, ⋃ η : Set.Iio l, (S η.1).2) from
          Ordinal.limitRecOn_limit _ _ _ _ hl]
        exact ⟨iInf_le (fun η : Set.Iio l ↦ (S η.1).1) ⟨ξ, hlt⟩,
          Set.subset_iUnion (fun η : Set.Iio l ↦ (S η.1).2) ⟨ξ, hlt⟩⟩
  have hS_indep : ∀ o : Ordinal.{u}, IsIndepMod fam (S o).1 (H₀ \ (S o).2) := by
    intro o
    refine Ordinal.limitRecOn o ?_ (fun o ih ↦ ?_) (fun l hl ih ↦ ?_)
    · rw [show S 0 = (F₀, ∅) from Ordinal.limitRecOn_zero ..]
      simpa using hF₀_indep
    · rw [show S (o + 1) = step o (S o) from Ordinal.limitRecOn_add_one ..]
      exact hstep_indep o (S o) ih
    · rw [show S l = (⨅ η : Set.Iio l, (S η.1).1, ⋃ η : Set.Iio l, (S η.1).2) from
        Ordinal.limitRecOn_limit _ _ _ _ hl]
      have hne : Nonempty (Set.Iio l) := ⟨⟨0, hl.pos⟩⟩
      have hdir : Directed (· ≥ ·) (fun η : Set.Iio l ↦ (S η.1).1) := fun η₁ η₂ ↦
        ⟨⟨max η₁.1 η₂.1, Set.mem_Iio.mpr (max_lt η₁.2 η₂.2)⟩,
          (hS_mono _ _ (le_max_left _ _)).1, (hS_mono _ _ (le_max_right _ _)).1⟩
      intro T hT v A hA
      obtain ⟨η, hAη⟩ := (Filter.mem_iInf_of_directed hdir A).mp hA
      have hTη : (↑T : Set (Set α)) ⊆ H₀ \ (S η.1).2 := fun a ha ↦
        ⟨(hT ha).1, fun hmem ↦ (hT ha).2 (Set.mem_iUnion.mpr ⟨η, hmem⟩)⟩
      exact ih η.1 η.2 T hTη v A hAη
  have hS_small : ∀ o : Ordinal.{u}, #((S o).2) ≤ max ℵ₀ o.card := by
    intro o
    refine Ordinal.limitRecOn o ?_ (fun o ih ↦ ?_) (fun l hl ih ↦ ?_)
    · rw [show S 0 = (F₀, ∅) from Ordinal.limitRecOn_zero ..]
      simp
    · rw [show S (o + 1) = step o (S o) from Ordinal.limitRecOn_add_one ..]
      obtain ⟨D, hD⟩ := (hstep_prop o (S o)).2.2
      rw [hD]
      have hD_le : #(D : Set (Set α)) ≤ ℵ₀ := by
        have : Finite (D : Set (Set α)) := D.finite_toSet
        exact Cardinal.mk_le_aleph0
      have hmax : max ℵ₀ o.card ≤ max ℵ₀ (o + 1).card :=
        max_le_max_left _ (Ordinal.card_le_card (Order.le_succ o))
      calc #((S o).2 ∪ ↑D : Set (Set α))
          ≤ #((S o).2) + #(D : Set (Set α)) := Cardinal.mk_union_le _ _
        _ ≤ max ℵ₀ o.card + ℵ₀ := add_le_add ih hD_le
        _ = max ℵ₀ o.card := Cardinal.add_eq_left (le_max_left _ _) (le_max_left _ _)
        _ ≤ max ℵ₀ (o + 1).card := hmax
    · rw [show S l = (⨅ η : Set.Iio l, (S η.1).1, ⋃ η : Set.Iio l, (S η.1).2) from
        Ordinal.limitRecOn_limit _ _ _ _ hl]
      dsimp only
      rw [← Cardinal.lift_le.{u + 1, u}]
      have h1 := Cardinal.mk_iUnion_le_lift (fun η : Set.Iio l ↦ (S η.1).2)
      have h2 : (⨆ η : Set.Iio l, Cardinal.lift.{u + 1} #((S η.1).2)) ≤
          Cardinal.lift.{u + 1} (max ℵ₀ l.card) := by
        refine ciSup_le' fun η ↦ Cardinal.lift_le.{u + 1}.mpr ?_
        exact (ih η.1 η.2).trans (max_le_max_left _ (Ordinal.card_le_card η.2.le))
      have h3 : Cardinal.lift.{u} #(Set.Iio l) = Cardinal.lift.{u + 1} l.card := by
        rw [Ordinal.cardinalMk_Iio, Cardinal.lift_id'.{u, u + 1}]
      have h4 : Cardinal.lift.{u + 1} l.card * Cardinal.lift.{u + 1} (max ℵ₀ l.card) ≤
          Cardinal.lift.{u + 1} (max ℵ₀ l.card) := by
        rw [← Cardinal.lift_mul, Cardinal.lift_le]
        calc l.card * max ℵ₀ l.card
            ≤ max ℵ₀ l.card * max ℵ₀ l.card := by gcongr; exact le_max_right _ _
          _ = max ℵ₀ l.card := Cardinal.mul_eq_self (le_max_left _ _)
      exact h1.trans ((by gcongr : Cardinal.lift.{u} #(Set.Iio l) * _ ≤ _).trans (h3 ▸ h4))
  have hH_ne : ∀ o < θ, (H₀ \ (S o).2).Nonempty := by
    intro o ho
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv : (Set.univ : Set (Set α)) ⊆ {a₀} ∪ (S o).2 := fun A _ ↦ by
      by_cases hA : A = a₀
      · exact Or.inl hA
      · right
        by_contra hnot
        have : A ∈ H₀ \ (S o).2 := ⟨hA, hnot⟩
        rw [hemp] at this
        exact this
    have hlt_pow : #((S o).2) < (2 : Cardinal.{u}) ^ #α :=
      (hS_small o).trans_lt (max_lt (hα_inf.trans_lt hpow_gt) (Cardinal.lt_ord.mp ho))
    have hle : (2 : Cardinal.{u}) ^ #α ≤ 1 + #((S o).2) := by
      calc (2 : Cardinal.{u}) ^ #α
          = #(Set α) := (Cardinal.mk_set).symm
        _ = #(Set.univ : Set (Set α)) := (Cardinal.mk_univ).symm
        _ ≤ #({a₀} ∪ (S o).2 : Set (Set α)) := Cardinal.mk_le_mk_of_subset huniv
        _ ≤ #({a₀} : Set (Set α)) + #((S o).2) := Cardinal.mk_union_le _ _
        _ = 1 + #((S o).2) := by rw [Cardinal.mk_singleton]
    have hlt2 : 1 + #((S o).2) < (2 : Cardinal.{u}) ^ #α :=
      Cardinal.add_lt_of_lt hpow_inf (Cardinal.one_lt_aleph0.trans_le hpow_inf) hlt_pow
    exact not_lt_of_ge hle hlt2
  let F_fin : Filter α := (S θ).1
  have hF_fin_neBot : F_fin.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hmem : (∅ : Set α) ∈ F_fin := hbot ▸ Filter.mem_bot
    obtain ⟨x, hx, -⟩ := hS_indep θ ∅ (by simp) (fun _ ↦ ∅) ∅ hmem
    exact hx
  have hF_fin_ultra : ∀ E : Set α, E ∈ F_fin ∨ Eᶜ ∈ F_fin := by
    intro E
    obtain ⟨ξ, hξ, -, hsc⟩ := hsched_cofinal 0 hθ_lim.pos (Sum.inl E)
    have hstep_eq : S (ξ + 1) = step ξ (S ξ) := Ordinal.limitRecOn_add_one ..
    have hdec : E ∈ (S (ξ + 1)).1 ∨ Eᶜ ∈ (S (ξ + 1)).1 := by
      rw [hstep_eq]
      dsimp only [step]
      rw [dite_eq_left hξ, dite_eq_left (hS_indep ξ), hsc]
      exact (isIndepMod_decide (hS_indep ξ) E).choose_spec.choose_spec.2.2.1
    have hle : F_fin ≤ (S (ξ + 1)).1 := (hS_mono θ (ξ + 1) (hθ_lim.add_one_lt hξ).le).1
    exact hdec.imp (fun h ↦ hle h) (fun h ↦ hle h)
  let U : Ultrafilter α := Ultrafilter.of F_fin
  have hU_eq : (U : Filter α) = F_fin := by
    refine le_antisymm (Ultrafilter.of_le F_fin) fun A hA ↦ ?_
    rcases hF_fin_ultra A with h | h
    · exact h
    · exfalso
      have h1 : A ∈ (U : Filter α) := hA
      have h2 : Aᶜ ∈ (U : Filter α) := Ultrafilter.of_le F_fin h
      exact U.empty_notMem (by simpa using Filter.inter_mem h1 h2)
  refine ⟨U, ?_, ?_⟩
  · rw [hU_eq]
    have hle0 : F_fin ≤ F₀ := by
      have h := (hS_mono θ 0 bot_le).1
      rwa [show S 0 = (F₀, ∅) from Ordinal.limitRecOn_zero ..] at h
    exact hF₀_inc.mono hle0
  · rw [hU_eq, PaperLib.Filter.isKappaGood_succ_iff_of_card_eq (β := α) rfl]
    intro φ
    let g : Finset α → Set α := fun t ↦ (φ ((PaperLib.Filter.powcofEquivFinset α).symm t) : Set α)
    have hg_anti : Antitone g := fun s t hst ↦ by
      have hle : (PaperLib.Filter.powcofEquivFinset α).symm t ≤
          (PaperLib.Filter.powcofEquivFinset α).symm s := by
        rw [PaperLib.Filter.toSublattice_le_iff]
        exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hst)
      exact PaperLib.Filter.toSublattice_le_iff.mp (φ.monotone hle)
    have hg_mem : ∀ t : Finset α, g t ∈ F_fin := fun t ↦
      PaperLib.Filter.mem_toSublattice.mp (φ ((PaperLib.Filter.powcofEquivFinset α).symm t)).2
    have hF_fin_eq : F_fin = ⨅ η : Set.Iio θ, (S η.1).1 :=
      congrArg Prod.fst (show S θ = (⨅ η : Set.Iio θ, (S η.1).1, ⋃ η : Set.Iio θ, (S η.1).2) from
        Ordinal.limitRecOn_limit _ _ _ _ hθ_lim)
    have hdirθ : Directed (· ≥ ·) (fun η : Set.Iio θ ↦ (S η.1).1) := fun η₁ η₂ ↦
      ⟨⟨max η₁.1 η₂.1, Set.mem_Iio.mpr (max_lt η₁.2 η₂.2)⟩,
        (hS_mono _ _ (le_max_left _ _)).1, (hS_mono _ _ (le_max_right _ _)).1⟩
    have hex_stage : ∀ t : Finset α, ∃ η : Ordinal.{u}, η < θ ∧ g t ∈ (S η).1 := fun t ↦ by
      have : Nonempty (Set.Iio θ) := ⟨⟨0, hθ_lim.pos⟩⟩
      have hmem : g t ∈ ⨅ η : Set.Iio θ, (S η.1).1 := hF_fin_eq ▸ hg_mem t
      obtain ⟨η, hη⟩ := (Filter.mem_iInf_of_directed hdirθ (g t)).mp hmem
      exact ⟨η.1, η.2, hη⟩
    choose μ hμ_lt hμ_mem using hex_stage
    have hcof : #(Finset α) < θ.cof := by
      rw [Cardinal.mk_finset_of_infinite α]
      exact Cardinal.lt_cof_ord_power hα_inf one_lt_two
    let ξ₀ : Ordinal.{u} := ⨆ t : Finset α, μ t
    have hξ₀_lt : ξ₀ < θ := Ordinal.iSup_lt_of_lt_cof hcof hμ_lt
    obtain ⟨ξ, hξ_lt, hξ_ge, hsc⟩ := hsched_cofinal ξ₀ hξ₀_lt (Sum.inr g)
    have hbdd : BddAbove (Set.range μ) := ⟨θ, fun _ ⟨t, ht⟩ ↦ ht ▸ (hμ_lt t).le⟩
    have hg_ξ : ∀ t : Finset α, g t ∈ (S ξ).1 := fun t ↦
      (hS_mono ξ (μ t) ((le_ciSup hbdd t).trans hξ_ge)).1 (hμ_mem t)
    have hga : Antitone g ∧ (∀ t, g t ∈ (S ξ).1) ∧ (H₀ \ (S ξ).2).Nonempty :=
      ⟨hg_anti, hg_ξ, hH_ne ξ hξ_lt⟩
    let ex := isIndepMod_good_step (hS_indep ξ) hga.2.2.choose_spec hga.1 hga.2.1
    let h : Finset α → Set α := ex.choose_spec.choose
    have hh_spec := ex.choose_spec.choose_spec
    have hF_step : (S (ξ + 1)).1 = ex.choose := by
      rw [show S (ξ + 1) = step ξ (S ξ) from Ordinal.limitRecOn_add_one ..]
      dsimp only [step]
      rw [dite_eq_left hξ_lt, dite_eq_left (hS_indep ξ), hsc]
      dsimp only
      rw [dite_eq_left hga]
    have hh_mem_fin : ∀ t : Finset α, h t ∈ F_fin := fun t ↦ by
      have hle : F_fin ≤ (S (ξ + 1)).1 := (hS_mono θ (ξ + 1) (hθ_lim.add_one_lt hξ_lt).le).1
      exact hle (hF_step ▸ hh_spec.2.2.2.1 t)
    refine ⟨{
      toFun := fun x ↦ ⟨h (PaperLib.Filter.powcofEquivFinset α x),
        PaperLib.Filter.mem_toSublattice.mpr (hh_mem_fin _)⟩
      map_inf' := fun x y ↦ Subtype.ext (by
        have hunion : PaperLib.Filter.powcofEquivFinset α (x ⊓ y) =
            PaperLib.Filter.powcofEquivFinset α x ∪ PaperLib.Filter.powcofEquivFinset α y := by
          ext c
          simp [PaperLib.Filter.powcofEquivFinset_apply, Set.Finite.mem_toFinset]
        change h (PaperLib.Filter.powcofEquivFinset α (x ⊓ y)) =
          h (PaperLib.Filter.powcofEquivFinset α x) ∩ h (PaperLib.Filter.powcofEquivFinset α y)
        rw [hunion]
        exact hh_spec.2.2.1 _ _) }, fun x ↦ ?_⟩
    rw [PaperLib.Filter.toSublattice_le_iff]
    change h (PaperLib.Filter.powcofEquivFinset α x) ⊆ (φ x : Set α)
    calc h (PaperLib.Filter.powcofEquivFinset α x)
        ⊆ g (PaperLib.Filter.powcofEquivFinset α x) := hh_spec.2.1 _
      _ = (φ x : Set α) := by simp [g]

/-- Unconditional existence of a standard-based model of `BST` extending `ZFSet.{u}`. -/
theorem exists_isBSTExtension :
    ∃ (M : Type (u + 1)) (_ : Language.set.Structure M)
      (e : ZFSet.{u} ↪ₑ[Language.set] M), IsBSTExtension e := by
  have hinf : Infinite (#ZFSet.{u}).ord.ToType := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_ord_toType]
    exact aleph0_le_card_zfSet
  obtain ⟨U, hU_inc, hU_good⟩ :=
    exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite (#ZFSet.{u}).ord.ToType
  rw [Cardinal.mk_ord_toType] at hU_good
  exact ⟨BoundedUltrapower.{u} U, inferInstance, boundedUltrapowerEmb U,
    isBSTExtension_boundedUltrapowerEmb U hU_inc hU_good⟩

/-- Every `BST` extension contains a nonstandard natural number in `e ZFSet.omega`. -/
theorem exists_nonstandard_nat {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) [IsBSTExtension e] :
    ∃ ν : M, memM ν (e ZFSet.omega.{u}) ∧ ¬ IsStandard e ν := by
  classical
  let φ : Language.set.Formula (Fin 1 ⊕ Fin 2) :=
    (Term.var (Sum.inl (Sum.inr 1))).bdMem (Term.var (Sum.inl (Sum.inl 0))) ⊓
      ((Term.var (Sum.inl (Sum.inr 1))).bdEqual (Term.var (Sum.inl (Sum.inr 0)))).not
  have hφ_iff : ∀ (a : ZFSet.omega.{u}) (y : M),
      φ.Realize (Sum.elim ![e ZFSet.omega.{u}] ![e a.1, y]) ↔
        memM y (e ZFSet.omega.{u}) ∧ y ≠ e a.1 := by
    intro a y
    dsimp only [φ]
    simp [Formula.Realize, memM_iff]
  have hfin : ∀ s : Finset (ZFSet.omega.{u}), ∃ y : M,
      ∀ a ∈ s, φ.Realize (Sum.elim ![e ZFSet.omega.{u}] ![e a.1, y]) := by
    intro s
    have hinf : (ZFSet.omega.{u} : Set ZFSet.{u}).Infinite :=
      Set.infinite_of_injective_forall_mem nat_toZFSet_injective nat_toZFSet_mem_omega
    obtain ⟨b, hb_omega, hb_not_mem⟩ :=
      hinf.exists_notMem_finset (s.image Subtype.val)
    refine ⟨e b, fun a ha ↦ (hφ_iff a (e b)).mpr ⟨(memM_e_iff e).mpr hb_omega, fun heq ↦ ?_⟩⟩
    exact hb_not_mem (e.injective heq ▸ Finset.mem_image_of_mem _ ha)
  obtain ⟨ν, hν⟩ :=
    (IsBSTExtension.bounded_idealization (e := e) φ ![e ZFSet.omega.{u}] ZFSet.omega.{u}).mp hfin
  refine ⟨ν, ((hφ_iff ⟨∅, ZFSet.omega_zero⟩ ν).mp (hν ⟨∅, ZFSet.omega_zero⟩)).1, ?_⟩
  intro hstd
  obtain ⟨a, rfl⟩ := isStandard_iff.mp hstd
  have ha_omega : a ∈ ZFSet.omega.{u} :=
    (memM_e_iff e).mp ((hφ_iff ⟨∅, ZFSet.omega_zero⟩ (e a)).mp (hν ⟨∅, ZFSet.omega_zero⟩)).1
  exact ((hφ_iff ⟨a, ha_omega⟩ (e a)).mp (hν ⟨a, ha_omega⟩)).2 rfl

end Papers.arxiv_2301_00367
