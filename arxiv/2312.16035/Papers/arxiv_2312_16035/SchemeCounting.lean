module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno da Ré, Damian Szmuc, Emmanuel Chemla,
   Paul Égré, "On three-valued presentations of classical logic", arXiv:2312.16035,
   https://arxiv.org/abs/2312.16035, DOI: https://doi.org/10.1017/S1755020323000114. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.ThreeValued
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.SetTheory.Cardinal.NatCard
import Papers.arxiv_2312_16035.HyperClassical
import Papers.arxiv_2312_16035.MixedConsequence
import Papers.arxiv_2312_16035.PureConsequence

/-!
# Three-Valued Scheme Cardinality Counts, Domain Sharpness, and Naive Truth

Exact cardinality counts for all three-valued valuation schemes (`3 ^ 21`) and for the five
truth-table classes characterizing `ss`, `tt`, and `st` classicality (`8192`, `8192`, `16`, `256`,
`256`, combined `512` and `528`), `Nat.card` translations over arbitrary atom domains
(`[Nonempty P]`, `[Nontrivial P]`, `Empty`, and strict excess over `Unit`), and the Footnote 6
negation fixed-point dichotomy distinguishing Boolean-normal monotonic schemes from collapsible
schemes.

## Main declarations

All declarations live in `Papers.arxiv_2312_16035`:

- `card_threeValuedScheme`: total count `Fintype.card ThreeValuedScheme = 3 ^ 21`.
- `card_isFalsityCollapsible`, `card_isTruthCollapsible`,
  `card_isBooleanNormal_and_isMonotonic`, `card_isBooleanNormal_and_isTruthCollapsible`,
  `card_isBooleanNormal_and_isFalsityCollapsible`: exact `Fintype.card` counts (`8192`, `8192`,
  `16`, `256`, `256`) for the five truth-table classes.
- `not_isTruthCollapsible_and_isFalsityCollapsible`, `card_isBooleanNormal_and_isCollapsible`,
  `card_isBooleanNormal_and_isMonotonic_or_isCollapsible`: disjointness of truth- and
  falsity-collapsibility and combined `st`-classical counts (`512` and `528`).
- `natCard_isInferentiallyClassical_ss`, `natCard_isInferentiallyClassical_tt`,
  `natCard_isInferentiallyClassical_st`, `natCard_isInferentiallyClassical_empty`,
  `natCard_isInferentiallyClassical_st_unit_gt`: `Nat.card` scheme counts across consequence
  relations and domain-size sharpness (`Empty` vs `Unit` vs `[Nontrivial P]`).
- `exists_negOp_fixedPoint_of_isBooleanNormal_of_isMonotonic`, `negOp_ne_self_of_isCollapsible`:
  negation fixed-point dichotomy for naive truth theories.

## Source correspondence

All declarations correspond to `revised_version.tex`:

- Scheme counts for `ss`, `tt`, and `st` (L676–679, L703; `\label{thm:ss}`):
  `card_threeValuedScheme`, `card_isFalsityCollapsible`,
  `card_isTruthCollapsible`, `card_isBooleanNormal_and_isMonotonic`,
  `card_isBooleanNormal_and_isTruthCollapsible`, `card_isBooleanNormal_and_isFalsityCollapsible`,
  `not_isTruthCollapsible_and_isFalsityCollapsible`, `card_isBooleanNormal_and_isCollapsible`,
  `card_isBooleanNormal_and_isMonotonic_or_isCollapsible`, `natCard_isInferentiallyClassical_ss`,
  `natCard_isInferentiallyClassical_tt`, `natCard_isInferentiallyClassical_st`.
- Domain-count sharpness (`Unit` and `Empty`): `natCard_isInferentiallyClassical_empty`,
  `natCard_isInferentiallyClassical_st_unit_gt`.
- Footnote 6 negation fixed-point dichotomy (L732):
  `exists_negOp_fixedPoint_of_isBooleanNormal_of_isMonotonic`, `negOp_ne_self_of_isCollapsible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16035

open PaperLib PaperLib.ThreeValuedLogic

/-! ### Total Scheme Count -/

private def kleeneToFin3 : KleeneThreeChain → Fin 3
  | .bot => 0
  | .mid => 1
  | .top => 2

private def fin3ToKleene : Fin 3 → KleeneThreeChain
  | 0 => .bot
  | 1 => .mid
  | 2 => .top

private def kleeneEquivFin3 : KleeneThreeChain ≃ Fin 3 where
  toFun := kleeneToFin3
  invFun := fin3ToKleene
  left_inv x := by cases x <;> rfl
  right_inv i := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

private lemma card_kleeneThreeChain : Fintype.card KleeneThreeChain = 3 :=
  (Fintype.card_congr kleeneEquivFin3).trans (Fintype.card_fin 3)

private def threeValuedSchemeEquiv :
    ThreeValuedScheme ≃
      (Fin 3 → KleeneThreeChain) ×
        (Fin 3 × Fin 3 → KleeneThreeChain) ×
        (Fin 3 × Fin 3 → KleeneThreeChain) where
  toFun X :=
    (fun i ↦ X.negOp (fin3ToKleene i),
     fun p ↦ X.conjOp (fin3ToKleene p.1) (fin3ToKleene p.2),
     fun p ↦ X.disjOp (fin3ToKleene p.1) (fin3ToKleene p.2))
  invFun t :=
    ⟨fun x ↦ t.1 (kleeneToFin3 x),
     fun x y ↦ t.2.1 (kleeneToFin3 x, kleeneToFin3 y),
     fun x y ↦ t.2.2 (kleeneToFin3 x, kleeneToFin3 y)⟩
  left_inv X := by
    refine ThreeValuedScheme.ext ?_ ?_ ?_
    · exact funext fun x ↦ congrArg X.negOp (kleeneEquivFin3.left_inv x)
    · exact funext fun x ↦ funext fun y ↦
        congrArg₂ X.conjOp (kleeneEquivFin3.left_inv x) (kleeneEquivFin3.left_inv y)
    · exact funext fun x ↦ funext fun y ↦
        congrArg₂ X.disjOp (kleeneEquivFin3.left_inv x) (kleeneEquivFin3.left_inv y)
  right_inv t := by
    rcases t with ⟨f, g, h⟩
    refine Prod.ext (funext fun i ↦ congrArg f (kleeneEquivFin3.right_inv i))
      (Prod.ext
        (funext fun p ↦ congrArg g (Prod.ext (kleeneEquivFin3.right_inv p.1)
          (kleeneEquivFin3.right_inv p.2)))
        (funext fun p ↦ congrArg h (Prod.ext (kleeneEquivFin3.right_inv p.1)
          (kleeneEquivFin3.right_inv p.2))))

/-- Total number of three-valued valuation schemes on `KleeneThreeChain` (`3 ^ 21`). -/
theorem card_threeValuedScheme : Fintype.card ThreeValuedScheme = 3 ^ 21 := by
  rw [Fintype.card_congr threeValuedSchemeEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_kleeneThreeChain]
  rw [← pow_add, ← pow_add]

/-! ### Truth-Table Cell Helpers and Class Cardinalities -/

private def unaryTable (a b c : KleeneThreeChain) : KleeneThreeChain → KleeneThreeChain
  | .top => a
  | .mid => b
  | .bot => c

private def binaryTable (c11 c1m c10 cm1 cmm cm0 c01 c0m c00 : KleeneThreeChain) :
    KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .top, .top => c11
  | .top, .mid => c1m
  | .top, .bot => c10
  | .mid, .top => cm1
  | .mid, .mid => cmm
  | .mid, .bot => cm0
  | .bot, .top => c01
  | .bot, .mid => c0m
  | .bot, .bot => c00

private lemma unaryTable_eq {f : KleeneThreeChain → KleeneThreeChain}
    {a b c : KleeneThreeChain} (ha : f .top = a) (hb : f .mid = b) (hc : f .bot = c) :
    unaryTable a b c = f := by
  funext x; cases x
  · exact hc.symm
  · exact hb.symm
  · exact ha.symm

private lemma binaryTable_eq
    {f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain}
    {c11 c1m c10 cm1 cmm cm0 c01 c0m c00 : KleeneThreeChain}
    (h11 : f .top .top = c11) (h1m : f .top .mid = c1m) (h10 : f .top .bot = c10)
    (hm1 : f .mid .top = cm1) (hmm : f .mid .mid = cmm) (hm0 : f .mid .bot = cm0)
    (h01 : f .bot .top = c01) (h0m : f .bot .mid = c0m) (h00 : f .bot .bot = c00) :
    binaryTable c11 c1m c10 cm1 cmm cm0 c01 c0m c00 = f := by
  funext x y; cases x <;> cases y
  · exact h00.symm
  · exact h0m.symm
  · exact h01.symm
  · exact hm0.symm
  · exact hmm.symm
  · exact hm1.symm
  · exact h10.symm
  · exact h1m.symm
  · exact h11.symm

private def ofBoolTopMid : Bool → KleeneThreeChain
  | true => .top
  | false => .mid

private def toBoolTopMid : KleeneThreeChain → Bool
  | .top => true
  | _ => false

private lemma ofBoolTopMid_mem (b : Bool) : ofBoolTopMid b = .top ∨ ofBoolTopMid b = .mid := by
  cases b <;> simp [ofBoolTopMid]

private lemma toBoolTopMid_ofBoolTopMid (b : Bool) : toBoolTopMid (ofBoolTopMid b) = b := by
  cases b <;> rfl

private lemma eq_ofBoolTopMid_of_mem {x : KleeneThreeChain} (hx : x = .top ∨ x = .mid) :
    x = ofBoolTopMid (toBoolTopMid x) := by
  rcases hx with rfl | rfl <;> rfl

private def ofBoolMidBot : Bool → KleeneThreeChain
  | true => .mid
  | false => .bot

private def toBoolMidBot : KleeneThreeChain → Bool
  | .mid => true
  | _ => false

private lemma ofBoolMidBot_mem (b : Bool) : ofBoolMidBot b = .mid ∨ ofBoolMidBot b = .bot := by
  cases b <;> simp [ofBoolMidBot]

private lemma toBoolMidBot_ofBoolMidBot (b : Bool) : toBoolMidBot (ofBoolMidBot b) = b := by
  cases b <;> rfl

private lemma eq_ofBoolMidBot_of_mem {x : KleeneThreeChain} (hx : x = .mid ∨ x = .bot) :
    x = ofBoolMidBot (toBoolMidBot x) := by
  rcases hx with rfl | rfl <;> rfl

private def equivIsFalsityCollapsible :
    {X : ThreeValuedScheme // X.IsFalsityCollapsible} ≃
      Bool ×
        (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) ×
        (Bool × Bool × Bool × Bool) where
  toFun X :=
    (toBoolMidBot (X.1.negOp .top),
     (toBoolMidBot (X.1.conjOp .top .mid), toBoolMidBot (X.1.conjOp .top .bot),
      toBoolMidBot (X.1.conjOp .mid .top), toBoolMidBot (X.1.conjOp .mid .mid),
      toBoolMidBot (X.1.conjOp .mid .bot), toBoolMidBot (X.1.conjOp .bot .top),
      toBoolMidBot (X.1.conjOp .bot .mid), toBoolMidBot (X.1.conjOp .bot .bot)),
     (toBoolMidBot (X.1.disjOp .mid .mid), toBoolMidBot (X.1.disjOp .mid .bot),
      toBoolMidBot (X.1.disjOp .bot .mid), toBoolMidBot (X.1.disjOp .bot .bot)))
  invFun
    | (hn, (c1m, c10, cm1, cmm, cm0, c01, c0m, c00), (dmm, dm0, d0m, d00)) =>
      ⟨⟨unaryTable (ofBoolMidBot hn) .top .top,
        binaryTable .top (ofBoolMidBot c1m) (ofBoolMidBot c10)
          (ofBoolMidBot cm1) (ofBoolMidBot cmm) (ofBoolMidBot cm0)
          (ofBoolMidBot c01) (ofBoolMidBot c0m) (ofBoolMidBot c00),
        binaryTable .top .top .top .top (ofBoolMidBot dmm) (ofBoolMidBot dm0)
          .top (ofBoolMidBot d0m) (ofBoolMidBot d00)⟩,
       (isFalsityCollapsible_iff_cells _).mpr
         ⟨⟨ofBoolMidBot_mem _, rfl, rfl⟩,
          ⟨rfl, ofBoolMidBot_mem _, ofBoolMidBot_mem _, ofBoolMidBot_mem _,
           ofBoolMidBot_mem _, ofBoolMidBot_mem _, ofBoolMidBot_mem _,
           ofBoolMidBot_mem _, ofBoolMidBot_mem _⟩,
          ⟨rfl, rfl, rfl, rfl, ofBoolMidBot_mem _, ofBoolMidBot_mem _, rfl,
           ofBoolMidBot_mem _, ofBoolMidBot_mem _⟩⟩⟩
  left_inv := fun ⟨X, hX⟩ ↦ by
    obtain ⟨⟨ht, hm, hb⟩, ⟨c11, c1m, c10, cm1, cmm, cm0, c01, c0m, c00⟩,
      ⟨d11, d1m, d10, dm1, dmm, dm0, d01, d0m, d00⟩⟩ :=
      (isFalsityCollapsible_iff_cells X).mp hX
    exact Subtype.ext (ThreeValuedScheme.ext
      (unaryTable_eq (eq_ofBoolMidBot_of_mem ht) hm hb)
      (binaryTable_eq c11 (eq_ofBoolMidBot_of_mem c1m) (eq_ofBoolMidBot_of_mem c10)
        (eq_ofBoolMidBot_of_mem cm1) (eq_ofBoolMidBot_of_mem cmm) (eq_ofBoolMidBot_of_mem cm0)
        (eq_ofBoolMidBot_of_mem c01) (eq_ofBoolMidBot_of_mem c0m) (eq_ofBoolMidBot_of_mem c00))
      (binaryTable_eq d11 d1m d10 dm1 (eq_ofBoolMidBot_of_mem dmm) (eq_ofBoolMidBot_of_mem dm0)
        d01 (eq_ofBoolMidBot_of_mem d0m) (eq_ofBoolMidBot_of_mem d00)))
  right_inv := by
    rintro ⟨hn, ⟨c1m, c10, cm1, cmm, cm0, c01, c0m, c00⟩, ⟨dmm, dm0, d0m, d00⟩⟩
    simp only [unaryTable, binaryTable, toBoolMidBot_ofBoolMidBot]

/-- Number of falsity-collapsible three-valued valuation schemes (`8192`). -/
theorem card_isFalsityCollapsible :
    Fintype.card {X : ThreeValuedScheme // X.IsFalsityCollapsible} = 8192 := by
  rw [Fintype.card_congr equivIsFalsityCollapsible]
  simp only [Fintype.card_prod, Fintype.card_bool]

private def equivIsTruthCollapsible :
    {X : ThreeValuedScheme // X.IsTruthCollapsible} ≃
      Bool ×
        (Bool × Bool × Bool × Bool) ×
        (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) where
  toFun X :=
    (toBoolTopMid (X.1.negOp .bot),
     (toBoolTopMid (X.1.conjOp .top .top), toBoolTopMid (X.1.conjOp .top .mid),
      toBoolTopMid (X.1.conjOp .mid .top), toBoolTopMid (X.1.conjOp .mid .mid)),
     (toBoolTopMid (X.1.disjOp .top .top), toBoolTopMid (X.1.disjOp .top .mid),
      toBoolTopMid (X.1.disjOp .top .bot), toBoolTopMid (X.1.disjOp .mid .top),
      toBoolTopMid (X.1.disjOp .mid .mid), toBoolTopMid (X.1.disjOp .mid .bot),
      toBoolTopMid (X.1.disjOp .bot .top), toBoolTopMid (X.1.disjOp .bot .mid)))
  invFun
    | (hn, (c11, c1m, cm1, cmm), (d11, d1m, d10, dm1, dmm, dm0, d01, d0m)) =>
      ⟨⟨unaryTable .bot .bot (ofBoolTopMid hn),
        binaryTable (ofBoolTopMid c11) (ofBoolTopMid c1m) .bot
          (ofBoolTopMid cm1) (ofBoolTopMid cmm) .bot .bot .bot .bot,
        binaryTable (ofBoolTopMid d11) (ofBoolTopMid d1m) (ofBoolTopMid d10)
          (ofBoolTopMid dm1) (ofBoolTopMid dmm) (ofBoolTopMid dm0)
          (ofBoolTopMid d01) (ofBoolTopMid d0m) .bot⟩,
       (isTruthCollapsible_iff_cells _).mpr
         ⟨⟨rfl, rfl, ofBoolTopMid_mem _⟩,
          ⟨ofBoolTopMid_mem _, ofBoolTopMid_mem _, rfl, ofBoolTopMid_mem _,
           ofBoolTopMid_mem _, rfl, rfl, rfl, rfl⟩,
          ⟨ofBoolTopMid_mem _, ofBoolTopMid_mem _, ofBoolTopMid_mem _, ofBoolTopMid_mem _,
           ofBoolTopMid_mem _, ofBoolTopMid_mem _, ofBoolTopMid_mem _,
           ofBoolTopMid_mem _, rfl⟩⟩⟩
  left_inv := fun ⟨X, hX⟩ ↦ by
    obtain ⟨⟨ht, hm, hb⟩, ⟨c11, c1m, c10, cm1, cmm, cm0, c01, c0m, c00⟩,
      ⟨d11, d1m, d10, dm1, dmm, dm0, d01, d0m, d00⟩⟩ :=
      (isTruthCollapsible_iff_cells X).mp hX
    exact Subtype.ext (ThreeValuedScheme.ext
      (unaryTable_eq ht hm (eq_ofBoolTopMid_of_mem hb))
      (binaryTable_eq (eq_ofBoolTopMid_of_mem c11) (eq_ofBoolTopMid_of_mem c1m) c10
        (eq_ofBoolTopMid_of_mem cm1) (eq_ofBoolTopMid_of_mem cmm) cm0 c01 c0m c00)
      (binaryTable_eq (eq_ofBoolTopMid_of_mem d11) (eq_ofBoolTopMid_of_mem d1m)
        (eq_ofBoolTopMid_of_mem d10) (eq_ofBoolTopMid_of_mem dm1) (eq_ofBoolTopMid_of_mem dmm)
        (eq_ofBoolTopMid_of_mem dm0) (eq_ofBoolTopMid_of_mem d01) (eq_ofBoolTopMid_of_mem d0m)
        d00))
  right_inv := by
    rintro ⟨hn, ⟨c11, c1m, cm1, cmm⟩, ⟨d11, d1m, d10, dm1, dmm, dm0, d01, d0m⟩⟩
    simp only [unaryTable, binaryTable, toBoolTopMid_ofBoolTopMid]

/-- Number of truth-collapsible three-valued valuation schemes (`8192`). -/
theorem card_isTruthCollapsible :
    Fintype.card {X : ThreeValuedScheme // X.IsTruthCollapsible} = 8192 := by
  rw [Fintype.card_congr equivIsTruthCollapsible]
  simp only [Fintype.card_prod, Fintype.card_bool]

private def equivIsBooleanNormalAndIsMonotonic :
    {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsMonotonic} ≃
      (Bool × Bool) × (Bool × Bool) where
  toFun X :=
    ((toBoolMidBot (X.1.conjOp .mid .bot), toBoolMidBot (X.1.conjOp .bot .mid)),
     (toBoolTopMid (X.1.disjOp .top .mid), toBoolTopMid (X.1.disjOp .mid .top)))
  invFun
    | ((cm0, c0m), (d1m, dm1)) =>
      ⟨⟨unaryTable .bot .mid .top,
        binaryTable .top .mid .bot .mid .mid (ofBoolMidBot cm0) .bot (ofBoolMidBot c0m) .bot,
        binaryTable .top (ofBoolTopMid d1m) .top (ofBoolTopMid dm1) .mid .mid .top .mid .bot⟩,
       (isBooleanNormal_and_isMonotonic_iff_cells _).mpr
         ⟨⟨rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, ofBoolMidBot_mem _, rfl, ofBoolMidBot_mem _, rfl⟩,
          ⟨rfl, ofBoolTopMid_mem _, rfl, ofBoolTopMid_mem _, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  left_inv := fun ⟨X, hX⟩ ↦ by
    obtain ⟨⟨ht, hm, hb⟩, ⟨c11, c1m, c10, cm1, cmm, cm0, c01, c0m, c00⟩,
      ⟨d11, d1m, d10, dm1, dmm, dm0, d01, d0m, d00⟩⟩ :=
      (isBooleanNormal_and_isMonotonic_iff_cells X).mp hX
    exact Subtype.ext (ThreeValuedScheme.ext
      (unaryTable_eq ht hm hb)
      (binaryTable_eq c11 c1m c10 cm1 cmm (eq_ofBoolMidBot_of_mem cm0)
        c01 (eq_ofBoolMidBot_of_mem c0m) c00)
      (binaryTable_eq d11 (eq_ofBoolTopMid_of_mem d1m) d10 (eq_ofBoolTopMid_of_mem dm1)
        dmm dm0 d01 d0m d00))
  right_inv := by
    rintro ⟨⟨cm0, c0m⟩, ⟨d1m, dm1⟩⟩
    simp only [binaryTable, toBoolMidBot_ofBoolMidBot, toBoolTopMid_ofBoolTopMid]

/-- Number of Boolean-normal monotonic three-valued valuation schemes (`16`). -/
theorem card_isBooleanNormal_and_isMonotonic :
    Fintype.card {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsMonotonic} = 16 := by
  rw [Fintype.card_congr equivIsBooleanNormalAndIsMonotonic]
  simp only [Fintype.card_prod, Fintype.card_bool]

private def equivIsBooleanNormalAndIsTruthCollapsible :
    {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsTruthCollapsible} ≃
      (Bool × Bool × Bool) × (Bool × Bool × Bool × Bool × Bool) where
  toFun X :=
    ((toBoolTopMid (X.1.conjOp .top .mid), toBoolTopMid (X.1.conjOp .mid .top),
      toBoolTopMid (X.1.conjOp .mid .mid)),
     (toBoolTopMid (X.1.disjOp .top .mid), toBoolTopMid (X.1.disjOp .mid .top),
      toBoolTopMid (X.1.disjOp .mid .mid), toBoolTopMid (X.1.disjOp .mid .bot),
      toBoolTopMid (X.1.disjOp .bot .mid)))
  invFun
    | ((c1m, cm1, cmm), (d1m, dm1, dmm, dm0, d0m)) =>
      ⟨⟨unaryTable .bot .bot .top,
        binaryTable .top (ofBoolTopMid c1m) .bot (ofBoolTopMid cm1) (ofBoolTopMid cmm)
          .bot .bot .bot .bot,
        binaryTable .top (ofBoolTopMid d1m) .top (ofBoolTopMid dm1) (ofBoolTopMid dmm)
          (ofBoolTopMid dm0) .top (ofBoolTopMid d0m) .bot⟩,
       (isBooleanNormal_and_isTruthCollapsible_iff_cells _).mpr
         ⟨⟨rfl, rfl, rfl⟩,
          ⟨rfl, ofBoolTopMid_mem _, rfl, ofBoolTopMid_mem _, ofBoolTopMid_mem _,
           rfl, rfl, rfl, rfl⟩,
          ⟨rfl, ofBoolTopMid_mem _, rfl, ofBoolTopMid_mem _, ofBoolTopMid_mem _,
           ofBoolTopMid_mem _, rfl, ofBoolTopMid_mem _, rfl⟩⟩⟩
  left_inv := fun ⟨X, hX⟩ ↦ by
    obtain ⟨⟨ht, hm, hb⟩, ⟨c11, c1m, c10, cm1, cmm, cm0, c01, c0m, c00⟩,
      ⟨d11, d1m, d10, dm1, dmm, dm0, d01, d0m, d00⟩⟩ :=
      (isBooleanNormal_and_isTruthCollapsible_iff_cells X).mp hX
    exact Subtype.ext (ThreeValuedScheme.ext
      (unaryTable_eq ht hm hb)
      (binaryTable_eq c11 (eq_ofBoolTopMid_of_mem c1m) c10
        (eq_ofBoolTopMid_of_mem cm1) (eq_ofBoolTopMid_of_mem cmm) cm0 c01 c0m c00)
      (binaryTable_eq d11 (eq_ofBoolTopMid_of_mem d1m) d10
        (eq_ofBoolTopMid_of_mem dm1) (eq_ofBoolTopMid_of_mem dmm) (eq_ofBoolTopMid_of_mem dm0)
        d01 (eq_ofBoolTopMid_of_mem d0m) d00))
  right_inv := by
    rintro ⟨⟨c1m, cm1, cmm⟩, ⟨d1m, dm1, dmm, dm0, d0m⟩⟩
    simp only [binaryTable, toBoolTopMid_ofBoolTopMid]

/-- Number of Boolean-normal truth-collapsible three-valued valuation schemes (`256`). -/
theorem card_isBooleanNormal_and_isTruthCollapsible :
    Fintype.card {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsTruthCollapsible} = 256 := by
  rw [Fintype.card_congr equivIsBooleanNormalAndIsTruthCollapsible]
  simp only [Fintype.card_prod, Fintype.card_bool]

private def equivIsBooleanNormalAndIsFalsityCollapsible :
    {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsFalsityCollapsible} ≃
      (Bool × Bool × Bool × Bool × Bool) × (Bool × Bool × Bool) where
  toFun X :=
    ((toBoolMidBot (X.1.conjOp .top .mid), toBoolMidBot (X.1.conjOp .mid .top),
      toBoolMidBot (X.1.conjOp .mid .mid), toBoolMidBot (X.1.conjOp .mid .bot),
      toBoolMidBot (X.1.conjOp .bot .mid)),
     (toBoolMidBot (X.1.disjOp .mid .mid), toBoolMidBot (X.1.disjOp .mid .bot),
      toBoolMidBot (X.1.disjOp .bot .mid)))
  invFun
    | ((c1m, cm1, cmm, cm0, c0m), (dmm, dm0, d0m)) =>
      ⟨⟨unaryTable .bot .top .top,
        binaryTable .top (ofBoolMidBot c1m) .bot (ofBoolMidBot cm1) (ofBoolMidBot cmm)
          (ofBoolMidBot cm0) .bot (ofBoolMidBot c0m) .bot,
        binaryTable .top .top .top .top (ofBoolMidBot dmm) (ofBoolMidBot dm0)
          .top (ofBoolMidBot d0m) .bot⟩,
       (isBooleanNormal_and_isFalsityCollapsible_iff_cells _).mpr
         ⟨⟨rfl, rfl, rfl⟩,
          ⟨rfl, ofBoolMidBot_mem _, rfl, ofBoolMidBot_mem _, ofBoolMidBot_mem _,
           ofBoolMidBot_mem _, rfl, ofBoolMidBot_mem _, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, ofBoolMidBot_mem _, ofBoolMidBot_mem _, rfl,
           ofBoolMidBot_mem _, rfl⟩⟩⟩
  left_inv := fun ⟨X, hX⟩ ↦ by
    obtain ⟨⟨ht, hm, hb⟩, ⟨c11, c1m, c10, cm1, cmm, cm0, c01, c0m, c00⟩,
      ⟨d11, d1m, d10, dm1, dmm, dm0, d01, d0m, d00⟩⟩ :=
      (isBooleanNormal_and_isFalsityCollapsible_iff_cells X).mp hX
    exact Subtype.ext (ThreeValuedScheme.ext
      (unaryTable_eq ht hm hb)
      (binaryTable_eq c11 (eq_ofBoolMidBot_of_mem c1m) c10
        (eq_ofBoolMidBot_of_mem cm1) (eq_ofBoolMidBot_of_mem cmm) (eq_ofBoolMidBot_of_mem cm0)
        c01 (eq_ofBoolMidBot_of_mem c0m) c00)
      (binaryTable_eq d11 d1m d10 dm1 (eq_ofBoolMidBot_of_mem dmm) (eq_ofBoolMidBot_of_mem dm0)
        d01 (eq_ofBoolMidBot_of_mem d0m) d00))
  right_inv := by
    rintro ⟨⟨c1m, cm1, cmm, cm0, c0m⟩, ⟨dmm, dm0, d0m⟩⟩
    simp only [binaryTable, toBoolMidBot_ofBoolMidBot]

/-- Number of Boolean-normal falsity-collapsible three-valued valuation schemes (`256`). -/
theorem card_isBooleanNormal_and_isFalsityCollapsible :
    Fintype.card {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsFalsityCollapsible} = 256 := by
  rw [Fintype.card_congr equivIsBooleanNormalAndIsFalsityCollapsible]
  simp only [Fintype.card_prod, Fintype.card_bool]

/-! ### Disjointness and Combined `st` Scheme Counts -/

/-- No three-valued valuation scheme is both truth-collapsible and falsity-collapsible, since
truth-collapsibility forces `negOp .mid = .bot` while falsity-collapsibility forces
`negOp .mid = .top`. -/
theorem not_isTruthCollapsible_and_isFalsityCollapsible (X : ThreeValuedScheme) :
    ¬(X.IsTruthCollapsible ∧ X.IsFalsityCollapsible) := by
  rintro ⟨ht, hf⟩
  have hbot : X.negOp .mid = .bot :=
    ((isTruthCollapsible_iff_cells X).mp ht).1.2.1
  have htop : X.negOp .mid = .top :=
    ((isFalsityCollapsible_iff_cells X).mp hf).1.2.1
  rw [hbot] at htop
  cases htop

private def subtypeOrEquivSum {α : Type*} {P Q : α → Prop} [DecidablePred P]
    (hdisj : ∀ a, ¬(P a ∧ Q a)) :
    {a : α // P a ∨ Q a} ≃ {a : α // P a} ⊕ {a : α // Q a} where
  toFun := fun ⟨a, ha⟩ ↦
    if hp : P a then Sum.inl ⟨a, hp⟩ else Sum.inr ⟨a, ha.resolve_left hp⟩
  invFun := Sum.elim (fun ⟨a, hp⟩ ↦ ⟨a, Or.inl hp⟩) (fun ⟨a, hq⟩ ↦ ⟨a, Or.inr hq⟩)
  left_inv := fun ⟨a, ha⟩ ↦ by
    dsimp only
    split_ifs with hp <;> rfl
  right_inv := by
    rintro (⟨a, hp⟩ | ⟨a, hq⟩)
    · simp [hp]
    · have hnp : ¬P a := fun hp ↦ hdisj a ⟨hp, hq⟩
      simp [hnp]

/-- Number of Boolean-normal collapsible three-valued valuation schemes (`512`). -/
theorem card_isBooleanNormal_and_isCollapsible :
    Fintype.card {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsCollapsible} = 512 := by
  let e1 :
      {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsCollapsible} ≃
        {X : ThreeValuedScheme //
          (X.IsBooleanNormal ∧ X.IsTruthCollapsible) ∨
            (X.IsBooleanNormal ∧ X.IsFalsityCollapsible)} :=
    Equiv.subtypeEquivRight fun X ↦ by
      rw [ThreeValuedScheme.isCollapsible_iff, and_or_left]
  let e2 := subtypeOrEquivSum
    (P := fun X : ThreeValuedScheme ↦ X.IsBooleanNormal ∧ X.IsTruthCollapsible)
    (Q := fun X : ThreeValuedScheme ↦ X.IsBooleanNormal ∧ X.IsFalsityCollapsible)
    fun X ⟨ht, hf⟩ ↦ not_isTruthCollapsible_and_isFalsityCollapsible X ⟨ht.2, hf.2⟩
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sum,
    card_isBooleanNormal_and_isTruthCollapsible, card_isBooleanNormal_and_isFalsityCollapsible]

/-- Number of Boolean-normal three-valued valuation schemes that are either monotonic or
collapsible (`528`). -/
theorem card_isBooleanNormal_and_isMonotonic_or_isCollapsible :
    Fintype.card
      {X : ThreeValuedScheme // X.IsBooleanNormal ∧ (X.IsMonotonic ∨ X.IsCollapsible)} = 528 := by
  let e1 :
      {X : ThreeValuedScheme // X.IsBooleanNormal ∧ (X.IsMonotonic ∨ X.IsCollapsible)} ≃
        {X : ThreeValuedScheme //
          (X.IsBooleanNormal ∧ X.IsMonotonic) ∨
            (X.IsBooleanNormal ∧ X.IsCollapsible)} :=
    Equiv.subtypeEquivRight fun _ ↦ and_or_left
  let e2 := subtypeOrEquivSum
    (P := fun X : ThreeValuedScheme ↦ X.IsBooleanNormal ∧ X.IsMonotonic)
    (Q := fun X : ThreeValuedScheme ↦ X.IsBooleanNormal ∧ X.IsCollapsible)
    fun _ ⟨hm, hc⟩ ↦ ThreeValuedScheme.not_isCollapsible_of_isMonotonic hm.2 hc.2
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sum,
    card_isBooleanNormal_and_isMonotonic, card_isBooleanNormal_and_isCollapsible]

/-! ### Classicality Cardinalities and Domain Sharpness -/

/-- Over any nonempty atom type `P`, exactly `8192` valuation schemes make `ss` inferentially
classical. -/
theorem natCard_isInferentiallyClassical_ss (P : Type*) [Nonempty P] :
    Nat.card {X : ThreeValuedScheme // X.IsInferentiallyClassical .ss P} = 8192 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ isInferentiallyClassical_ss_iff X),
    Nat.card_eq_fintype_card, card_isFalsityCollapsible]

/-- Over any nonempty atom type `P`, exactly `8192` valuation schemes make `tt` inferentially
classical. -/
theorem natCard_isInferentiallyClassical_tt (P : Type*) [Nonempty P] :
    Nat.card {X : ThreeValuedScheme // X.IsInferentiallyClassical .tt P} = 8192 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ isInferentiallyClassical_tt_iff X),
    Nat.card_eq_fintype_card, card_isTruthCollapsible]

/-- Over any nontrivial atom type `P`, exactly `528` valuation schemes make `st` inferentially
classical. -/
theorem natCard_isInferentiallyClassical_st (P : Type*) [Nontrivial P] :
    Nat.card {X : ThreeValuedScheme // X.IsInferentiallyClassical .st P} = 528 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ isInferentiallyClassical_st_iff X),
    Nat.card_eq_fintype_card, card_isBooleanNormal_and_isMonotonic_or_isCollapsible]

/-- Over the empty atom type `Empty`, all `3 ^ 21` valuation schemes are vacuously inferentially
classical under any of the five consequence relations. -/
theorem natCard_isInferentiallyClassical_empty (kind : ThreeValuedConsequence) :
    Nat.card {X : ThreeValuedScheme // X.IsInferentiallyClassical kind Empty} = 3 ^ 21 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun X ↦ isInferentiallyClassical_empty kind X),
    Nat.card_eq_fintype_card, card_threeValuedScheme]

/-- Sharpness of `[Nontrivial P]` in `natCard_isInferentiallyClassical_st`: over a singleton atom
type `Unit`, strictly more than `528` valuation schemes are inferentially classical under `st`. -/
theorem natCard_isInferentiallyClassical_st_unit_gt :
    528 < Nat.card {X : ThreeValuedScheme // X.IsInferentiallyClassical .st Unit} := by
  let S : Set ThreeValuedScheme :=
    {X | X.IsBooleanNormal ∧ (X.IsMonotonic ∨ X.IsCollapsible)}
  let T : Set ThreeValuedScheme :=
    {X | X.IsInferentiallyClassical .st Unit}
  have hsub : S ⊆ T := fun _ hX ↦
    isInferentiallyClassical_st_of_isBooleanNormal_and_isMonotonic_or_isCollapsible hX.1 hX.2
  have hu := unitStCounterexampleScheme_classical_unit_not_monotonic_or_collapsible
  have hmemT : unitStCounterexampleScheme ∈ T := hu.1
  have hnmemS : unitStCounterexampleScheme ∉ S := fun h ↦ h.2.elim hu.2.2.1 hu.2.2.2
  have hssub : S ⊂ T :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hnmemS (heq ▸ hmemT)⟩
  have hlt : Nat.card ↥S < Nat.card ↥T := (Set.toFinite T).card_lt_card hssub
  have hS : Nat.card ↥S = 528 := by
    have he : ↥S ≃
        {X : ThreeValuedScheme // X.IsBooleanNormal ∧ (X.IsMonotonic ∨ X.IsCollapsible)} :=
      Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
    rw [Nat.card_congr he, Nat.card_eq_fintype_card,
      card_isBooleanNormal_and_isMonotonic_or_isCollapsible]
  have hT :
      Nat.card ↥T = Nat.card {X : ThreeValuedScheme // X.IsInferentiallyClassical .st Unit} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  rwa [hS, hT] at hlt

/-! ### Negation Fixed-Point Dichotomy for Naive Truth -/

/-- Every Boolean-normal monotonic valuation scheme has a negation fixed point (`X.negOp .mid =
.mid`), enabling stable Liar-sentence valuations for naive truth under `st`. -/
theorem exists_negOp_fixedPoint_of_isBooleanNormal_of_isMonotonic {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hm : X.IsMonotonic) :
    ∃ x : KleeneThreeChain, X.negOp x = x :=
  ⟨.mid, ((isBooleanNormal_and_isMonotonic_iff_cells X).mp ⟨hbn, hm⟩).1.2.1⟩

private lemma neg_ne_self_of_isCollapsibleUnary {α : Bool}
    {f : KleeneThreeChain → KleeneThreeChain}
    (hf : KleeneThreeChain.IsCollapsibleUnary α f (!·)) (x : KleeneThreeChain) :
    f x ≠ x := by
  intro hfx
  have h := (KleeneThreeChain.isCollapsibleUnary_iff α f (!·)).mp hf x
  rw [hfx] at h
  cases hcol : KleeneThreeChain.collapser α x <;> simp [hcol] at h

/-- No collapsible valuation scheme has a negation fixed point on `KleeneThreeChain`, obstructing
stable Liar-sentence valuations for naive truth. -/
theorem negOp_ne_self_of_isCollapsible {X : ThreeValuedScheme} (hc : X.IsCollapsible)
    (x : KleeneThreeChain) : X.negOp x ≠ x := by
  rcases (ThreeValuedScheme.isCollapsible_iff X).mp hc with ht | hf
  · exact neg_ne_self_of_isCollapsibleUnary
      ((ThreeValuedScheme.isTruthCollapsible_iff X).mp ht).1 x
  · exact neg_ne_self_of_isCollapsibleUnary
      ((ThreeValuedScheme.isFalsityCollapsible_iff X).mp hf).1 x

end Papers.arxiv_2312_16035
