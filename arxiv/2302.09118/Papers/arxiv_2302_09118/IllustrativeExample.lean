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

public import Papers.arxiv_2302_09118.Defs
public import Papers.arxiv_2302_09118.ParametricSolutions
public import Papers.arxiv_2302_09118.SubsumptiveSolutions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Section 5 Illustrative Example, Figure 1 Collapse, and Non-Vacuity Witnesses

This module formalizes Figure 1 (Section 1) and the full illustrative example of Section 5
(Goodstein 1963 / Rushdi's Equations 31–46 and Figures 3–7) of `arXiv:2302.09118` (*An Overview of
Recent Developments in 'Big' Boolean Equations* by Ali Muhammad Ali Rushdi):

## Main definitions

* `B16`, `B8`: the free Boolean algebra `FB(a, b)` of 16 elements and its collapse `B₈` obtained
  by nullifying the atom `a ⊓ b` (Section 1, Fig. 1).
* `goodsteinF`, `goodsteinG`, `goodsteinGVec`: the benchmark Boolean equation
  `f(X, Y) = c(a ∨ X)(b ∨ Y) = 0` and its complement `g(X, Y) = c̄ ∨ āX̄ ∨ b̄Ȳ = 1` (Eqs. 31–32).
* `B256`, `B128`, `goodsteinG256`: the free algebra `FB(a, b, c)` (256 elements) and its
  collapse `B₁₂₈` (128 elements, 7 atoms) after enforcing `a ⊓ b ⊓ c = ⊥` (Section 5.1, Eq. 34).
* `symParamX`, `symParamY`: symmetric direct parametric solution (Eqs. 38a–38b).
* `goodsteinSubsumptiveBounds`, `asymParam1X`, `asymParam1Y`, `asymParam2X`, `asymParam2Y`:
  subsumptive general solution (Eqs. 41a–41c) and asymmetric parametric solutions (Eqs. 42, 44).
* `goodsteinBinaryParam`: explicit 12-binary-parameter permutative-additive solution over `B₁₂₈`
  (Section 5.3, Figs. 6–7).

## Main results

* `card_B16`, `card_B8`, `no_single_generator_B8`: Fig. 1 collapse from `B₁₆` to `B₈` both
  needing at least 2 generators.
* `compl_goodsteinF`, `goodsteinG_booleShannon`, `goodsteinG_consistency_iff`: Boole–Shannon
  expansion (Eq. 33) and consistency condition `a ⊓ b ⊓ c = ⊥` (Eq. 34) in any Boolean algebra.
* `goodsteinG256_atomAppearances`, `goodsteinG256_unconditional_card`, `card_B128`,
  `goodsteinG256_conditional_card`, `goodsteinG256_sharedParamCount`,
  `goodsteinG256_indepParamCount`: exact atom counts (`4, 3, 4, 2, 4, 2, 4, 0`), `N = 3072`
  particular solutions (Eq. 35), `E' = 2` shared parameters (Eq. 36), and `E = 12` independent
  binary parameters (Section 5.3).
* `eq_37a_simplifies_to_38a`, `eq_37b_simplifies_to_38b`, `eq_39_substitution`,
  `eq_40_substitution`, `symParam_complete_iff`: complete verification of Section 5.1.
* `goodsteinSubsumptiveBounds_valid`, `goodsteinSubsumptive_iff`, `eq_42b_algebra`,
  `eq_43_substitution`, `asymParam1_complete_iff`, `eq_44b_algebra`, `eq_44_substitution`,
  `asymParam2_complete_iff`: complete verification of Section 5.2.
* `goodsteinBinaryParam_sound`, `goodsteinBinaryParam_surjective`,
  `eq_45_particular_solution`, `eq_46_particular_solution`: complete verification of Section 5.3.
* `eq_19_literal_index_discrepancy`, `eq_38b_middle_typo_counterexample`,
  `eq_44b_trailing_typo_counterexample`: compiling witnesses for typographical discrepancies
  documented in `README.md` (`## Formalization Notes`).
* `nonvacuity_big_boolean_equation`: unconditional non-degenerate joint-hypothesis witness on
  `B₁₂₈`.
-/

public section

namespace Papers.arxiv_2302_09118

open Cslib

universe u

/-! ### Private MCF transfer principle for identities in any Boolean algebra -/

private def BoolExpr.mapConst {B₁ B₂ : Type*} {n : ℕ} (f : B₁ → B₂) :
    BoolExpr B₁ n → BoolExpr B₂ n
  | .const c => .const (f c)
  | .var i => .var i
  | .sup e₁ e₂ => .sup (e₁.mapConst f) (e₂.mapConst f)
  | .inf e₁ e₂ => .inf (e₁.mapConst f) (e₂.mapConst f)
  | .compl e => .compl (e.mapConst f)

private theorem BoolExpr.eval_mapConst_ofBool {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (e : BoolExpr Bool n) (A : BitString n) :
    (e.mapConst (ofBool (B := B))).eval (ofBitString A) = ofBool (e.eval A) := by
  induction e with
  | const c => rfl
  | var i => rfl
  | sup e₁ e₂ ih₁ ih₂ => simp [BoolExpr.mapConst, ih₁, ih₂]
  | inf e₁ e₂ ih₁ ih₂ => simp [BoolExpr.mapConst, ih₁, ih₂]
  | compl e ih => simp [BoolExpr.mapConst, ih]

private theorem boolAlg_eq_of_bool {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (e₁ e₂ : BoolExpr Bool n) (h : ∀ A : BitString n, e₁.eval A = e₂.eval A)
    (Z : Fin n → B) :
    (e₁.mapConst (ofBool (B := B))).eval Z = (e₂.mapConst (ofBool (B := B))).eval Z := by
  have heq := IsBooleanFunc.ext_ofBitString
    (e₁.mapConst (ofBool (B := B))).eval_isBooleanFunc
    (e₂.mapConst (ofBool (B := B))).eval_isBooleanFunc fun A ↦ by
      rw [BoolExpr.eval_mapConst_ofBool, BoolExpr.eval_mapConst_ofBool, h A]
  exact congr_fun heq Z

/-! ### Figure 1 (Section 1): Collapse of `B₁₆ = FB(a, b)` to `B₈` -/

/-- The 16-element free Boolean algebra `B₁₆ = FB(a, b)` on two generators (Fig. 1). -/
abbrev B16 : Type := FreeBoolAlg 2

/-- Generator `a` of `B₁₆ = FB(a, b)`. -/
def genA2 : B16 := freeGen 2 0

/-- Generator `b` of `B₁₆ = FB(a, b)`. -/
def genB2 : B16 := freeGen 2 1

/-- The 8-element collapsed Boolean algebra `B₈` obtained from `B₁₆ = FB(a, b)` by nullifying the
atom `a ⊓ b` (Fig. 1). -/
abbrev B8 : Type := CollapsedAlg (genA2 ⊓ genB2)ᶜ

/-- `B₁₆ = FB(a, b)` has 16 elements (Fig. 1). -/
theorem card_B16 : Fintype.card B16 = 16 := by
  rw [card_freeBoolAlg]
  rfl

/-- `B₁₆` has 4 atoms (Fig. 1). -/
theorem card_atoms_B16 : (atomFinset B16).card = 4 := by
  classical
  rw [card_atomFinset, card_atoms_freeBoolAlg 2]
  rfl

private theorem B8_atom_count [DecidablePred (IsAtom (α := B16))]
    [DecidableRel ((· ≤ ·) : B16 → B16 → Prop)] :
    (Finset.univ.filter (fun T : Atom B16 ↦ T.val ≤ (genA2 ⊓ genB2)ᶜ)).card = 3 := by
  have hcard :
      (Finset.univ.filter (fun T : Atom B16 ↦ T.val ≤ (genA2 ⊓ genB2)ᶜ)).card =
      (Finset.univ.filter (fun c : BitString 2 ↦
        freeAtom 2 c ≤ (genA2 ⊓ genB2)ᶜ)).card := by
    refine Finset.card_bij (fun T _ ↦ (freeAtomEquiv 2).symm T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have heq : freeAtom 2 ((freeAtomEquiv 2).symm T) = T.val := by
        simpa only [freeAtomEquiv_apply] using
          congrArg Subtype.val ((freeAtomEquiv 2).apply_symm_apply T)
      rwa [heq]
    · intro T₁ _ T₂ _ hEq
      exact (freeAtomEquiv 2).symm.injective hEq
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨freeAtomEquiv 2 c, ?_, (freeAtomEquiv 2).symm_apply_apply c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeAtomEquiv_apply]
      exact hc
  rw [hcard]
  have hfilt :
      (Finset.univ.filter (fun c : BitString 2 ↦ freeAtom 2 c ≤ (genA2 ⊓ genB2)ᶜ)) =
      (Finset.univ.filter (fun c : BitString 2 ↦ !(c 0 && c 1))) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeAtom_le_iff]
    rfl
  rw [hfilt]
  decide

/-- `B₈` has 8 elements (Fig. 1). -/
theorem card_B8 : Fintype.card B8 = 8 := by
  classical
  rw [CollapsedAlg.card_eq_two_pow, B8_atom_count]
  rfl

/-- `B₈` has 3 atoms (Fig. 1). -/
theorem card_atoms_B8 : (atomFinset B8).card = 3 := by
  classical
  rw [card_atomFinset, Fintype.card_congr (CollapsedAlg.atomEquiv _), Fintype.card_subtype]
  exact B8_atom_count

/-- Neither `B₁₆` nor its collapsed algebra `B₈` can be generated by fewer than 2 generators
(Fig. 1: "Both algebras need (at least) two generators `a` and `b`"). -/
theorem no_single_generator_B8 (G : Finset B8)
    (hgen : BooleanSubalgebra.closure (G : Set B8) = ⊤) : 2 ≤ G.card := by
  classical
  have hle := card_atoms_le_two_pow_of_closure_eq_top G hgen
  have h3 : Fintype.card (Atom B8) = 3 := by
    rw [Fintype.card_congr (CollapsedAlg.atomEquiv _), Fintype.card_subtype]
    exact B8_atom_count
  rw [h3] at hle
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ G.card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

/-! ### Section 5: Goodstein's Boolean equation (Eqs. 31–34) -/

/-- Goodstein's zero-form Boolean function `f(X, Y) = c (a ∨ X) (b ∨ Y)` (Eq. 31). -/
@[expose] def goodsteinF {B : Type u} [BooleanAlgebra B] (a b c X Y : B) : B :=
  c ⊓ (a ⊔ X) ⊓ (b ⊔ Y)

/-- Goodstein's one-form Boolean function `g(X, Y) = c̄ ∨ ā X̄ ∨ b̄ Ȳ` (Eq. 32). -/
@[expose] def goodsteinG {B : Type u} [BooleanAlgebra B] (a b c X Y : B) : B :=
  cᶜ ⊔ (aᶜ ⊓ Xᶜ) ⊔ (bᶜ ⊓ Yᶜ)

/-- Vectorized form `g : B² → B` of Goodstein's equation with `Z 0 = X` and `Z 1 = Y`. -/
@[expose] def goodsteinGVec {B : Type u} [BooleanAlgebra B] (a b c : B) (Z : Fin 2 → B) : B :=
  goodsteinG a b c (Z 0) (Z 1)

/-- Equation (32): `g(X, Y) = (f(X, Y))ᶜ` in any Boolean algebra `B`. -/
theorem compl_goodsteinF {B : Type u} [BooleanAlgebra B] (a b c X Y : B) :
    (goodsteinF a b c X Y)ᶜ = goodsteinG a b c X Y := by
  simp only [goodsteinF, goodsteinG, compl_inf, compl_sup]

/-- `goodsteinGVec a b c` is a Boolean function over any Boolean algebra `B`. -/
theorem goodsteinGVec_isBooleanFunc {B : Type u} [BooleanAlgebra B] (a b c : B) :
    IsBooleanFunc (goodsteinGVec a b c) :=
  (((isBooleanFunc_const cᶜ).sup ((isBooleanFunc_const aᶜ).inf (isBooleanFunc_var 0).compl)).sup
    ((isBooleanFunc_const bᶜ).inf (isBooleanFunc_var 1).compl))

/-- Equation (33): exact Boole–Shannon expansion of `g(X, Y)` in any Boolean algebra `B`. -/
theorem goodsteinG_booleShannon {B : Type u} [BooleanAlgebra B] (a b c X Y : B) :
    goodsteinG a b c X Y =
      ((aᶜ ⊔ bᶜ ⊔ cᶜ) ⊓ (Xᶜ ⊓ Yᶜ)) ⊔
      ((aᶜ ⊔ cᶜ) ⊓ (Xᶜ ⊓ Y)) ⊔
      ((bᶜ ⊔ cᶜ) ⊓ (X ⊓ Yᶜ)) ⊔
      (cᶜ ⊓ (X ⊓ Y)) := by
  let eL : BoolExpr Bool 5 :=
    .sup (.sup (.compl (.var 2)) (.inf (.compl (.var 0)) (.compl (.var 3))))
      (.inf (.compl (.var 1)) (.compl (.var 4)))
  let eR : BoolExpr Bool 5 :=
    .sup (.sup (.sup
      (.inf (.sup (.sup (.compl (.var 0)) (.compl (.var 1))) (.compl (.var 2)))
        (.inf (.compl (.var 3)) (.compl (.var 4))))
      (.inf (.sup (.compl (.var 0)) (.compl (.var 2)))
        (.inf (.compl (.var 3)) (.var 4))))
      (.inf (.sup (.compl (.var 1)) (.compl (.var 2)))
        (.inf (.var 3) (.compl (.var 4)))))
      (.inf (.compl (.var 2)) (.inf (.var 3) (.var 4)))
  have hbool : ∀ A : BitString 5, eL.eval A = eR.eval A := by decide
  have h := boolAlg_eq_of_bool eL eR hbool ![a, b, c, X, Y]
  simpa [eL, eR, BoolExpr.mapConst, goodsteinG] using h

/-- Exact natural-map (VEKM) discriminants of `goodsteinGVec a b c` (Fig. 3). -/
theorem goodsteinG_discriminants {B : Type u} [BooleanAlgebra B] (a b c : B) :
    goodsteinG a b c ⊥ ⊥ = aᶜ ⊔ bᶜ ⊔ cᶜ ∧
    goodsteinG a b c ⊥ ⊤ = aᶜ ⊔ cᶜ ∧
    goodsteinG a b c ⊤ ⊥ = bᶜ ⊔ cᶜ ∧
    goodsteinG a b c ⊤ ⊤ = cᶜ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [goodsteinG, compl_bot, compl_top, inf_top_eq,
    inf_bot_eq, sup_bot_eq]
  · ac_rfl
  · exact sup_comm _ _
  · exact sup_comm _ _

/-- Equation (34): in any Boolean algebra `B`, `g(X, Y) = ⊤` has a solution iff `a ⊓ b ⊓ c = ⊥`
(equivalently `aᶜ ⊔ bᶜ ⊔ cᶜ = ⊤`). -/
theorem goodsteinG_consistency_iff {B : Type u} [BooleanAlgebra B] (a b c : B) :
    (∃ X Y : B, goodsteinG a b c X Y = ⊤) ↔ a ⊓ b ⊓ c = ⊥ := by
  have hcons := exists_sol_iff_totalEliminant_eq_top (goodsteinGVec_isBooleanFunc a b c)
  have htot : totalEliminant (goodsteinGVec a b c) = aᶜ ⊔ bᶜ ⊔ cᶜ := by
    rw [totalEliminant_eq_sup]
    apply le_antisymm
    · refine Finset.sup_le fun A _ ↦ ?_
      cases h0 : A 0 <;> cases h1 : A 1 <;>
        simp only [goodsteinGVec, goodsteinG, h0, h1, ofBitString_apply, ofBool_false,
          ofBool_true, compl_bot, compl_top, inf_top_eq, inf_bot_eq, sup_bot_eq]
      · exact sup_le (sup_le le_sup_right (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left)
      · exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
      · exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
      · exact le_sup_right
    · have h00 : goodsteinGVec a b c (ofBitString (fun _ : Fin 2 ↦ false)) = aᶜ ⊔ bᶜ ⊔ cᶜ := by
        simpa [goodsteinGVec] using (goodsteinG_discriminants a b c).1
      rw [← h00]
      exact Finset.le_sup (f := fun A : BitString 2 ↦ goodsteinGVec a b c (ofBitString A))
        (Finset.mem_univ (fun _ ↦ false))
  rw [htot] at hcons
  have hcompl : aᶜ ⊔ bᶜ ⊔ cᶜ = ⊤ ↔ a ⊓ b ⊓ c = ⊥ := by
    rw [← compl_inf, ← compl_inf, compl_eq_top]
  rw [← hcompl]
  constructor
  · rintro ⟨X, Y, hXY⟩
    exact hcons.mp ⟨![X, Y], hXY⟩
  · intro h
    obtain ⟨Z, hZ⟩ := hcons.mpr h
    exact ⟨Z 0, Z 1, hZ⟩

/-! ### Exact counting over `B₂₅₆ = FB(a, b, c)` and collapse to `B₁₂₈` (Eqs. 34–36) -/

/-- The 256-element free Boolean algebra `B₂₅₆ = FB(a, b, c)` (Section 5). -/
abbrev B256 : Type := FreeBoolAlg 3

/-- Generator `a` of `B₂₅₆ = FB(a, b, c)`. -/
def ga : B256 := freeGen 3 0

/-- Generator `b` of `B₂₅₆ = FB(a, b, c)`. -/
def gb : B256 := freeGen 3 1

/-- Generator `c` of `B₂₅₆ = FB(a, b, c)`. -/
def gc : B256 := freeGen 3 2

/-- Goodstein's function `g(X, Y)` over `B₂₅₆ = FB(a, b, c)`. -/
def goodsteinG256 : (Fin 2 → B256) → B256 := goodsteinGVec ga gb gc

/-- `goodsteinG256` is a Boolean function over `B₂₅₆`. -/
theorem goodsteinG256_isBooleanFunc : IsBooleanFunc goodsteinG256 :=
  goodsteinGVec_isBooleanFunc ga gb gc

/-- The collapsed 128-element Boolean algebra `B₁₂₈` obtained from `B₂₅₆` by nullifying the atom
`a ⊓ b ⊓ c` (Section 5.1, line 360). -/
abbrev B128 : Type := CollapsedAlg (consistencyElem goodsteinG256)

/-- `B₂₅₆ = FB(a, b, c)` has 256 elements (Section 5). -/
theorem card_B256 : Fintype.card B256 = 256 := by
  rw [card_freeBoolAlg]
  rfl

/-- Consistency element of `goodsteinG256` is `(a ⊓ b ⊓ c)ᶜ` (Eq. 34). -/
theorem goodsteinG256_consistencyElem :
    consistencyElem goodsteinG256 = (ga ⊓ gb ⊓ gc)ᶜ := by
  rw [consistencyElem_eq_sup, ← totalEliminant_eq_sup]
  have htot : totalEliminant goodsteinG256 = gaᶜ ⊔ gbᶜ ⊔ gcᶜ := by
    rw [totalEliminant_eq_sup]
    apply le_antisymm
    · refine Finset.sup_le fun A _ ↦ ?_
      cases h0 : A 0 <;> cases h1' : A 1 <;>
        simp only [goodsteinG256, goodsteinGVec, goodsteinG, h0, h1', ofBitString_apply,
          ofBool_false, ofBool_true, compl_bot, compl_top, inf_top_eq, inf_bot_eq, sup_bot_eq]
      · exact sup_le (sup_le le_sup_right (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left)
      · exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
      · exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
      · exact le_sup_right
    · have h00 : goodsteinG256 (ofBitString (fun _ : Fin 2 ↦ false)) = gaᶜ ⊔ gbᶜ ⊔ gcᶜ := by
        simpa [goodsteinG256, goodsteinGVec] using (goodsteinG_discriminants ga gb gc).1
      rw [← h00]
      exact Finset.le_sup (f := fun A : BitString 2 ↦ goodsteinG256 (ofBitString A))
        (Finset.mem_univ (fun _ ↦ false))
  rw [htot, ← compl_inf, ← compl_inf]

private def goodsteinCell (c : BitString 3) (A : BitString 2) : Bool :=
  !(c 2) || (!(c 0) && !(A 0)) || (!(c 1) && !(A 1))

private theorem freeAtom_le_goodsteinG256_iff (c : BitString 3) (A : BitString 2) :
    freeAtom 3 c ≤ goodsteinG256 (ofBitString A) ↔ goodsteinCell c A = true := by
  rw [freeAtom_le_iff]
  have h0 : ofBool (B := B256) (A 0) c = A 0 := by cases A 0 <;> rfl
  have h1 : ofBool (B := B256) (A 1) c = A 1 := by cases A 1 <;> rfl
  simp [goodsteinG256, goodsteinGVec, goodsteinG, goodsteinCell, ga, gb, gc, freeGen_apply,
    h0, h1]

private def goodsteinAtomCount (c : BitString 3) : ℕ :=
  (Finset.univ.filter (fun A : BitString 2 ↦ goodsteinCell c A = true)).card

/-- Exact atom appearance counts for all 8 atoms of `B₂₅₆ = FB(a, b, c)` (Section 5.1, line 353):
`4, 3, 4, 2, 4, 2, 4, 0` (with `abc` having `0` appearances). -/
theorem goodsteinG256_atomAppearances (c : BitString 3) :
    atomAppearances goodsteinG256 (freeAtomEquiv 3 c) =
      if c 2 = false then 4
      else if c 0 = false ∧ c 1 = false then 3
      else if c 0 = true ∧ c 1 = true then 0
      else 2 := by
  classical
  have heq : atomAppearances goodsteinG256 (freeAtomEquiv 3 c) = goodsteinAtomCount c := by
    rw [atomAppearances_eq_card_filter]
    unfold goodsteinAtomCount
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeAtomEquiv_apply]
    exact freeAtom_le_goodsteinG256_iff c A
  rw [heq]
  clear heq
  revert c
  decide

/-- Unconditional solution count over `B₂₅₆ = FB(a, b, c)` is `0` because the atom `abc` never
appears (`n_{111} = 0`; Section 5.1). -/
theorem goodsteinG256_unconditional_card :
    @Fintype.card {Z : Fin 2 → B256 // goodsteinG256 Z = ⊤} (Fintype.ofFinite _) = 0 := by
  rw [card_solutions_eq_prod goodsteinG256_isBooleanFunc,
    ← Finset.mul_prod_erase (atomFinset B256) _ (mem_atomFinset (freeAtomEquiv 3 (fun _ ↦ true))),
    goodsteinG256_atomAppearances]
  simp

/-- `B₁₂₈` has cardinality `128` (`7` asserted atoms; Section 5.1, line 360). -/
theorem card_B128 : Fintype.card B128 = 128 := by
  classical
  rw [CollapsedAlg.card_eq_two_pow, goodsteinG256_consistencyElem]
  have h7 : (Finset.univ.filter (fun T : Atom B256 ↦ T.val ≤ (ga ⊓ gb ⊓ gc)ᶜ)).card = 7 := by
    have hcard :
        (Finset.univ.filter (fun T : Atom B256 ↦ T.val ≤ (ga ⊓ gb ⊓ gc)ᶜ)).card =
        (Finset.univ.filter (fun c : BitString 3 ↦
          freeAtom 3 c ≤ (ga ⊓ gb ⊓ gc)ᶜ)).card := by
      refine Finset.card_bij (fun T _ ↦ (freeAtomEquiv 3).symm T) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        have heq : freeAtom 3 ((freeAtomEquiv 3).symm T) = T.val := by
          simpa only [freeAtomEquiv_apply] using
            congrArg Subtype.val ((freeAtomEquiv 3).apply_symm_apply T)
        rwa [heq]
      · intro T₁ _ T₂ _ hEq
        exact (freeAtomEquiv 3).symm.injective hEq
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        refine ⟨freeAtomEquiv 3 c, ?_, (freeAtomEquiv 3).symm_apply_apply c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeAtomEquiv_apply]
        exact hc
    rw [hcard]
    have hfilt :
        (Finset.univ.filter (fun c : BitString 3 ↦ freeAtom 3 c ≤ (ga ⊓ gb ⊓ gc)ᶜ)) =
        (Finset.univ.filter (fun c : BitString 3 ↦ !(c 0 && c 1 && c 2))) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeAtom_le_iff]
      rfl
    rw [hfilt]
    decide
  rw [h7]
  rfl

private theorem goodsteinG256_assertedAtoms_bij :
    assertedAtoms goodsteinG256 =
      (Finset.univ.filter (fun c : BitString 3 ↦ !(c 0 && c 1 && c 2))).map
        (freeAtomEquiv 3).toEmbedding := by
  classical
  ext T
  simp only [mem_assertedAtoms_iff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · intro hne
    refine ⟨(freeAtomEquiv 3).symm T, ?_, (freeAtomEquiv 3).apply_symm_apply T⟩
    have hcnt := goodsteinG256_atomAppearances ((freeAtomEquiv 3).symm T)
    rw [(freeAtomEquiv 3).apply_symm_apply] at hcnt
    rw [hcnt] at hne
    generalize (freeAtomEquiv 3).symm T = c at hne ⊢
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> simp_all
  · rintro ⟨c, hc, rfl⟩
    rw [goodsteinG256_atomAppearances]
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> simp_all

/-- Equation (35): the number of conditional particular solutions of Goodstein's equation over
`B₁₂₈` is `N_particular = 2² * 3¹ * 4⁴ = 3072`. -/
theorem goodsteinG256_conditional_card :
    @Fintype.card {Z : Fin 2 → B128 //
      CollapsedAlg.collapseFunc (consistencyElem goodsteinG256) goodsteinG256 Z = ⊤}
      (Fintype.ofFinite _) = 3072 := by
  rw [card_collapsed_solutions_eq_prod, goodsteinG256_assertedAtoms_bij, Finset.prod_map]
  simp only [Equiv.toEmbedding_apply, goodsteinG256_atomAppearances]
  decide

/-- Equation (36): the minimum number of shared parameters for Goodstein's equation is
`E' = ⌈log₂ 4⌉ = 2`. -/
theorem goodsteinG256_sharedParamCount : sharedParamCount goodsteinG256 = 2 := by
  rw [sharedParamCount_eq_sup, goodsteinG256_assertedAtoms_bij, Finset.sup_map]
  have hfn :
      ((fun T ↦ minAtomParams (atomAppearances goodsteinG256 T)) ∘
        ⇑(freeAtomEquiv 3).toEmbedding) =
      fun c ↦ minAtomParams (atomAppearances goodsteinG256 (freeAtomEquiv 3 c)) := rfl
  rw [hfn]
  simp only [goodsteinG256_atomAppearances, minAtomParams_eq_clog]
  decide

/-- Section 5.3 (line 445): the total number of independent binary parameters across the 7
asserted atoms is `E = 12`. -/
theorem goodsteinG256_indepParamCount : indepParamCount goodsteinG256 = 12 := by
  rw [indepParamCount_eq_sum, goodsteinG256_assertedAtoms_bij, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, goodsteinG256_atomAppearances, minAtomParams_eq_clog]
  decide

/-- Formalization-note witness for Eq. (19): summing `⌈log₂ nᵢ⌉` over only `k = 3` atoms
(matching the printed index range `i = 1..k` in Eq. 19) gives at most `6`, strictly smaller than
the actual independent parameter count `E = 12` computed in Section 5.3. -/
theorem eq_19_literal_index_discrepancy (S : Finset (Atom B256)) (hS : S.card = 3) :
    ∑ T ∈ S, minAtomParams (atomAppearances goodsteinG256 T) <
      indepParamCount goodsteinG256 := by
  rw [goodsteinG256_indepParamCount]
  have hle : ∀ T ∈ S, minAtomParams (atomAppearances goodsteinG256 T) ≤ 2 := by
    intro T _
    have hcnt := goodsteinG256_atomAppearances ((freeAtomEquiv 3).symm T)
    rw [(freeAtomEquiv 3).apply_symm_apply] at hcnt
    rw [hcnt, minAtomParams_eq_clog]
    generalize (freeAtomEquiv 3).symm T = c
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> decide
  calc
    ∑ T ∈ S, minAtomParams (atomAppearances goodsteinG256 T)
        ≤ ∑ _T ∈ S, 2 := Finset.sum_le_sum hle
    _ = 2 * 3 := by simp [hS, mul_comm]
    _ < 12 := by decide

/-! ### Section 5.1: Direct symmetric parametric solution (Eqs. 37–40) -/

/-- Direct symmetric parametric formula for `X` (Eq. 38a): `X = u (b̄ v̄ ∨ c̄)`. -/
@[expose] def symParamX {B : Type u} [BooleanAlgebra B] (b c u v : B) : B :=
  u ⊓ ((bᶜ ⊓ vᶜ) ⊔ cᶜ)

/-- Direct symmetric parametric formula for `Y` (Eq. 38b): `Y = v (ā ū ∨ c̄)`. -/
@[expose] def symParamY {B : Type u} [BooleanAlgebra B] (a c u v : B) : B :=
  v ⊓ ((aᶜ ⊓ uᶜ) ⊔ cᶜ)

/-- Equation (37a) simplifies to Equation (38a) in any Boolean algebra `B`. -/
theorem eq_37a_simplifies_to_38a {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    (((aᶜ ⊓ bᶜ ⊓ c) ⊔ (a ⊓ bᶜ ⊓ c) ⊔ cᶜ) ⊓ (u ⊓ vᶜ)) ⊔ (cᶜ ⊓ (u ⊓ v)) =
      symParamX b c u v := by
  let eL : BoolExpr Bool 5 :=
    .sup
      (.inf
        (.sup (.sup (.inf (.inf (.compl (.var 0)) (.compl (.var 1))) (.var 2))
          (.inf (.inf (.var 0) (.compl (.var 1))) (.var 2))) (.compl (.var 2)))
        (.inf (.var 3) (.compl (.var 4))))
      (.inf (.compl (.var 2)) (.inf (.var 3) (.var 4)))
  let eR : BoolExpr Bool 5 :=
    .inf (.var 3) (.sup (.inf (.compl (.var 1)) (.compl (.var 4))) (.compl (.var 2)))
  have hbool : ∀ A : BitString 5, eL.eval A = eR.eval A := by decide
  have h := boolAlg_eq_of_bool eL eR hbool ![a, b, c, u, v]
  simpa [eL, eR, BoolExpr.mapConst, symParamX] using h

/-- Equation (37b) simplifies to Equation (38b) in any Boolean algebra `B`. -/
theorem eq_37b_simplifies_to_38b {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    (((aᶜ ⊓ bᶜ ⊓ c) ⊔ (aᶜ ⊓ b ⊓ c) ⊔ cᶜ) ⊓ (uᶜ ⊓ v)) ⊔ (cᶜ ⊓ (u ⊓ v)) =
      symParamY a c u v := by
  let eL : BoolExpr Bool 5 :=
    .sup
      (.inf
        (.sup (.sup (.inf (.inf (.compl (.var 0)) (.compl (.var 1))) (.var 2))
          (.inf (.inf (.compl (.var 0)) (.var 1)) (.var 2))) (.compl (.var 2)))
        (.inf (.compl (.var 3)) (.var 4)))
      (.inf (.compl (.var 2)) (.inf (.var 3) (.var 4)))
  let eR : BoolExpr Bool 5 :=
    .inf (.var 4) (.sup (.inf (.compl (.var 0)) (.compl (.var 3))) (.compl (.var 2)))
  have hbool : ∀ A : BitString 5, eL.eval A = eR.eval A := by decide
  have h := boolAlg_eq_of_bool eL eR hbool ![a, b, c, u, v]
  simpa [eL, eR, BoolExpr.mapConst, symParamY] using h

/-- Equation (39): substituting `(symParamX b c u v, symParamY a c u v)` into `f(X, Y)` yields
`a ⊓ b ⊓ c` identically in any Boolean algebra `B`. -/
theorem eq_39_substitution {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    goodsteinF a b c (symParamX b c u v) (symParamY a c u v) = a ⊓ b ⊓ c := by
  let eX : BoolExpr Bool 5 :=
    .inf (.var 3) (.sup (.inf (.compl (.var 1)) (.compl (.var 4))) (.compl (.var 2)))
  let eY : BoolExpr Bool 5 :=
    .inf (.var 4) (.sup (.inf (.compl (.var 0)) (.compl (.var 3))) (.compl (.var 2)))
  let eL : BoolExpr Bool 5 :=
    .inf (.inf (.var 2) (.sup (.var 0) eX)) (.sup (.var 1) eY)
  let eR : BoolExpr Bool 5 := .inf (.inf (.var 0) (.var 1)) (.var 2)
  have hbool : ∀ A : BitString 5, eL.eval A = eR.eval A := by decide
  have h := boolAlg_eq_of_bool eL eR hbool ![a, b, c, u, v]
  simpa [eL, eR, eX, eY, BoolExpr.mapConst, goodsteinF, symParamX, symParamY] using h

/-- Equation (40): substituting `(symParamX b c u v, symParamY a c u v)` into `g(X, Y)` yields
`aᶜ ⊔ bᶜ ⊔ cᶜ` identically in any Boolean algebra `B`. -/
theorem eq_40_substitution {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    goodsteinG a b c (symParamX b c u v) (symParamY a c u v) = aᶜ ⊔ bᶜ ⊔ cᶜ := by
  rw [← compl_goodsteinF, eq_39_substitution, compl_inf, compl_inf]

/-- Completeness and reproductivity of the direct symmetric parametric solution (Eqs. 38a–38b) in
any Boolean algebra `B`: under `a ⊓ b ⊓ c = ⊥`, `(X, Y)` solves `g(X, Y) = ⊤` iff it is of the
form `(symParamX b c u v, symParamY a c u v)` (reproductively with `(u, v) = (X, Y)`). -/
theorem symParam_complete_iff {B : Type u} [BooleanAlgebra B] {a b c : B}
    (hcons : a ⊓ b ⊓ c = ⊥) (X Y : B) :
    goodsteinG a b c X Y = ⊤ ↔ ∃ u v : B, X = symParamX b c u v ∧ Y = symParamY a c u v := by
  constructor
  · intro hXY
    refine ⟨X, Y, ?_, ?_⟩
    · have hf : goodsteinF a b c X Y = ⊥ := by
        rw [← compl_eq_top, compl_goodsteinF, hXY]
      have hbc : c ⊓ X ⊓ b = ⊥ := le_bot_iff.mp <| by
        calc
          c ⊓ X ⊓ b ≤ c ⊓ (a ⊔ X) ⊓ (b ⊔ Y) :=
            inf_le_inf (inf_le_inf_left c le_sup_right) le_sup_left
          _ = ⊥ := hf
      have hcXY : c ⊓ X ⊓ Y = ⊥ := le_bot_iff.mp <| by
        calc
          c ⊓ X ⊓ Y ≤ c ⊓ (a ⊔ X) ⊓ (b ⊔ Y) :=
            inf_le_inf (inf_le_inf_left c le_sup_right) le_sup_right
          _ = ⊥ := hf
      have hle : X ≤ symParamX b c X Y := by
        unfold symParamX
        refine le_inf le_rfl ?_
        have hdisj : Disjoint (c ⊓ X) (b ⊔ Y) := by
          rw [disjoint_iff, inf_sup_left, hbc, hcXY, sup_bot_eq]
        have h1 : c ⊓ X ≤ (b ⊔ Y)ᶜ := le_compl_iff_disjoint_right.mpr hdisj
        rw [compl_sup] at h1
        calc
          X = (c ⊓ X) ⊔ (cᶜ ⊓ X) := by
                rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
          _ ≤ (bᶜ ⊓ Yᶜ) ⊔ cᶜ := sup_le_sup h1 inf_le_left
      exact le_antisymm hle inf_le_left
    · have hf : goodsteinF a b c X Y = ⊥ := by
        rw [← compl_eq_top, compl_goodsteinF, hXY]
      have hac : c ⊓ a ⊓ Y = ⊥ := le_bot_iff.mp <| by
        calc
          c ⊓ a ⊓ Y ≤ c ⊓ (a ⊔ X) ⊓ (b ⊔ Y) :=
            inf_le_inf (inf_le_inf_left c le_sup_left) le_sup_right
          _ = ⊥ := hf
      have hcXY : c ⊓ X ⊓ Y = ⊥ := le_bot_iff.mp <| by
        calc
          c ⊓ X ⊓ Y ≤ c ⊓ (a ⊔ X) ⊓ (b ⊔ Y) :=
            inf_le_inf (inf_le_inf_left c le_sup_right) le_sup_right
          _ = ⊥ := hf
      have hle : Y ≤ symParamY a c X Y := by
        unfold symParamY
        refine le_inf le_rfl ?_
        have hdisj : Disjoint (c ⊓ Y) (a ⊔ X) := by
          rw [disjoint_iff, inf_sup_left]
          have h1 : c ⊓ Y ⊓ a = ⊥ := by rw [inf_right_comm]; exact hac
          have h2 : c ⊓ Y ⊓ X = ⊥ := by rw [inf_right_comm]; exact hcXY
          rw [h1, h2, sup_bot_eq]
        have h1 : c ⊓ Y ≤ (a ⊔ X)ᶜ := le_compl_iff_disjoint_right.mpr hdisj
        rw [compl_sup] at h1
        calc
          Y = (c ⊓ Y) ⊔ (cᶜ ⊓ Y) := by
                rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
          _ ≤ (aᶜ ⊓ Xᶜ) ⊔ cᶜ := sup_le_sup h1 inf_le_left
      exact le_antisymm hle inf_le_left
  · rintro ⟨u, v, rfl, rfl⟩
    rw [eq_40_substitution, ← compl_inf, ← compl_inf, hcons, compl_bot]

/-- Formalization-note witness for Eq. (38b) middle-term typo (`b̄ c ū` vs `ā c ū`): even over
`B₁₂₈` with `a ⊓ b ⊓ c = ⊥`, `v (b̄ c ū ∨ c̄ (ū ∨ u)) ≠ v (ā ū ∨ c̄)`. -/
theorem eq_38b_middle_typo_counterexample :
    let a : B128 := CollapsedAlg.proj _ ga
    let b : B128 := CollapsedAlg.proj _ gb
    let c : B128 := CollapsedAlg.proj _ gc
    a ⊓ b ⊓ c = ⊥ ∧
      ∃ u v : B128, v ⊓ (bᶜ ⊓ c ⊓ uᶜ ⊔ cᶜ ⊓ (uᶜ ⊔ u)) ≠ symParamY a c u v := by
  refine ⟨?_, ⊥, ⊤, ?_⟩
  · rw [← CollapsedAlg.proj_inf, ← CollapsedAlg.proj_inf, CollapsedAlg.proj_eq_bot_iff,
      goodsteinG256_consistencyElem, compl_compl]
  · intro heq
    have hval := congrArg CollapsedAlg.val heq
    have hpt := congr_fun hval ![true, false, true]
    simp [symParamY, ga, gb, gc, freeGen_apply, goodsteinG256_consistencyElem] at hpt

/-! ### Section 5.2: Subsumptive & asymmetric parametric solutions (Eqs. 41–44) -/

/-- Goodstein's function in variable order `(Y, X)` matching Section 5.2 (eliminating `Y` first). -/
@[expose] def goodsteinGSwap {B : Type u} [BooleanAlgebra B] (a b c : B) (Z : Fin 2 → B) : B :=
  goodsteinG a b c (Z 1) (Z 0)

/-- `goodsteinGSwap a b c` is a Boolean function over any Boolean algebra `B`. -/
theorem goodsteinGSwap_isBooleanFunc {B : Type u} [BooleanAlgebra B] (a b c : B) :
    IsBooleanFunc (goodsteinGSwap a b c) :=
  (((isBooleanFunc_const cᶜ).sup ((isBooleanFunc_const aᶜ).inf (isBooleanFunc_var 1).compl)).sup
    ((isBooleanFunc_const bᶜ).inf (isBooleanFunc_var 0).compl))

/-- Subsumptive bounds of Equations (41a)–(41b): `0 ≤ Y ≤ c̄ ∨ ā X̄` and `0 ≤ X ≤ b̄ ∨ c̄`. -/
def goodsteinSubsumptiveBounds {B : Type u} [BooleanAlgebra B] (a b c : B) :
    SubsumptiveBounds B 2 :=
  .cons (fun _ ↦ ⊥) (fun X ↦ cᶜ ⊔ (aᶜ ⊓ (X 0)ᶜ))
    (.cons (fun _ ↦ ⊥) (fun _ ↦ bᶜ ⊔ cᶜ) .nil)

/-- Verification of Fig. 5 / Section 5.2: the compact bounds `goodsteinSubsumptiveBounds a b c`
satisfy both `ValidDoubleIneqBounds` (Eq. 24) and `ValidDontCareBounds` (Eqs. 25–26) in any
Boolean algebra `B`. -/
theorem goodsteinSubsumptiveBounds_valid {B : Type u} [BooleanAlgebra B] (a b c : B) :
    ValidDoubleIneqBounds (goodsteinGSwap a b c) (goodsteinSubsumptiveBounds a b c) ∧
    ValidDontCareBounds (goodsteinGSwap a b c) (goodsteinSubsumptiveBounds a b c) := by
  have hvalid :
      ValidDoubleIneqBounds (goodsteinGSwap a b c) (goodsteinSubsumptiveBounds a b c) := by
    unfold goodsteinSubsumptiveBounds
    rw [validDoubleIneqBounds_cons, validDoubleIneqBounds_cons, validDoubleIneqBounds_nil]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · intro Z'
      refine ⟨?_, bot_le⟩
      have h : (goodsteinG a b c (Z' 0) ⊥)ᶜ ⊓ goodsteinG a b c (Z' 0) ⊤ = ⊥ := by
        let eL : BoolExpr Bool 4 :=
          .inf (.compl (.sup (.sup (.compl (.var 2)) (.inf (.compl (.var 0)) (.compl (.var 3))))
              (.inf (.compl (.var 1)) (.compl (.const false)))))
            (.sup (.sup (.compl (.var 2)) (.inf (.compl (.var 0)) (.compl (.var 3))))
              (.inf (.compl (.var 1)) (.compl (.const true))))
        have hbool : ∀ A : BitString 4, eL.eval A = false := by decide
        have htr := boolAlg_eq_of_bool eL (.const false) hbool ![a, b, c, Z' 0]
        simpa [eL, BoolExpr.mapConst, goodsteinG] using htr
      change (goodsteinG a b c (Z' 0) ⊥)ᶜ ⊓ goodsteinG a b c (Z' 0) ⊤ ≤ ⊥
      exact h.le
    · intro Z'
      change goodsteinG a b c (Z' 0) ⊤ ≤ cᶜ ⊔ aᶜ ⊓ (Z' 0)ᶜ ∧
        cᶜ ⊔ aᶜ ⊓ (Z' 0)ᶜ ≤ (goodsteinG a b c (Z' 0) ⊥)ᶜ ⊔ goodsteinG a b c (Z' 0) ⊤
      have htop : goodsteinG a b c (Z' 0) ⊤ = cᶜ ⊔ aᶜ ⊓ (Z' 0)ᶜ := by
        simp [goodsteinG]
      rw [htop]
      exact ⟨le_rfl, le_sup_right⟩
    · intro Z'
      have hZ' : Z' = Fin.elim0 := Subsingleton.elim Z' Fin.elim0
      subst hZ'
      refine ⟨?_, bot_le⟩
      have h1 : ∀ x y : B, (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → B) 1 = y := fun _ _ ↦ rfl
      have h : (disjElimStep (goodsteinGSwap a b c) (Fin.cons ⊥ Fin.elim0))ᶜ ⊓
          disjElimStep (goodsteinGSwap a b c) (Fin.cons ⊤ Fin.elim0) = ⊥ := by
        simp only [disjElimStep_apply, goodsteinGSwap, Fin.cons_zero, h1, goodsteinG,
          compl_bot, compl_top, inf_top_eq, inf_bot_eq, sup_bot_eq]
        let eL : BoolExpr Bool 3 :=
          .inf (.compl (.sup (.sup (.compl (.var 2)) (.compl (.var 0)))
              (.sup (.sup (.compl (.var 2)) (.compl (.var 0))) (.compl (.var 1)))))
            (.sup (.compl (.var 2)) (.sup (.compl (.var 2)) (.compl (.var 1))))
        have hbool : ∀ A : BitString 3, eL.eval A = false := by decide
        have htr := boolAlg_eq_of_bool eL (.const false) hbool ![a, b, c]
        simpa [eL, BoolExpr.mapConst] using htr
      exact h.le
    · intro Z'
      have hZ' : Z' = Fin.elim0 := Subsingleton.elim Z' Fin.elim0
      subst hZ'
      have h1 : ∀ x y : B, (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → B) 1 = y := fun _ _ ↦ rfl
      have hg1 : disjElimStep (goodsteinGSwap a b c) (Fin.cons ⊤ Fin.elim0) = bᶜ ⊔ cᶜ := by
        simp only [disjElimStep_apply, goodsteinGSwap, Fin.cons_zero, h1, goodsteinG,
          compl_bot, compl_top, inf_top_eq, inf_bot_eq, sup_bot_eq]
        rw [← sup_assoc, sup_idem, sup_comm]
      rw [hg1]
      exact ⟨le_rfl, le_sup_right⟩
  exact ⟨hvalid, (validDoubleIneqBounds_iff_dontCare _ _).mp hvalid⟩

/-- Equations (41a)–(41c): complete subsumptive general solution of Goodstein's equation in any
Boolean algebra `B`. -/
theorem goodsteinSubsumptive_iff {B : Type u} [BooleanAlgebra B] {a b c : B}
    (hcons : aᶜ ⊔ bᶜ ⊔ cᶜ = ⊤) (X Y : B) :
    goodsteinG a b c X Y = ⊤ ↔ Y ≤ cᶜ ⊔ (aᶜ ⊓ Xᶜ) ∧ X ≤ bᶜ ⊔ cᶜ := by
  have htot : totalEliminant (goodsteinGSwap a b c) = ⊤ := by
    rw [totalEliminant_eq_sup]
    apply le_antisymm le_top
    have h00 : goodsteinGSwap a b c (ofBitString (fun _ : Fin 2 ↦ false)) = aᶜ ⊔ bᶜ ⊔ cᶜ := by
      simpa [goodsteinGSwap] using (goodsteinG_discriminants a b c).1
    rw [← hcons, ← h00]
    exact Finset.le_sup (f := fun A : BitString 2 ↦ goodsteinGSwap a b c (ofBitString A))
      (Finset.mem_univ (fun _ ↦ false))
  have hiff := eq_top_iff_satisfiesBounds (goodsteinGSwap_isBooleanFunc a b c)
    (goodsteinSubsumptiveBounds_valid a b c).1 htot ![Y, X]
  unfold goodsteinSubsumptiveBounds at hiff
  rw [satisfiesBounds_cons, satisfiesBounds_cons, satisfiesBounds_nil] at hiff
  simpa [goodsteinGSwap] using hiff

/-- First asymmetric parametric solution for `X` (Eq. 42a): `X = u (b̄ ∨ c̄)`. -/
@[expose] def asymParam1X {B : Type u} [BooleanAlgebra B] (b c u : B) : B :=
  u ⊓ (bᶜ ⊔ cᶜ)

/-- First asymmetric parametric solution for `Y` (Eq. 42b): `Y = v (c̄ ∨ ā ū ∨ ā b)`. -/
@[expose] def asymParam1Y {B : Type u} [BooleanAlgebra B] (a b c u v : B) : B :=
  v ⊓ (cᶜ ⊔ (aᶜ ⊓ uᶜ) ⊔ (aᶜ ⊓ b))

/-- Equation (42b): `v (c̄ ∨ ā X̄)` simplifies to `v (c̄ ∨ ā ū ∨ ā b)` for `X = u (b̄ ∨ c̄)`. -/
theorem eq_42b_algebra {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    v ⊓ (cᶜ ⊔ (aᶜ ⊓ (asymParam1X b c u)ᶜ)) = asymParam1Y a b c u v := by
  let eL : BoolExpr Bool 5 :=
    .inf (.var 4) (.sup (.compl (.var 2))
      (.inf (.compl (.var 0)) (.compl (.inf (.var 3) (.sup (.compl (.var 1)) (.compl (.var 2)))))))
  let eR : BoolExpr Bool 5 :=
    .inf (.var 4) (.sup (.sup (.compl (.var 2)) (.inf (.compl (.var 0)) (.compl (.var 3))))
      (.inf (.compl (.var 0)) (.var 1)))
  have hbool : ∀ A : BitString 5, eL.eval A = eR.eval A := by decide
  have h := boolAlg_eq_of_bool eL eR hbool ![a, b, c, u, v]
  simpa [eL, eR, BoolExpr.mapConst, asymParam1X, asymParam1Y] using h

/-- Equation (43): substituting `(asymParam1X, asymParam1Y)` into `f(X, Y)` yields `a ⊓ b ⊓ c`
identically in any Boolean algebra `B`. -/
theorem eq_43_substitution {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    goodsteinF a b c (asymParam1X b c u) (asymParam1Y a b c u v) = a ⊓ b ⊓ c := by
  let eX : BoolExpr Bool 5 := .inf (.var 3) (.sup (.compl (.var 1)) (.compl (.var 2)))
  let eY : BoolExpr Bool 5 :=
    .inf (.var 4) (.sup (.sup (.compl (.var 2)) (.inf (.compl (.var 0)) (.compl (.var 3))))
      (.inf (.compl (.var 0)) (.var 1)))
  let eL : BoolExpr Bool 5 := .inf (.inf (.var 2) (.sup (.var 0) eX)) (.sup (.var 1) eY)
  let eR : BoolExpr Bool 5 := .inf (.inf (.var 0) (.var 1)) (.var 2)
  have hbool : ∀ A : BitString 5, eL.eval A = eR.eval A := by decide
  have h := boolAlg_eq_of_bool eL eR hbool ![a, b, c, u, v]
  simpa [eL, eR, eX, eY, BoolExpr.mapConst, goodsteinF, asymParam1X, asymParam1Y] using h

/-- Completeness and reproductivity of the first asymmetric parametric solution (Eqs. 42a–42b). -/
theorem asymParam1_complete_iff {B : Type u} [BooleanAlgebra B] {a b c : B}
    (hcons : a ⊓ b ⊓ c = ⊥) (X Y : B) :
    goodsteinG a b c X Y = ⊤ ↔ ∃ u v : B, X = asymParam1X b c u ∧ Y = asymParam1Y a b c u v := by
  have hcons' : aᶜ ⊔ bᶜ ⊔ cᶜ = ⊤ := by
    rw [← compl_inf, ← compl_inf, hcons, compl_bot]
  rw [goodsteinSubsumptive_iff hcons' X Y]
  constructor
  · rintro ⟨hY, hX⟩
    refine ⟨X, Y, ?_, ?_⟩
    · exact (inf_eq_left.mpr hX).symm
    · rw [← eq_42b_algebra]
      unfold asymParam1X
      rw [inf_eq_left.mpr hX, inf_eq_left.mpr hY]
  · rintro ⟨u, v, rfl, rfl⟩
    have hg : goodsteinG a b c (asymParam1X b c u) (asymParam1Y a b c u v) = ⊤ := by
      rw [← compl_goodsteinF, eq_43_substitution, hcons, compl_bot]
    exact (goodsteinSubsumptive_iff hcons' _ _).mp hg

/-- Second asymmetric parametric solution for `Y` (Eq. 44a): `Y = v (ā ∨ c̄)`. -/
@[expose] def asymParam2Y {B : Type u} [BooleanAlgebra B] (a c v : B) : B :=
  v ⊓ (aᶜ ⊔ cᶜ)

/-- Second asymmetric parametric solution for `X` (Eq. 44b repaired):
`X = u (c̄ ∨ b̄ v̄ ∨ a b̄)`. -/
@[expose] def asymParam2X {B : Type u} [BooleanAlgebra B] (a b c u v : B) : B :=
  u ⊓ (cᶜ ⊔ (bᶜ ⊓ vᶜ) ⊔ (a ⊓ bᶜ))

/-- Equation (44b): `u (c̄ ∨ b̄ Ȳ)` simplifies to `u (c̄ ∨ b̄ v̄ ∨ a b̄)` for `Y = v (ā ∨ c̄)`. -/
theorem eq_44b_algebra {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    u ⊓ (cᶜ ⊔ (bᶜ ⊓ (asymParam2Y a c v)ᶜ)) = asymParam2X a b c u v := by
  let eL : BoolExpr Bool 5 :=
    .inf (.var 3) (.sup (.compl (.var 2))
      (.inf (.compl (.var 1)) (.compl (.inf (.var 4) (.sup (.compl (.var 0)) (.compl (.var 2)))))))
  let eR : BoolExpr Bool 5 :=
    .inf (.var 3) (.sup (.sup (.compl (.var 2)) (.inf (.compl (.var 1)) (.compl (.var 4))))
      (.inf (.var 0) (.compl (.var 1))))
  have hbool : ∀ A : BitString 5, eL.eval A = eR.eval A := by decide
  have h := boolAlg_eq_of_bool eL eR hbool ![a, b, c, u, v]
  simpa [eL, eR, BoolExpr.mapConst, asymParam2Y, asymParam2X] using h

/-- Substituting `(asymParam2X, asymParam2Y)` (Eqs. 44a–44b) into `f(X, Y)` yields `a ⊓ b ⊓ c`
identically in any Boolean algebra `B`. -/
theorem eq_44_substitution {B : Type u} [BooleanAlgebra B] (a b c u v : B) :
    goodsteinF a b c (asymParam2X a b c u v) (asymParam2Y a c v) = a ⊓ b ⊓ c := by
  have h := eq_43_substitution b a c v u
  have hsym : goodsteinF b a c (asymParam1X a c v) (asymParam1Y b a c v u) =
      goodsteinF a b c (asymParam2X a b c u v) (asymParam2Y a c v) := by
    simp only [goodsteinF, asymParam1X, asymParam1Y, asymParam2X, asymParam2Y]
    rw [inf_right_comm c (b ⊔ _) (a ⊔ _)]
    congr 2
    rw [inf_comm bᶜ a]
  rw [← hsym, h, inf_comm b a]

/-- Completeness and reproductivity of the second asymmetric parametric solution (Eqs. 44a–44b). -/
theorem asymParam2_complete_iff {B : Type u} [BooleanAlgebra B] {a b c : B}
    (hcons : a ⊓ b ⊓ c = ⊥) (X Y : B) :
    goodsteinG a b c X Y = ⊤ ↔ ∃ u v : B, X = asymParam2X a b c u v ∧ Y = asymParam2Y a c v := by
  have hcons' : b ⊓ a ⊓ c = ⊥ := by rwa [inf_comm b a]
  have hsym : goodsteinG a b c X Y = goodsteinG b a c Y X := by
    simp only [goodsteinG]
    rw [sup_assoc, sup_comm (aᶜ ⊓ Xᶜ), ← sup_assoc]
  rw [hsym, asymParam1_complete_iff hcons' Y X]
  constructor
  · rintro ⟨v, u, hY, hX⟩
    refine ⟨u, v, ?_, hY⟩
    simpa only [asymParam1Y, asymParam2X, inf_comm bᶜ a] using hX
  · rintro ⟨u, v, hX, hY⟩
    refine ⟨v, u, hY, ?_⟩
    simpa only [asymParam1Y, asymParam2X, inf_comm bᶜ a] using hX

/-- Formalization-note witness for Eq. (44b) trailing copy-paste typo (`= v (c̄ ∨ ā ū ∨ ā b)`):
even over `B₁₂₈` with `a ⊓ b ⊓ c = ⊥`, `asymParam2X a b c u v ≠ asymParam1Y a b c u v`. -/
theorem eq_44b_trailing_typo_counterexample :
    let a : B128 := CollapsedAlg.proj _ ga
    let b : B128 := CollapsedAlg.proj _ gb
    let c : B128 := CollapsedAlg.proj _ gc
    a ⊓ b ⊓ c = ⊥ ∧
      ∃ u v : B128, asymParam2X a b c u v ≠ asymParam1Y a b c u v := by
  refine ⟨?_, ⊤, ⊥, ?_⟩
  · rw [← CollapsedAlg.proj_inf, ← CollapsedAlg.proj_inf, CollapsedAlg.proj_eq_bot_iff,
      goodsteinG256_consistencyElem, compl_compl]
  · intro heq
    have hval := congrArg CollapsedAlg.val heq
    have hpt := congr_fun hval ![false, false, false]
    simp [asymParam2X, asymParam1Y, ga, gb, gc, freeGen_apply,
      goodsteinG256_consistencyElem] at hpt

/-! ### Section 5.3: 12-binary-parameter permutative-additive solution and Eqs. 45–46 -/

private def binaryParamCell (p : BitString 12) (c : BitString 3) : BitString 2 :=
  match c 0, c 1, c 2 with
  | false, false, false => ![p 0, p 1]
  | false, false, true => ![!(p 2) && !(p 3), p 3]
  | false, true, false => ![p 4, p 5]
  | false, true, true => ![false, p 6]
  | true, false, false => ![p 7, p 8]
  | true, false, true => ![p 9, false]
  | true, true, false => ![p 10, p 11]
  | true, true, true => ![false, false]

/-- Explicit 12-binary-parameter permutative-additive formula over `B₁₂₈` implementing Fig. 6 and
Fig. 7 (Section 5.3). -/
def goodsteinBinaryParam (p : BitString 12) : Fin 2 → B128 :=
  fun u ↦ CollapsedAlg.proj (consistencyElem goodsteinG256)
    (fun c : BitString 3 ↦ binaryParamCell p c u)

/-- Soundness of the 12-binary-parameter permutative-additive formula (Figs. 6–7): every one of
the `2¹² = 4096` binary parameter assignments produces a particular solution over `B₁₂₈`. -/
theorem goodsteinBinaryParam_sound (p : BitString 12) :
    CollapsedAlg.collapseFunc (consistencyElem goodsteinG256) goodsteinG256
      (goodsteinBinaryParam p) = ⊤ := by
  unfold goodsteinBinaryParam
  rw [CollapsedAlg.collapseFunc_proj _ goodsteinG256_isBooleanFunc,
    CollapsedAlg.proj_eq_top_iff, goodsteinG256_consistencyElem]
  intro c
  change (!(c 0 && c 1 && c 2)) ≤ goodsteinG256 (fun u c' ↦ binaryParamCell p c' u) c
  simp only [goodsteinG256, goodsteinGVec, goodsteinG, ga, gb, gc, freeGen_apply, Pi.sup_apply,
    Pi.inf_apply, Pi.compl_apply, binaryParamCell]
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
    cases hp2 : p 2 <;> cases hp3 : p 3 <;> simp

/-- Completeness (surjectivity) of the 12-binary-parameter permutative-additive formula (Figs. 6–7):
every one of the `3072` particular solutions of Goodstein's equation over `B₁₂₈` is realized by
some `p ∈ {0, 1}¹²`. -/
theorem goodsteinBinaryParam_surjective (Z : Fin 2 → B128)
    (hZ : CollapsedAlg.collapseFunc (consistencyElem goodsteinG256) goodsteinG256 Z = ⊤) :
    ∃ p : BitString 12, goodsteinBinaryParam p = Z := by
  let x : BitString 3 → Bool := fun c ↦ (Z 0).val c
  let y : BitString 3 → Bool := fun c ↦ (Z 1).val c
  have hcell : ∀ c : BitString 3, !(c 0 && c 1 && c 2) = true →
      goodsteinCell c ![x c, y c] = true := by
    intro c hc
    have hproj : CollapsedAlg.proj (consistencyElem goodsteinG256)
        (goodsteinG256 (fun u ↦ (Z u).val)) = ⊤ := by
      have h1 : (fun u ↦ CollapsedAlg.proj (consistencyElem goodsteinG256) (Z u).val) = Z := by
        ext u
        simp
      rw [← CollapsedAlg.collapseFunc_proj _ goodsteinG256_isBooleanFunc, h1, hZ]
    have hle : consistencyElem goodsteinG256 ≤ goodsteinG256 (fun u ↦ (Z u).val) :=
      CollapsedAlg.proj_eq_top_iff.mp hproj
    have hle' : (ga ⊓ gb ⊓ gc)ᶜ ≤ goodsteinG256 (fun u ↦ (Z u).val) :=
      goodsteinG256_consistencyElem.symm.le.trans hle
    have hpt := hle' c
    have hlhs : (ga ⊓ gb ⊓ gc)ᶜ c = true := hc
    rw [hlhs] at hpt
    have hval : goodsteinG256 (fun u ↦ (Z u).val) c = true := top_le_iff.mp hpt
    simpa [goodsteinG256, goodsteinGVec, goodsteinG, goodsteinCell, ga, gb, gc,
      freeGen_apply, x, y]
      using hval
  let c000 : BitString 3 := ![false, false, false]
  let c001 : BitString 3 := ![false, false, true]
  let c010 : BitString 3 := ![false, true, false]
  let c011 : BitString 3 := ![false, true, true]
  let c100 : BitString 3 := ![true, false, false]
  let c101 : BitString 3 := ![true, false, true]
  let c110 : BitString 3 := ![true, true, false]
  let p : BitString 12 := ![
    x c000, y c000,
    !(x c001), y c001,
    x c010, y c010,
    y c011,
    x c100, y c100,
    x c101,
    x c110, y c110
  ]
  refine ⟨p, ?_⟩
  ext u c
  have hbound : (Z u).val c ≤ (ga ⊓ gb ⊓ gc)ᶜ c :=
    ((Z u).le_bound.trans goodsteinG256_consistencyElem.le) c
  have hcons_c001 : goodsteinCell c001 ![x c001, y c001] = true := hcell c001 (by decide)
  have hcons_c011 : goodsteinCell c011 ![x c011, y c011] = true := hcell c011 (by decide)
  have hcons_c101 : goodsteinCell c101 ![x c101, y c101] = true := hcell c101 (by decide)
  have h001_not_both : !(x c001 && y c001) = true := by
    simpa [goodsteinCell, c001] using hcons_c001
  have h011_x : x c011 = false := by
    simpa [goodsteinCell, c011] using hcons_c011
  have h101_y : y c101 = false := by
    simpa [goodsteinCell, c101] using hcons_c101
  unfold goodsteinBinaryParam
  rw [CollapsedAlg.val_proj]
  change (binaryParamCell p c u && (consistencyElem goodsteinG256) c) = (Z u).val c
  have hc_eq : (consistencyElem goodsteinG256) c = (ga ⊓ gb ⊓ gc)ᶜ c :=
    congr_fun goodsteinG256_consistencyElem c
  rw [hc_eq]
  have hcf : c = ![c 0, c 1, c 2] := by
    ext i
    fin_cases i <;> rfl
  fin_cases u <;> cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2
  · have hc : c = c000 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, x, ga, gb, gc, freeGen_apply]
  · have hc : c = c001 := by rw [hcf, h0, h1, h2]
    subst hc
    change (binaryParamCell p c001 0 && (ga ⊓ gb ⊓ gc)ᶜ c001) = x c001
    have hstep : (binaryParamCell p c001 0 && (ga ⊓ gb ⊓ gc)ᶜ c001) = (x c001 && !y c001) := by
      simp [binaryParamCell, h0, h1, h2, p, ga, gb, gc, freeGen_apply]
    rw [hstep]
    cases hx : x c001 <;> cases hy : y c001 <;> simp [hx, hy] at h001_not_both ⊢
  · have hc : c = c010 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, x, ga, gb, gc, freeGen_apply]
  · have hc : c = c011 := by rw [hcf, h0, h1, h2]
    subst hc
    have h011_x' : (Z 0).val c011 = false := h011_x
    simp [binaryParamCell, h0, h1, h2, p, ga, gb, gc, freeGen_apply, h011_x']
  · have hc : c = c100 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, x, ga, gb, gc, freeGen_apply]
  · have hc : c = c101 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, x, ga, gb, gc, freeGen_apply]
  · have hc : c = c110 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, x, ga, gb, gc, freeGen_apply]
  · have hc : c = ![true, true, true] := by rw [hcf, h0, h1, h2]
    subst hc
    simp only [ga, gb, gc, freeGen_apply, Pi.compl_apply, Pi.inf_apply] at hbound ⊢
    exact (le_bot_iff.mp (by simpa using hbound)).symm
  · have hc : c = c000 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, y, ga, gb, gc, freeGen_apply]
  · have hc : c = c001 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, y, ga, gb, gc, freeGen_apply]
  · have hc : c = c010 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, y, ga, gb, gc, freeGen_apply]
  · have hc : c = c011 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, y, ga, gb, gc, freeGen_apply]
  · have hc : c = c100 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, y, ga, gb, gc, freeGen_apply]
  · have hc : c = c101 := by rw [hcf, h0, h1, h2]
    subst hc
    have h101_y' : (Z 1).val c101 = false := h101_y
    simp [binaryParamCell, h0, h1, h2, p, ga, gb, gc, freeGen_apply, h101_y']
  · have hc : c = c110 := by rw [hcf, h0, h1, h2]
    subst hc
    simp [binaryParamCell, h0, h1, h2, p, y, ga, gb, gc, freeGen_apply]
  · have hc : c = ![true, true, true] := by rw [hcf, h0, h1, h2]
    subst hc
    simp only [ga, gb, gc, freeGen_apply, Pi.compl_apply, Pi.inf_apply] at hbound ⊢
    exact (le_bot_iff.mp (by simpa using hbound)).symm

/-- Equation (45): the particular solution `(X, Y) = (0, 0)` reduces `f(X, Y)` to `a ⊓ b ⊓ c` and
`g(X, Y)` to `aᶜ ⊔ bᶜ ⊔ cᶜ` in any Boolean algebra `B`. -/
theorem eq_45_particular_solution {B : Type u} [BooleanAlgebra B] (a b c : B) :
    goodsteinF a b c ⊥ ⊥ = a ⊓ b ⊓ c ∧ goodsteinG a b c ⊥ ⊥ = aᶜ ⊔ bᶜ ⊔ cᶜ := by
  refine ⟨?_, (goodsteinG_discriminants a b c).1⟩
  simp only [goodsteinF, sup_bot_eq]
  ac_rfl

/-- Equation (46): the particular solution `(X, Y) = (a, aᶜ)` arises from the atomic disjunction
of Eq. (46) and reduces `f(X, Y)` to `a ⊓ b ⊓ c` and `g(X, Y)` to `aᶜ ⊔ bᶜ ⊔ cᶜ` in any Boolean
algebra `B`. -/
theorem eq_46_particular_solution {B : Type u} [BooleanAlgebra B] (a b c : B) :
    ((a ⊓ bᶜ ⊓ cᶜ) ⊔ (a ⊓ bᶜ ⊓ c) ⊔ (a ⊓ b ⊓ cᶜ) ⊔ (a ⊓ b ⊓ c) = a) ∧
    ((aᶜ ⊓ bᶜ ⊓ cᶜ) ⊔ (aᶜ ⊓ bᶜ ⊓ c) ⊔ (aᶜ ⊓ b ⊓ cᶜ) ⊔ (aᶜ ⊓ b ⊓ c) = aᶜ) ∧
    goodsteinF a b c a aᶜ = a ⊓ b ⊓ c ∧
    goodsteinG a b c a aᶜ = aᶜ ⊔ bᶜ ⊔ cᶜ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let eL : BoolExpr Bool 3 :=
      .sup (.sup (.sup (.inf (.inf (.var 0) (.compl (.var 1))) (.compl (.var 2)))
        (.inf (.inf (.var 0) (.compl (.var 1))) (.var 2)))
        (.inf (.inf (.var 0) (.var 1)) (.compl (.var 2))))
        (.inf (.inf (.var 0) (.var 1)) (.var 2))
    have hbool : ∀ A : BitString 3, eL.eval A = (BoolExpr.var 0).eval A := by decide
    simpa [eL, BoolExpr.mapConst] using boolAlg_eq_of_bool eL (.var 0) hbool ![a, b, c]
  · let eL : BoolExpr Bool 3 :=
      .sup (.sup (.sup (.inf (.inf (.compl (.var 0)) (.compl (.var 1))) (.compl (.var 2)))
        (.inf (.inf (.compl (.var 0)) (.compl (.var 1))) (.var 2)))
        (.inf (.inf (.compl (.var 0)) (.var 1)) (.compl (.var 2))))
        (.inf (.inf (.compl (.var 0)) (.var 1)) (.var 2))
    have hbool : ∀ A : BitString 3, eL.eval A = (BoolExpr.compl (.var 0)).eval A := by decide
    simpa [eL, BoolExpr.mapConst] using boolAlg_eq_of_bool eL (.compl (.var 0)) hbool ![a, b, c]
  · let eL : BoolExpr Bool 3 :=
      .inf (.inf (.var 2) (.sup (.var 0) (.var 0))) (.sup (.var 1) (.compl (.var 0)))
    let eR : BoolExpr Bool 3 := .inf (.inf (.var 0) (.var 1)) (.var 2)
    have hbool : ∀ A : BitString 3, eL.eval A = eR.eval A := by decide
    simpa [eL, eR, BoolExpr.mapConst, goodsteinF] using boolAlg_eq_of_bool eL eR hbool ![a, b, c]
  · rw [← compl_goodsteinF]
    let eL : BoolExpr Bool 3 :=
      .inf (.inf (.var 2) (.sup (.var 0) (.var 0))) (.sup (.var 1) (.compl (.var 0)))
    let eR : BoolExpr Bool 3 := .inf (.inf (.var 0) (.var 1)) (.var 2)
    have hbool : ∀ A : BitString 3, eL.eval A = eR.eval A := by decide
    have hf : goodsteinF a b c a aᶜ = a ⊓ b ⊓ c := by
      simpa [eL, eR, BoolExpr.mapConst, goodsteinF] using boolAlg_eq_of_bool eL eR hbool ![a, b, c]
    rw [hf, compl_inf, compl_inf]

/-! ### Unconditional non-degenerate joint-hypothesis witness on `B₁₂₈` -/

/-- Unconditional non-degenerate intended-domain witness: on the 128-element non-free big Boolean
algebra `B₁₂₈`, the projected Goodstein equation satisfies `IsBooleanFunc`, consistency,
`ValidDoubleIneqBounds`, `ValidDontCareBounds`, has distinct particular solutions
`(⊥, ⊥) ≠ (a, aᶜ)`, exact cardinality `3072`, `E' = 2` shared parameters, and `E = 12`
independent binary parameters. -/
theorem nonvacuity_big_boolean_equation :
    let a : B128 := CollapsedAlg.proj _ ga
    let b : B128 := CollapsedAlg.proj _ gb
    let c : B128 := CollapsedAlg.proj _ gc
    Fintype.card B128 = 128 ∧
    a ≠ b ∧
    a ⊓ b ⊓ c = ⊥ ∧
    IsBooleanFunc (goodsteinGSwap a b c) ∧
    totalEliminant (goodsteinGSwap a b c) = ⊤ ∧
    ValidDoubleIneqBounds (goodsteinGSwap a b c) (goodsteinSubsumptiveBounds a b c) ∧
    ValidDontCareBounds (goodsteinGSwap a b c) (goodsteinSubsumptiveBounds a b c) ∧
    goodsteinG a b c ⊥ ⊥ = ⊤ ∧
    goodsteinG a b c a aᶜ = ⊤ ∧
    (⊥ : B128) ≠ a ∧
    sharedParamCount goodsteinG256 = 2 ∧
    indepParamCount goodsteinG256 = 12 := by
  dsimp only
  have hcons : CollapsedAlg.proj (consistencyElem goodsteinG256) ga ⊓
      CollapsedAlg.proj (consistencyElem goodsteinG256) gb ⊓
      CollapsedAlg.proj (consistencyElem goodsteinG256) gc = ⊥ := by
    rw [← CollapsedAlg.proj_inf, ← CollapsedAlg.proj_inf, CollapsedAlg.proj_eq_bot_iff,
      goodsteinG256_consistencyElem, compl_compl]
  have hcons' : (CollapsedAlg.proj (consistencyElem goodsteinG256) ga)ᶜ ⊔
      (CollapsedAlg.proj (consistencyElem goodsteinG256) gb)ᶜ ⊔
      (CollapsedAlg.proj (consistencyElem goodsteinG256) gc)ᶜ = ⊤ := by
    rw [← compl_inf, ← compl_inf, hcons, compl_bot]
  have hab : CollapsedAlg.proj (consistencyElem goodsteinG256) ga ≠
      CollapsedAlg.proj (consistencyElem goodsteinG256) gb := by
    intro h
    have hpt := congr_fun (congrArg CollapsedAlg.val h) ![true, false, false]
    simp [ga, gb, gc, freeGen_apply, goodsteinG256_consistencyElem] at hpt
  have h0a : (⊥ : B128) ≠ CollapsedAlg.proj (consistencyElem goodsteinG256) ga := by
    intro h
    have hpt := congr_fun (congrArg CollapsedAlg.val h) ![true, false, false]
    simp [ga, gb, gc, freeGen_apply, goodsteinG256_consistencyElem] at hpt
  have htot : totalEliminant (goodsteinGSwap
      (CollapsedAlg.proj (consistencyElem goodsteinG256) ga)
      (CollapsedAlg.proj (consistencyElem goodsteinG256) gb)
      (CollapsedAlg.proj (consistencyElem goodsteinG256) gc)) = ⊤ := by
    rw [totalEliminant_eq_sup]
    apply le_antisymm le_top
    have h00 : goodsteinGSwap
        (CollapsedAlg.proj (consistencyElem goodsteinG256) ga)
        (CollapsedAlg.proj (consistencyElem goodsteinG256) gb)
        (CollapsedAlg.proj (consistencyElem goodsteinG256) gc)
        (ofBitString (fun _ : Fin 2 ↦ false)) = ⊤ := by
      simpa [goodsteinGSwap, hcons'] using (goodsteinG_discriminants
        (CollapsedAlg.proj (consistencyElem goodsteinG256) ga)
        (CollapsedAlg.proj (consistencyElem goodsteinG256) gb)
        (CollapsedAlg.proj (consistencyElem goodsteinG256) gc)).1
    rw [← h00]
    exact Finset.le_sup (f := fun A : BitString 2 ↦ goodsteinGSwap _ _ _ (ofBitString A))
      (Finset.mem_univ (fun _ ↦ false))
  exact ⟨card_B128, hab, hcons,
    goodsteinGSwap_isBooleanFunc _ _ _,
    htot,
    (goodsteinSubsumptiveBounds_valid _ _ _).1,
    (goodsteinSubsumptiveBounds_valid _ _ _).2,
    by rw [(eq_45_particular_solution _ _ _).2, hcons'],
    by rw [(eq_46_particular_solution _ _ _).2.2.2, hcons'],
    h0a,
    goodsteinG256_sharedParamCount,
    goodsteinG256_indepParamCount⟩

end Papers.arxiv_2302_09118
