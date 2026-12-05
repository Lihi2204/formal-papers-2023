module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ReverseMathematics.ArithTypeModel
public import Papers.arxiv_2303_05355.UniformContinuityModuli

import Mathlib.Tactic.Ring
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Counterexample to Unguarded Theorem 7.3 on the Arithmetical Combinator Model

This module formalizes the genuine-model counterexample to the literal unguarded statement of
Theorem 7.3 (`\label{7C1}`, `main.tex` lines 1562–1566) of Jeffry L. Hirst and Carl Mummert,
*Banach's theorem in higher order reverse mathematics* (`main.tex`,
`arXiv:2303.05355v1`), over Kohlenbach's base system $\mathsf{RCA}_0^\omega$:

- In Theorem 7.3, the authors state that Kleene's $(\exists^2)$ is equivalent over
  $\mathsf{RCA}_0^\omega$ to the existence on every compact coded complete separable metric space
  $X$ of a parameter-free functional $B'_X(f, g)$ mapping "each pair of injections from $X$ to $X$"
  to a Banach bijection, inadvertently omitting the hypothesis that $f$ and $g$ are continuous (used
  explicitly on lines 1569–1572 when applying Lemma 7.2 to obtain $M(f)$ and $M(g)$).
- Because $\mathsf{RCA}_0^\omega$ restricts primitive recursion to base output type $0$ (`natRec0`),
  the arithmetical combinator model `TypeStructure.arith` models $\mathsf{ACA}_0^\omega$ (and hence
  $\mathsf{RCA}_0^\omega + (\exists^2)$) with second-order part consisting strictly of the
  arithmetical sets (`not_omegaJump_mem_arith_omegaModel`), while containing discontinuous
  injections $f, g : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ defined via `exists2`.
- Using an internal Turing-jump operator (`exists_arith_jumpOp`) and unique finite-depth iterated
  jump tables (`exists_arith_jumpTable`), `exists_arith_cantor_inj_without_banachBij` constructs two
  injections $f, g : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ in `TypeStructure.arith` such that any
  Banach bijection $H$ for $(f, g)$ computes $\emptyset^{(\omega)}$, refuting
  `ModelsUnguardedBanachCompact` on $2^{\mathbb{N}}$ (`not_unguarded_thm73`).

## Main declarations

- `IsUnguardedBanachCompactFunctional`, `ModelsUnguardedBanachCompact`: literal unguarded
  formulation of Theorem 7.3 (`main.tex` lines 1562–1566).
- `exists_arith_cantor_inj_without_banachBij`: existence in `TypeStructure.arith` of two injections
  $f, g : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ without any Banach bijection in `TypeStructure.arith`.
- `not_modelsUnguardedBanachCompact_arith_cantor`, `not_unguarded_thm73`: `0`-`sorry` disproof of
  the literal unguarded statement of Theorem 7.3 under standard Lean axioms, paired with explicit
  non-vacuity of all hypotheses on `TypeStructure.arith`.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 7, lines 1562–1575):
  literal unguarded statement of `Theorem \ref{7C1}` (repaired in
  `Papers.arxiv_2303_05355.UniformContinuityModuli`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Computability SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open PaperLib PaperLib.TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 compile_lam3 eval_lam eval_app eval_val
  eval_here eval_v1 eval_v2 eval_v3 v1 v2 v3)
open Encodable Denumerable TauCeti.Oracle.Single

section Helpers

private theorem compile_lam4 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ τ : SimpleType} (t : CombTerm M [σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃) :
    M.app (M.app (M.app (M.app ((((t.lam hC).lam hC).lam hC).lam hC).compile a) b) c) d =
      t.eval (d, c, b, a, PUnit.unit) := by
  rw [compile_lam3, eval_lam]

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (one_le_of_ne_zero (ne_of_gt hpos))) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (one_le_of_ne_zero hne)

private theorem app_base_b {M : TypeStructure} (f : M.carrier (.base ⇒ .base))
    (x : M.carrier .base) : M.app f x = M.ofNat (M.evalNat1 f (M.toNat x)) := by
  rw [M.evalNat1_def, M.ofNat_toNat, M.ofNat_toNat]

private theorem bool_app_eq_ite {M : TypeStructure} (x : M.carrier .base) (P : Prop) [Decidable P]
    (hle : M.toNat x ≤ 1) (h1 : M.toNat x = 1 ↔ P) : x = M.ofNat (if P then 1 else 0) :=
  ofNat_toNat_eq _ _ <| by
    split_ifs with h <;> [exact h1.mpr h; exact eq_zero_of_le_one_of_ne_one hle (mt h1.mp h)]

private theorem app_opLeInd_b {M : TypeStructure} (hA : M.HasArithOps) (x y : M.carrier .base)
    [Decidable (M.toNat x ≤ M.toNat y)] :
    M.app (M.app (opLeInd hA) x) y = M.ofNat (if M.toNat x ≤ M.toNat y then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _) (eval_opLeInd_eq_one_iff hA _ _)

private theorem app_opNot01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.carrier .base) [Decidable (M.toNat x = 0)] :
    M.app (opNot01 hC hA) x = M.ofNat (if M.toNat x = 0 then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact bool_app_eq_ite _ _ (evalNat1_opNot01_le hC hA _) (evalNat1_opNot01_eq_one_iff hC hA _)

private theorem app_opIte01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

private theorem add_two_add_ne_zero {M₀ : Type*} [ExpArith M₀] (p x : M₀) : p + 2 + x ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le ExpArith.two_pos le_add_self) le_self_add)

private theorem not_add_two_add_le {M₀ : Type*} [ExpArith M₀] (p x : M₀) : ¬ (p + 2 + x ≤ p) :=
  not_le_of_gt <| lt_of_lt_of_le
    (by rw [show p + 2 = (p + 1) + 1 by ring]
        exact lt_trans (ExpArith.lt_add_one p) (ExpArith.lt_add_one (p + 1)))
    le_self_add

private theorem add_two_add_ne_succ {M₀ : Type*} [ExpArith M₀] (p x : M₀) :
    p + 2 + x ≠ p + 1 :=
  ne_of_gt <| lt_of_lt_of_le
    (by rw [show p + 2 = (p + 1) + 1 by ring]; exact ExpArith.lt_add_one (p + 1))
    le_self_add

end Helpers

/-! ### 1. Unguarded Formulation and `TypeStructure.arith` Counterexample -/

/-- Literal unguarded formulation of Theorem 7.3 (`main.tex` lines 1562–1566), asserting that
$B'_X$ maps *every* pair of injections $f, g : X \to X$ (without requiring continuity) to a Banach
bijection. -/
def IsUnguardedBanachCompactFunctional {M : TypeStructure} (X : CodedCSMS M)
    (B' : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
    X.IsInj X f → X.IsInj X g →
      X.IsBij X (M.app (M.app B' f) g) ∧
      ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x →
        X.PointEq (M.app (M.app (M.app B' f) g) x) (M.app f x) ∨
          X.PointEq (M.app g (M.app (M.app (M.app B' f) g) x)) x

/-- Existence of an unguarded parameter-free Banach functional on $X$. -/
def ModelsUnguardedBanachCompact {M : TypeStructure} (X : CodedCSMS M) : Prop :=
  ∃ B', IsUnguardedBanachCompactFunctional X B'

section ArithCounterexample

private abbrev ANat : Type := arith.natCarrier

private def ofN (n : ℕ) : ANat := n
private def toN (x : ANat) : ℕ := x

private theorem toN_ofN (n : ℕ) : toN (ofN n) = n := rfl
private theorem ofN_toN (x : ANat) : ofN (toN x) = x := rfl
private theorem toN_inj {x y : ANat} (h : toN x = toN y) : x = y := h

private def aPair (a b : ANat) : ANat := ofN (Nat.pair (toN a) (toN b))
private def aUnpair1 (p : ANat) : ANat := ofN (toN p).unpair.1
private def aUnpair2 (p : ANat) : ANat := ofN (toN p).unpair.2

private theorem aUnpair1_aPair (a b : ANat) : aUnpair1 (aPair a b) = a :=
  congrArg ofN (congrArg Prod.fst (Nat.unpair_pair (toN a) (toN b)))

private theorem aUnpair2_aPair (a b : ANat) : aUnpair2 (aPair a b) = b :=
  congrArg ofN (congrArg Prod.snd (Nat.unpair_pair (toN a) (toN b)))

private theorem aPair_aUnpair (p : ANat) : aPair (aUnpair1 p) (aUnpair2 p) = p :=
  congrArg ofN (Nat.pair_unpair (toN p))

private theorem primrec_unpair1 : Primrec fun n : ℕ ↦ n.unpair.1 :=
  Primrec.fst.comp Primrec.unpair

private theorem primrec_unpair2 : Primrec fun n : ℕ ↦ n.unpair.2 :=
  Primrec.snd.comp Primrec.unpair

private theorem primrec_ltBound : Primrec fun q : ℕ ↦
    if q.unpair.2 < q.unpair.1.unpair.1 then 1 else 0 :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
    (Primrec.const 1) (Primrec.const 0)

private theorem primrec_bitQ : Primrec fun q : ℕ ↦
    if q.unpair.2 ∈ Finset.equivBitIndices q.unpair.1.unpair.2 then 1 else 0 :=
  (Primrec.indicator_equivBitIndices.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.snd.comp Primrec.unpair)).of_eq fun q ↦ by simp [Set.indicator_apply]

private theorem primrec_evalnZero : Primrec fun q : ℕ ↦
    if (Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices q.unpair.2.unpair.2 then 1 else 0))
      q.unpair.2.unpair.1 (Denumerable.ofNat Code q.unpair.1) q.unpair.1).isSome
    then 0 else 1 := by
  have hm : Primrec fun q : ℕ ↦ q.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hk : Primrec fun q : ℕ ↦ q.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have he : Primrec fun q : ℕ ↦ q.unpair.1 := Primrec.fst.comp Primrec.unpair
  have harg : Primrec fun q : ℕ ↦
      (q.unpair.2.unpair.2, q.unpair.2.unpair.1, Denumerable.ofNat Code q.unpair.1, q.unpair.1) :=
    hm.pair (hk.pair (((Primrec.ofNat Code).comp he).pair he))
  refine (Primrec.cond
    (Primrec.option_isSome.comp (Code.primrec_evaln_equivBitIndices.comp harg))
    (Primrec.const 0) (Primrec.const 1)).of_eq fun q ↦ ?_
  cases Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices q.unpair.2.unpair.2 then 1 else 0))
    q.unpair.2.unpair.1 (Denumerable.ofNat Code q.unpair.1) q.unpair.1 <;> rfl

/-- Internal Turing-jump operator in `TypeStructure.arith` mapping any $\chi : \mathbb{N} \to
\mathbb{N}$ to the `{0, 1}`-indicator of `{z : ℕ | χ z = 1}.jump`. -/
private theorem exists_arith_jumpOp :
    ∃ jumpOp : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
      (∀ χ : arith.carrier (.base ⇒ .base), arith.IsBinSeq (arith.app jumpOp χ)) ∧
      ∀ (χ : arith.carrier (.base ⇒ .base)) (e : ANat),
        arith.evalNat1 (arith.app jumpOp χ) e = 1 ↔
          toN e ∈ ({z : ℕ | arith.evalNat1 χ (ofN z) = 1} : Set ℕ).jump := by
  classical
  let hC := arith_isRCA0Omega.1
  let hA := arith_isRCA0Omega.2.1
  let E : arith.carrier ((.base ⇒ .base) ⇒ .base) := ⟦.exists2⟧
  have hE : arith.IsKleeneExists2On E := arith_isKleeneExists2On_exists2
  obtain ⟨tBound, htBound⟩ := exists_arithCombTerm_of_primrec primrec_ltBound
  obtain ⟨tBitQ, htBitQ⟩ := exists_arithCombTerm_of_primrec primrec_bitQ
  obtain ⟨tEvaln, htEvaln⟩ := exists_arithCombTerm_of_primrec primrec_evalnZero
  let bOp : arith.carrier (.base ⇒ .base) := ⟦tBound⟧
  let bitOp : arith.carrier (.base ⇒ .base) := ⟦tBitQ⟧
  let evOp : arith.carrier (.base ⇒ .base) := ⟦tEvaln⟧
  have hbOp (q : ANat) : arith.app bOp (arith.ofNat q) =
      arith.ofNat (if aUnpair2 q < aUnpair1 (aUnpair1 q) then (1 : ANat) else 0) :=
    ofNat_toNat_eq _ _ <| by
      have hq := congrFun htBound (toN q)
      change tBound.eval (toN q) =
        toN (if aUnpair2 q < aUnpair1 (aUnpair1 q) then (1 : ANat) else 0)
      rw [hq]
      by_cases hlt : (toN q).unpair.2 < (toN q).unpair.1.unpair.1
      · have hlt' : aUnpair2 q < aUnpair1 (aUnpair1 q) := hlt
        rw [ite_eq_left hlt, ite_eq_left hlt']; rfl
      · have hlt' : ¬ (aUnpair2 q < aUnpair1 (aUnpair1 q)) := hlt
        rw [ite_eq_right hlt, ite_eq_right hlt']; rfl
  have hbitOp (q : ANat) : arith.app bitOp (arith.ofNat q) =
      arith.ofNat (if toN (aUnpair2 q) ∈ Finset.equivBitIndices (toN (aUnpair2 (aUnpair1 q)))
        then (1 : ANat) else 0) :=
    ofNat_toNat_eq _ _ <| by
      have hq := congrFun htBitQ (toN q)
      change tBitQ.eval (toN q) = toN (if toN (aUnpair2 q) ∈
        Finset.equivBitIndices (toN (aUnpair2 (aUnpair1 q))) then (1 : ANat) else 0)
      rw [hq]
      by_cases hm : (toN q).unpair.2 ∈ Finset.equivBitIndices (toN q).unpair.1.unpair.2
      · have hm' : toN (aUnpair2 q) ∈ Finset.equivBitIndices (toN (aUnpair2 (aUnpair1 q))) := hm
        rw [ite_eq_left hm, ite_eq_left hm']; rfl
      · have hm' : toN (aUnpair2 q) ∉ Finset.equivBitIndices (toN (aUnpair2 (aUnpair1 q))) := hm
        rw [ite_eq_right hm, ite_eq_right hm']; rfl
  have hevOp (q : ANat) : arith.app evOp (arith.ofNat q) =
      arith.ofNat (if (Code.evaln
        (fun z ↦ some (if z ∈ Finset.equivBitIndices (toN (aUnpair2 (aUnpair2 q))) then 1 else 0))
        (toN (aUnpair1 (aUnpair2 q))) (Denumerable.ofNat Code (toN (aUnpair1 q)))
        (toN (aUnpair1 q))).isSome then (0 : ANat) else 1) :=
    ofNat_toNat_eq _ _ <| by
      have hq := congrFun htEvaln (toN q)
      change tEvaln.eval (toN q) = _
      rw [hq]; rfl
  let natPairOp : arith.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      .app (.app (.app (.val (opIte01 hC hA)) (.app (.app (.val (opLeInd hA)) .here) v1))
        (.app (.app (.val (opAdd hA)) (.app (.app (.val (opAdd hA))
          (.app (.app (.val (opMul hA)) v1) v1)) v1)) .here))
        (.app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA)) .here) .here)) v1)).compile
  have hnatPair (a b : ANat) :
      arith.app (arith.app natPairOp (arith.ofNat a)) (arith.ofNat b) =
        arith.ofNat (aPair a b) := by
    simp only [natPairOp, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opLeInd_b, app_opMul, app_opAdd, app_opIte01_b, arith.toNat_ofNat]
    congr 1
    apply toN_inj
    let aN := toN a; let bN := toN b
    have hle_eq : toN (if b ≤ a then (1 : ANat) else 0) = if bN ≤ aN then 1 else 0 := by
      by_cases h : b ≤ a
      · have h' : bN ≤ aN := h; rw [ite_eq_left h, ite_eq_left h']; rfl
      · have h' : ¬ (bN ≤ aN) := h; rw [ite_eq_right h, ite_eq_right h']; rfl
    change toN (if (if b ≤ a then (1 : ANat) else 0) = 0 then b * b + a
      else a * a + a + b) = Nat.pair aN bN
    dsimp only [Nat.pair]
    by_cases hlt : aN < bN
    · have hnot_le : ¬ (b ≤ a) := not_le_of_gt hlt
      rw [ite_eq_right hnot_le, ite_eq_left rfl, ite_eq_left hlt]; rfl
    · have hle : b ≤ a := not_lt.mp hlt
      rw [ite_eq_left hle, ite_eq_right one_ne_zero, ite_eq_right hlt]; rfl
  let agreeOp : arith.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <| .app (.val E) (lam hC <|
      let pz := .app (.app (.val natPairOp) v1) .here
      let chiInd := .app (.app (.val (opEqInd hA)) (.app v2 .here)) (.val (arith.ofNat 1))
      let sameBit := .app (.app (.val (opEqInd hA)) (.app (.val bitOp) pz)) chiInd
      .app (.val (opNot01 hC hA))
        (.app (.app (.val (opMul hA)) (.app (.val bOp) pz))
          (.app (.val (opNot01 hC hA)) sameBit)))).compile
  have hagree_spec (χ : arith.carrier (.base ⇒ .base)) (p : ANat) :
      arith.evalNat1 (arith.app agreeOp χ) p ≤ 1 ∧
      (arith.evalNat1 (arith.app agreeOp χ) p = 1 ↔
        ∀ z : ℕ, z < toN (aUnpair1 p) →
          ({w : ℕ | arith.evalNat1 χ (ofN w) = 1} : Set ℕ).indicator 1 z =
            if z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then 1 else 0) := by
    let zSeq : arith.carrier (.base ⇒ .base) :=
      (lam hC <|
        let pz := .app (.app (.val natPairOp) (.val (arith.ofNat p))) .here
        let chiInd := .app (.app (.val (opEqInd hA)) (.app (.val χ) .here)) (.val (arith.ofNat 1))
        let sameBit := .app (.app (.val (opEqInd hA)) (.app (.val bitOp) pz)) chiInd
        .app (.val (opNot01 hC hA))
          (.app (.app (.val (opMul hA)) (.app (.val bOp) pz))
            (.app (.val (opNot01 hC hA)) sameBit))).compile
    have hev : arith.evalNat1 (arith.app agreeOp χ) p = arith.evalApp2 E zSeq := by
      conv_lhs => rw [arith.evalNat1_def]
      simp only [agreeOp, arith.evalApp2_def, compile_lam2, eval_app, eval_val]
      congr 2; refine arith.ext_app fun z ↦ ?_
      simp only [zSeq, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2]
    rw [hev]
    refine ⟨hE.1 zSeq, ?_⟩
    rw [show (arith.evalApp2 E zSeq = 1) ↔ arith.evalApp2 E zSeq ≠ 0 from
      ⟨fun h1 ↦ h1 ▸ one_ne_zero, eq_one_of_le_one_of_ne_zero (hE.1 zSeq)⟩,
      ne_eq, hE.2 zSeq]; push Not
    have hz_ev (z : ANat) : arith.evalNat1 zSeq z ≠ 0 ↔
        (toN z < toN (aUnpair1 p) →
          ({w : ℕ | arith.evalNat1 χ (ofN w) = 1} : Set ℕ).indicator 1 (toN z) =
            if toN z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then 1 else 0) := by
      conv_lhs => rw [arith.evalNat1_def]
      simp only [zSeq, compile_lam, eval_app, eval_val, eval_here, hnatPair, hbOp, hbitOp,
        app_base_b χ, arith.toNat_ofNat, aUnpair1_aPair, aUnpair2_aPair]
      set cVal : ANat := if arith.evalNat1 χ z = 1 then 1 else 0
      have hcEq : arith.app (arith.app (opEqInd hA) (arith.ofNat (arith.evalNat1 χ z)))
          (arith.ofNat 1) = arith.ofNat cVal :=
        bool_app_eq_ite _ _ (eval_opEqInd_le hA _ _) (eval_opEqInd_eq_one_iff hA _ _)
      set bBit : ANat := if toN z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then 1 else 0
      have hsEq : arith.app (arith.app (opEqInd hA) (arith.ofNat bBit)) (arith.ofNat cVal) =
          arith.ofNat (if bBit = cVal then 1 else 0) :=
        bool_app_eq_ite _ _ (eval_opEqInd_le hA _ _) (eval_opEqInd_eq_one_iff hA _ _)
      simp only [hcEq, hsEq, app_opNot01_b, app_opMul, arith.toNat_ofNat]
      have hind_eq : ({w : ℕ | arith.evalNat1 χ (ofN w) = 1} : Set ℕ).indicator 1 (toN z) =
          toN cVal := by
        by_cases hw : arith.evalNat1 χ z = 1
        · have hm : toN z ∈ ({w : ℕ | arith.evalNat1 χ (ofN w) = 1} : Set ℕ) := hw
          rw [Set.indicator_of_mem hm, Pi.one_apply]
          dsimp only [cVal]; rw [ite_eq_left hw]; rfl
        · have hm : toN z ∉ ({w : ℕ | arith.evalNat1 χ (ofN w) = 1} : Set ℕ) := hw
          rw [Set.indicator_of_notMem hm]
          dsimp only [cVal]; rw [ite_eq_right hw]; rfl
      have hbBit_eq : (if toN z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then (1 : ℕ) else 0) =
          toN bBit := by
        dsimp only [bBit]
        by_cases hb : toN z ∈ Finset.equivBitIndices (toN (aUnpair2 p))
        · rw [ite_eq_left hb, ite_eq_left hb]; rfl
        · rw [ite_eq_right hb, ite_eq_right hb]; rfl
      rw [hind_eq, hbBit_eq]
      have hlt_iff : (toN z < toN (aUnpair1 p)) ↔ z < aUnpair1 p := Iff.rfl
      have heq_iff : (toN cVal = toN bBit) ↔ bBit = cVal := eq_comm
      rw [hlt_iff, heq_iff]
      by_cases hzk : z < aUnpair1 p <;> by_cases hbc : bBit = cVal
      · rw [ite_eq_left hzk, ite_eq_left hbc, ite_eq_right one_ne_zero, mul_zero, ite_eq_left rfl]
        exact ⟨fun _ _ ↦ hbc, fun _ ↦ one_ne_zero⟩
      · rw [ite_eq_left hzk, ite_eq_right hbc, ite_eq_left rfl, mul_one, ite_eq_right one_ne_zero]
        exact ⟨fun h0 _ ↦ absurd rfl h0, fun h ↦ absurd (h hzk) hbc⟩
      · rw [ite_eq_right hzk, zero_mul, ite_eq_left rfl]
        exact ⟨fun _ h ↦ absurd h hzk, fun _ ↦ one_ne_zero⟩
      · rw [ite_eq_right hzk, zero_mul, ite_eq_left rfl]
        exact ⟨fun _ h ↦ absurd h hzk, fun _ ↦ one_ne_zero⟩
    constructor
    · intro hall z hzk
      have hz := (hz_ev (ofN z)).mp (hall (ofN z)) hzk
      rw [toN_ofN] at hz
      exact hz
    · intro hall z
      exact (hz_ev z).mpr fun hzk ↦ hall (toN z) hzk
  let jumpOp : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| .app (.val (opNot01 hC hA)) (.app (.val E) (lam hC <|
      .app (.app (.val (opAdd hA))
        (.app (.val (opNot01 hC hA)) (.app (.app (.val agreeOp) v2) .here)))
        (.app (.val evOp) (.app (.app (.val natPairOp) v1) .here))))).compile
  refine ⟨jumpOp, fun χ e ↦ ?_, fun χ e ↦ ?_⟩
  · conv_lhs => rw [arith.evalNat1_def]
    simp only [jumpOp, compile_lam2, eval_app, eval_val]
    rw [← arith.ofNat_toNat (arith.app E _), ← arith.evalNat1_def]
    exact evalNat1_opNot01_le hC hA _
  · let A : Set ℕ := {z : ℕ | arith.evalNat1 χ (ofN z) = 1}
    let eN : ℕ := toN e
    let pSeq : arith.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.app (.val (opAdd hA))
        (.app (.val (opNot01 hC hA)) (.app (.app (.val agreeOp) (.val χ)) .here)))
        (.app (.val evOp) (.app (.app (.val natPairOp) (.val (arith.ofNat e))) .here))).compile
    have hev : arith.evalNat1 (arith.app jumpOp χ) e =
        arith.evalNat1 (opNot01 hC hA) (arith.evalApp2 E pSeq) := by
      conv_lhs => rw [arith.evalNat1_def]
      simp only [jumpOp, compile_lam2, eval_app, eval_val]
      have hp_eq : (lam hC (Γ := [.base, .base ⇒ .base]) <|
          .app (.app (.val (opAdd hA))
            (.app (.val (opNot01 hC hA)) (.app (.app (.val agreeOp) v2) .here)))
            (.app (.val evOp) (.app (.app (.val natPairOp) v1) .here))).eval
          (arith.ofNat e, χ, PUnit.unit) = pSeq := by
        refine arith.ext_app fun p ↦ ?_
        simp only [pSeq, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2]
      rw [hp_eq, ← arith.ofNat_toNat (arith.app E pSeq), ← arith.evalNat1_def, ← arith.evalApp2_def]
    rw [hev, evalNat1_opNot01_eq_one_iff, hE.2 pSeq]
    have hp_iff (p : ANat) : arith.evalNat1 pSeq p = 0 ↔
        (∀ z : ℕ, z < toN (aUnpair1 p) →
          A.indicator 1 z =
            if z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then 1 else 0) ∧
        (Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then 1 else 0))
          (toN (aUnpair1 p)) (Denumerable.ofNat Code eN) eN).isSome = true := by
      conv_lhs => rw [arith.evalNat1_def]
      simp only [pSeq, compile_lam, eval_app, eval_val, eval_here,
        app_base_b (arith.app agreeOp χ), app_opNot01_b, hnatPair, hevOp, app_opAdd,
        arith.toNat_ofNat, aUnpair1_aPair, aUnpair2_aPair]
      have hadd0 (u v : ANat) : u + v = 0 ↔ u = 0 ∧ v = 0 := Nat.add_eq_zero_iff
      rw [hadd0]
      have hag := hagree_spec χ p
      have hag0 : (if arith.evalNat1 (arith.app agreeOp χ) p = 0 then (1 : ANat) else 0) = 0 ↔
          arith.evalNat1 (arith.app agreeOp χ) p = 1 := by
        by_cases h0 : arith.evalNat1 (arith.app agreeOp χ) p = 0
        · rw [ite_eq_left h0]
          exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun h1 ↦ absurd (h0.symm.trans h1) zero_ne_one⟩
        · rw [ite_eq_right h0]
          exact ⟨fun _ ↦ eq_one_of_le_one_of_ne_zero hag.1 h0, fun _ ↦ rfl⟩
      refine and_congr (hag0.trans hag.2) ?_
      change (if (Code.evaln
          (fun z ↦ some (if z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then 1 else 0))
          (toN (aUnpair1 p)) (Denumerable.ofNat Code eN) eN).isSome
          then (0 : ANat) else 1) = 0 ↔ _
      cases Code.evaln
          (fun z ↦ some (if z ∈ Finset.equivBitIndices (toN (aUnpair2 p)) then 1 else 0))
          (toN (aUnpair1 p)) (Denumerable.ofNat Code eN) eN with
      | none =>
        exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun htf ↦ Bool.noConfusion htf⟩
      | some _ =>
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    change (∃ p : ANat, arith.evalNat1 pSeq p = 0) ↔ eN ∈ A.jump
    rw [Set.mem_jump, Part.dom_iff_mem]
    have hanswers : ∀ z y : ℕ, some (A.indicator 1 z) = some y ↔ y ∈ A.oracle z := by
      simp [eq_comm]
    simp only [Code.mem_eval_iff_exists_evaln hanswers]
    constructor
    · rintro ⟨p, hp0⟩
      obtain ⟨heq, hsome⟩ := (hp_iff p).mp hp0
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨d.output, toN (aUnpair1 p), d, ?_, rfl⟩
      refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
      rw [(heq z ((Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd))).symm]
    · rintro ⟨_, k, d, hd, _⟩
      let S : Finset ℕ := (Finset.range k).filter (· ∈ A)
      let m : ℕ := Finset.equivBitIndices.symm S
      have heq : ∀ z < k, A.indicator 1 z =
          if z ∈ Finset.equivBitIndices m then 1 else 0 := by
        intro z hz
        have hmem : z ∈ Finset.equivBitIndices m ↔ z ∈ A := by simp [m, S, hz]
        by_cases hzA : z ∈ A
        · rw [Set.indicator_of_mem hzA, Pi.one_apply, ite_eq_left (hmem.mpr hzA)]
        · rw [Set.indicator_of_notMem hzA, ite_eq_right (mt hmem.mp hzA)]
      have hd' : Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0))
          k (Denumerable.ofNat Code eN) eN = some d := by
        refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
        rw [(heq z ((Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd))).symm]
      let p : ANat := aPair (ofN k) (ofN m)
      refine ⟨p, (hp_iff p).mpr ?_⟩
      have hu1p : toN (aUnpair1 p) = k := congrArg toN (aUnpair1_aPair _ _)
      have hu2p : toN (aUnpair2 p) = m := congrArg toN (aUnpair2_aPair _ _)
      rw [hu1p, hu2p, hd']
      exact ⟨heq, rfl⟩

/-- Finite jump-table existence in `TypeStructure.arith`: for every depth `d : ℕ`, the binary
characteristic table of `{(k, z) | k ≠ 0 ∧ k ≤ d ∧ z ∈ jump^[k] ∅}` is represented in
`arith.carrier (.base ⇒ .base)`. -/
private theorem exists_arith_jumpTable (d : ℕ) :
    ∃ tab : arith.carrier (.base ⇒ .base),
      arith.IsBinSeq tab ∧
      ∀ q : ANat, arith.evalNat1 tab q = 1 ↔
        aUnpair1 q ≠ 0 ∧ toN (aUnpair1 q) ≤ d ∧
          toN (aUnpair2 q) ∈ Set.jump^[toN (aUnpair1 q)] (∅ : Set ℕ) := by
  classical
  let hC := arith_isRCA0Omega.1
  let hA := arith_isRCA0Omega.2.1
  obtain ⟨tU1, htU1⟩ := exists_arithCombTerm_of_primrec primrec_unpair1
  obtain ⟨tU2, htU2⟩ := exists_arithCombTerm_of_primrec primrec_unpair2
  let u1Op : arith.carrier (.base ⇒ .base) := ⟦tU1⟧
  let u2Op : arith.carrier (.base ⇒ .base) := ⟦tU2⟧
  have hu1 (q : ANat) : arith.app u1Op (arith.ofNat q) = arith.ofNat (aUnpair1 q) :=
    ofNat_toNat_eq _ _ (congrFun htU1 (toN q))
  have hu2 (q : ANat) : arith.app u2Op (arith.ofNat q) = arith.ofNat (aUnpair2 q) :=
    ofNat_toNat_eq _ _ (congrFun htU2 (toN q))
  let z0 : arith.carrier (.base ⇒ .base) := arith.app (combK hC .base .base) (arith.ofNat 0)
  have hz0_ev (q : ANat) : arith.evalNat1 z0 q = 0 := by
    simp only [z0, arith.evalNat1_def, app_combK, arith.toNat_ofNat]
  have hiter_mem : ∀ k : ℕ, (Set.jump^[k] (∅ : Set ℕ) : Set ANat) ∈ arith.omegaModel := fun k ↦ by
    induction k with
    | zero =>
      refine arith.mem_omegaModel_iff.mpr ⟨z0, fun z ↦ ?_⟩
      rw [hz0_ev]
      exact ⟨fun hz : toN z ∈ (∅ : Set ℕ) ↦ absurd hz (Set.notMem_empty _),
        fun h01 ↦ absurd h01 zero_ne_one⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact arith_jump_mem_omegaModel _ ih
  induction d with
  | zero =>
    refine ⟨z0, fun q ↦ by rw [hz0_ev]; exact zero_le, fun q ↦ ?_⟩
    rw [hz0_ev]
    exact ⟨fun h01 ↦ absurd h01 zero_ne_one,
      fun ⟨hk0, hle0, _⟩ ↦ absurd (toN_inj (Nat.eq_zero_of_le_zero hle0)) hk0⟩
  | succ d ih =>
    obtain ⟨tabD, hbinD, htabD⟩ := ih
    obtain ⟨χS, hχS⟩ := arith.mem_omegaModel_iff.mp (hiter_mem (d + 1))
    let d1 : ANat := ofN (d + 1)
    let tabNext : arith.carrier (.base ⇒ .base) :=
      (lam hC <|
        let k := .app (.val u1Op) .here
        let z := .app (.val u2Op) .here
        let indS := .app (.app (.val (opEqInd hA)) (.app (.val χS) z)) (.val (arith.ofNat 1))
        .app (.app (.app (.val (opIte01 hC hA))
          (.app (.app (.val (opEqInd hA)) k) (.val (arith.ofNat d1))))
          indS) (.app (.val tabD) .here)).compile
    have htab_ev (q : ANat) : arith.evalNat1 tabNext q =
        if aUnpair1 q = d1 then (if arith.evalNat1 χS (aUnpair2 q) = 1 then 1 else 0)
        else arith.evalNat1 tabD q := by
      conv_lhs => rw [arith.evalNat1_def]
      simp only [tabNext, compile_lam, eval_app, eval_val, eval_here, hu1, hu2,
        app_base_b χS, app_base_b tabD, arith.toNat_ofNat]
      have heq1 : arith.app (arith.app (opEqInd hA) (arith.ofNat (aUnpair1 q)))
          (arith.ofNat d1) = arith.ofNat (if aUnpair1 q = d1 then 1 else 0) :=
        bool_app_eq_ite _ _ (eval_opEqInd_le hA _ _) (eval_opEqInd_eq_one_iff hA _ _)
      have heq2 : arith.app (arith.app (opEqInd hA)
          (arith.ofNat (arith.evalNat1 χS (aUnpair2 q)))) (arith.ofNat 1) =
          arith.ofNat (if arith.evalNat1 χS (aUnpair2 q) = 1 then 1 else 0) :=
        bool_app_eq_ite _ _ (eval_opEqInd_le hA _ _) (eval_opEqInd_eq_one_iff hA _ _)
      simp only [heq1, heq2, app_opIte01_b, arith.toNat_ofNat]
      by_cases hkd : aUnpair1 q = d1
      · rw [ite_eq_left hkd, ite_eq_right one_ne_zero, ite_eq_left hkd]
      · rw [ite_eq_right hkd, ite_eq_left rfl, ite_eq_right hkd]
    refine ⟨tabNext, fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [htab_ev]; split_ifs <;> [exact le_rfl; exact zero_le; exact hbinD q]
    · rw [htab_ev]
      by_cases hkd : aUnpair1 q = d1
      · have hkd_nat : toN (aUnpair1 q) = d + 1 := congrArg toN hkd
        have hk0 : aUnpair1 q ≠ 0 := fun h0 ↦
          Nat.succ_ne_zero d (hkd_nat.symm.trans (congrArg toN h0))
        rw [ite_eq_left hkd, hkd_nat]
        by_cases hmem : toN (aUnpair2 q) ∈ Set.jump^[d + 1] (∅ : Set ℕ)
        · rw [ite_eq_left ((hχS (aUnpair2 q)).mp hmem)]
          exact ⟨fun _ ↦ ⟨hk0, le_rfl, hmem⟩, fun _ ↦ rfl⟩
        · rw [ite_eq_right (mt (hχS (aUnpair2 q)).mpr hmem)]
          exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun ⟨_, _, hm⟩ ↦ absurd hm hmem⟩
      · rw [ite_eq_right hkd, htabD q]
        have hkd_nat : toN (aUnpair1 q) ≠ d + 1 := fun h ↦ hkd (toN_inj h)
        have hle_iff : toN (aUnpair1 q) ≤ d ↔ toN (aUnpair1 q) ≤ d + 1 :=
          ⟨Nat.le_succ_of_le, fun hle ↦ (Nat.le_succ_iff.mp hle).resolve_right hkd_nat⟩
        exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ hle_iff

/-- **Core `#8` Case-1 Counterexample Lemma**: in `TypeStructure.arith` (`IsACA0Omega`), there exist
two injections $f, g : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ on compact Cantor space that admit **no**
Banach bijection $H : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ inside `TypeStructure.arith`. -/
theorem exists_arith_cantor_inj_without_banachBij :
    let X := cantorCSMS arith_isRCA0Omega
    ∃ f g : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
      X.IsInj X f ∧ X.IsInj X g ∧
      ¬ ∃ H : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
        X.IsBij X H ∧
        ∀ x : arith.carrier (.base ⇒ .base), X.IsPoint x →
          X.PointEq (arith.app H x) (arith.app f x) ∨
            X.PointEq (arith.app g (arith.app H x)) x := by
  classical
  intro X
  let hRCA := arith_isRCA0Omega
  let hC := hRCA.1
  let hA := hRCA.2.1
  have hQF := hRCA.2.2.1
  have hI0 : ModelsISigma 0 arith.natCarrier arith.omegaModel := hRCA.modelsRCA0.1.1
  let E : arith.carrier ((.base ⇒ .base) ⇒ .base) := ⟦.exists2⟧
  have hE : arith.IsKleeneExists2On E := arith_isKleeneExists2On_exists2
  obtain ⟨μ, hμ⟩ := arith_modelsMu
  obtain ⟨jumpOp, hjump_bin, hjump_iff⟩ := exists_arith_jumpOp
  obtain ⟨tU1, htU1⟩ := exists_arithCombTerm_of_primrec primrec_unpair1
  obtain ⟨tU2, htU2⟩ := exists_arithCombTerm_of_primrec primrec_unpair2
  let u1Op : arith.carrier (.base ⇒ .base) := ⟦tU1⟧
  let u2Op : arith.carrier (.base ⇒ .base) := ⟦tU2⟧
  have hu1 (q : ANat) : arith.app u1Op (arith.ofNat q) = arith.ofNat (aUnpair1 q) :=
    ofNat_toNat_eq _ _ (congrFun htU1 (toN q))
  have hu2 (q : ANat) : arith.app u2Op (arith.ofNat q) = arith.ofNat (aUnpair2 q) :=
    ofNat_toNat_eq _ _ (congrFun htU2 (toN q))
  let natPairOp : arith.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      .app (.app (.app (.val (opIte01 hC hA)) (.app (.app (.val (opLeInd hA)) .here) v1))
        (.app (.app (.val (opAdd hA)) (.app (.app (.val (opAdd hA))
          (.app (.app (.val (opMul hA)) v1) v1)) v1)) .here))
        (.app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA)) .here) .here)) v1)).compile
  have hnatPair (a b : ANat) :
      arith.app (arith.app natPairOp (arith.ofNat a)) (arith.ofNat b) =
        arith.ofNat (aPair a b) := by
    simp only [natPairOp, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opLeInd_b, app_opMul, app_opAdd, app_opIte01_b, arith.toNat_ofNat]
    congr 1
    apply toN_inj
    let aN := toN a; let bN := toN b
    change toN (if (if b ≤ a then (1 : ANat) else 0) = 0 then b * b + a
      else a * a + a + b) = Nat.pair aN bN
    dsimp only [Nat.pair]
    by_cases hlt : aN < bN
    · have hnot_le : ¬ (b ≤ a) := not_le_of_gt hlt
      rw [ite_eq_right hnot_le, ite_eq_left rfl, ite_eq_left hlt]; rfl
    · have hle : b ≤ a := not_lt.mp hlt
      rw [ite_eq_left hle, ite_eq_right one_ne_zero, ite_eq_right hlt]; rfl
  let rawShift0 : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <|
      .app (.app (.app (.val (opIte01 hC hA)) .here)
        (.app v1 (.app (.app (.val (opSub hC hA)) .here) (.val (arith.ofNat 1)))))
        (.val (arith.ofNat 0))).compile
  have hrawShift0_ev (b : arith.carrier (.base ⇒ .base)) (i : ANat) :
      arith.evalNat1 (arith.app rawShift0 b) i =
        if i = 0 then 0 else arith.evalNat1 b (ExpArith.subM i 1) := by
    conv_lhs => rw [arith.evalNat1_def]
    simp only [rawShift0, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opSub hC hA hQF, app_base_b b, app_opIte01_b, arith.toNat_ofNat]
  have hrawShift0_bin (b : arith.carrier (.base ⇒ .base)) (hb : arith.IsBinSeq b) :
      arith.IsBinSeq (arith.app rawShift0 b) := fun i ↦ by
    rw [hrawShift0_ev]; split_ifs <;> [exact zero_le; exact hb _]
  let rawZ : arith.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      .app (.app (.app (.val (opIte01 hC hA)) .here)
        (.app (.app (.app (.val (opIte01 hC hA))
          (.app (.app (.val (opEqInd hA)) .here) (.val (arith.ofNat 1))))
          (.val (arith.ofNat 0)))
          (.app (.app (.val (opLeInd hA)) .here)
            (.app (.app (.val (opAdd hA)) v1) (.val (arith.ofNat 1))))))
        (.val (arith.ofNat 1))).compile
  have hrawZ_ev (p i : ANat) :
      arith.evalNat1 (arith.app rawZ (arith.ofNat p)) i =
        if i = 0 then 1 else if i = 1 then 0 else if i ≤ p + 1 then 1 else 0 := by
    conv_lhs => rw [arith.evalNat1_def]
    simp only [rawZ, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opAdd, app_opLeInd_b, arith.toNat_ofNat]
    have heq1 : arith.app (arith.app (opEqInd hA) (arith.ofNat i)) (arith.ofNat 1) =
        arith.ofNat (if i = 1 then 1 else 0) :=
      bool_app_eq_ite _ _ (eval_opEqInd_le hA _ _) (eval_opEqInd_eq_one_iff hA _ _)
    simp only [heq1, app_opIte01_b, arith.toNat_ofNat]
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0, ite_eq_left hi0]
    · rw [ite_eq_right hi0, ite_eq_right hi0]
      by_cases hi1 : i = 1
      · rw [ite_eq_left hi1, ite_eq_right one_ne_zero, ite_eq_left hi1]
      · rw [ite_eq_right hi1, ite_eq_left rfl, ite_eq_right hi1]
  have hrawZ_bin (p : ANat) : arith.IsBinSeq (arith.app rawZ (arith.ofNat p)) := fun i ↦ by
    rw [hrawZ_ev]; split_ifs <;> [exact le_rfl; exact zero_le; exact le_rfl; exact zero_le]
  have hrawZ_inj {p₁ p₂ : ANat}
      (heq : arith.app rawZ (arith.ofNat p₁) = arith.app rawZ (arith.ofNat p₂)) : p₁ = p₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi := congrArg (fun s ↦ arith.evalNat1 s (p₁ + 2)) heq
      change arith.evalNat1 (arith.app rawZ (arith.ofNat p₁)) (p₁ + 2) =
        arith.evalNat1 (arith.app rawZ (arith.ofNat p₂)) (p₁ + 2) at hi
      rw [hrawZ_ev, hrawZ_ev] at hi
      have h1 : p₁ + 2 ≠ 0 := by rw [← add_zero (p₁ + 2)]; exact add_two_add_ne_zero p₁ 0
      have h2 : p₁ + 2 ≠ 1 := ne_of_gt <| by
        rw [show p₁ + 2 = (p₁ + 1) + 1 by ring]
        exact lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
      have h3 : ¬ (p₁ + 2 ≤ p₁ + 1) := not_le_of_gt <| by
        rw [show p₁ + 2 = (p₁ + 1) + 1 by ring]; exact ExpArith.lt_add_one _
      have h4 : p₁ + 2 ≤ p₂ + 1 := by
        rw [show p₁ + 2 = (p₁ + 1) + 1 by ring]
        exact add_le_add_left (ExpArith.add_one_le_iff.mpr hlt) 1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        ite_eq_right h1, ite_eq_right h2, ite_eq_left h4] at hi
      exact zero_ne_one hi
    · have hi := congrArg (fun s ↦ arith.evalNat1 s (p₂ + 2)) heq
      change arith.evalNat1 (arith.app rawZ (arith.ofNat p₁)) (p₂ + 2) =
        arith.evalNat1 (arith.app rawZ (arith.ofNat p₂)) (p₂ + 2) at hi
      rw [hrawZ_ev, hrawZ_ev] at hi
      have h1 : p₂ + 2 ≠ 0 := by rw [← add_zero (p₂ + 2)]; exact add_two_add_ne_zero p₂ 0
      have h2 : p₂ + 2 ≠ 1 := ne_of_gt <| by
        rw [show p₂ + 2 = (p₂ + 1) + 1 by ring]
        exact lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
      have h3 : p₂ + 2 ≤ p₁ + 1 := by
        rw [show p₂ + 2 = (p₂ + 1) + 1 by ring]
        exact add_le_add_left (ExpArith.add_one_le_iff.mpr hgt) 1
      have h4 : ¬ (p₂ + 2 ≤ p₂ + 1) := not_le_of_gt <| by
        rw [show p₂ + 2 = (p₂ + 1) + 1 by ring]; exact ExpArith.lt_add_one _
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
        ite_eq_right h1, ite_eq_right h2, ite_eq_right h4] at hi
      exact one_ne_zero hi
  let tailShift : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <|
      .app v1 (.app (.app (.val (opAdd hA)) (.val (arith.ofNat 1))) .here)).compile
  have htailShift_ev (b : arith.carrier (.base ⇒ .base)) (i : ANat) :
      arith.evalNat1 (arith.app tailShift b) i = arith.evalNat1 b (1 + i) := by
    conv_lhs => rw [arith.evalNat1_def]
    simp only [tailShift, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opAdd, app_base_b b, arith.toNat_ofNat]
  let pOfOp : arith.carrier ((.base ⇒ .base) ⇒ .base) :=
    (lam hC <| .app (.val μ) (.app (.val tailShift) .here)).compile
  have hpOf_ev (b : arith.carrier (.base ⇒ .base)) :
      arith.evalApp2 pOfOp b = arith.evalApp2 μ (arith.app tailShift b) := by
    simp only [pOfOp, arith.evalApp2_def, compile_lam, eval_app, eval_val, eval_here]
  let rowOp : arith.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| lam hC <| lam hC <|
      .app v3 (.app (.app (.val (opAdd hA))
        (.app (.app (.val (opAdd hA)) v2) (.val (arith.ofNat 2))))
        (.app (.app (.val natPairOp) v1) .here))).compile
  have hrow_ev (b : arith.carrier (.base ⇒ .base)) (p k z : ANat) :
      arith.evalNat1 (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p)) (arith.ofNat k)) z =
        arith.evalNat1 b (p + 2 + aPair k z) := by
    conv_lhs => rw [arith.evalNat1_def]
    simp only [rowOp, compile_lam4, eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3,
      app_opAdd, hnatPair, app_base_b b, arith.toNat_ofNat]
  let allCellsOkOp : arith.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <| .app (.val E) (lam hC <|
      let k := .app (.val u1Op) .here
      let z := .app (.val u2Op) .here
      let d := .app (.val u1Op) v1
      let prevRow := .app (.app (.app (.val rowOp) v2) v1)
        (.app (.app (.val (opSub hC hA)) k) (.val (arith.ofNat 1)))
      let expVal := .app (.app (.app (.val (opIte01 hC hA)) k)
        (.app (.app (.app (.val (opIte01 hC hA)) (.app (.app (.val (opLeInd hA)) k) d))
          (.app (.app (.val jumpOp) prevRow) z)) (.val (arith.ofNat 0))))
        (.val (arith.ofNat 0))
      let actVal := .app v2 (.app (.app (.val (opAdd hA))
        (.app (.app (.val (opAdd hA)) v1) (.val (arith.ofNat 2)))) .here)
      .app (.app (.val (opEqInd hA)) actVal) expVal)).compile
  have hallCells_spec (b : arith.carrier (.base ⇒ .base)) (p : ANat) :
      arith.evalNat1 (arith.app allCellsOkOp b) p ≤ 1 ∧
      (arith.evalNat1 (arith.app allCellsOkOp b) p = 1 ↔
        ∀ q : ANat, arith.evalNat1 b (p + 2 + q) =
          if aUnpair1 q = 0 then 0
          else if aUnpair1 q ≤ aUnpair1 p then
            arith.evalNat1 (arith.app jumpOp
              (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p))
                (arith.ofNat (ExpArith.subM (aUnpair1 q) 1)))) (aUnpair2 q)
          else 0) := by
    let qSeq : arith.carrier (.base ⇒ .base) :=
      (lam hC <|
        let k := .app (.val u1Op) .here
        let z := .app (.val u2Op) .here
        let d := .app (.val u1Op) (.val (arith.ofNat p))
        let prevRow := .app (.app (.app (.val rowOp) (.val b)) (.val (arith.ofNat p)))
          (.app (.app (.val (opSub hC hA)) k) (.val (arith.ofNat 1)))
        let expVal := .app (.app (.app (.val (opIte01 hC hA)) k)
          (.app (.app (.app (.val (opIte01 hC hA)) (.app (.app (.val (opLeInd hA)) k) d))
            (.app (.app (.val jumpOp) prevRow) z)) (.val (arith.ofNat 0))))
          (.val (arith.ofNat 0))
        let actVal := .app (.val b) (.app (.app (.val (opAdd hA))
          (.val (arith.ofNat (p + 2)))) .here)
        .app (.app (.val (opEqInd hA)) actVal) expVal).compile
    have hev : arith.evalNat1 (arith.app allCellsOkOp b) p = arith.evalApp2 E qSeq := by
      conv_lhs => rw [arith.evalNat1_def]
      simp only [allCellsOkOp, arith.evalApp2_def, compile_lam2, eval_app, eval_val]
      congr 2; refine arith.ext_app fun q ↦ ?_
      simp only [qSeq, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2,
        app_opAdd]
    rw [hev]
    refine ⟨hE.1 qSeq, ?_⟩
    rw [show (arith.evalApp2 E qSeq = 1) ↔ arith.evalApp2 E qSeq ≠ 0 from
      ⟨fun h1 ↦ h1 ▸ one_ne_zero, eq_one_of_le_one_of_ne_zero (hE.1 qSeq)⟩,
      ne_eq, hE.2 qSeq]; push Not
    refine forall_congr' fun q ↦ ?_
    conv_lhs => rw [arith.evalNat1_def]
    simp only [qSeq, compile_lam, eval_app, eval_val, eval_here, hu1, hu2,
      app_opSub hC hA hQF, app_opLeInd_b, app_opAdd, app_base_b b,
      app_base_b (arith.app jumpOp _), app_opIte01_b, arith.toNat_ofNat]
    set expV : ANat := if aUnpair1 q = 0 then 0
      else if (if aUnpair1 q ≤ aUnpair1 p then (1 : ANat) else 0) = 0 then 0
      else arith.evalNat1 (arith.app jumpOp
        (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p))
          (arith.ofNat (ExpArith.subM (aUnpair1 q) 1)))) (aUnpair2 q)
    have hexp_eq : expV = (if aUnpair1 q = 0 then 0
        else if aUnpair1 q ≤ aUnpair1 p then
          arith.evalNat1 (arith.app jumpOp
            (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p))
              (arith.ofNat (ExpArith.subM (aUnpair1 q) 1)))) (aUnpair2 q)
        else 0) := by
      dsimp only [expV]
      by_cases hk0 : aUnpair1 q = 0
      · rw [ite_eq_left hk0, ite_eq_left hk0]
      · rw [ite_eq_right hk0, ite_eq_right hk0]
        by_cases hkd : aUnpair1 q ≤ aUnpair1 p
        · rw [ite_eq_left hkd, ite_eq_right one_ne_zero, ite_eq_left hkd]
        · rw [ite_eq_right hkd, ite_eq_left rfl, ite_eq_right hkd]
    set eqV : ANat := arith.toNat (arith.app (arith.app (opEqInd hA)
      (arith.ofNat (arith.evalNat1 b (p + 2 + q)))) (arith.ofNat expV))
    have hle_eq : eqV ≤ 1 := eval_opEqInd_le hA (arith.evalNat1 b (p + 2 + q)) expV
    have hiff_eq : eqV = 1 ↔ arith.evalNat1 b (p + 2 + q) = expV :=
      eval_opEqInd_eq_one_iff hA (arith.evalNat1 b (p + 2 + q)) expV
    have hne_eq : eqV ≠ 0 ↔ arith.evalNat1 b (p + 2 + q) = expV :=
      (⟨eq_one_of_le_one_of_ne_zero hle_eq, fun h1 ↦ h1 ▸ one_ne_zero⟩ : eqV ≠ 0 ↔ eqV = 1).trans
        hiff_eq
    change eqV ≠ 0 ↔ _
    rw [hne_eq, hexp_eq]
  let validOp : arith.carrier ((.base ⇒ .base) ⇒ .base) :=
    (lam hC <|
      let p := .app (.val pOfOp) .here
      let b0 := .app .here (.val (arith.ofNat 0))
      let hasZ := .app (.val (opNot01 hC hA)) (.app (.val E) (.app (.val tailShift) .here))
      let cells := .app (.app (.val allCellsOkOp) .here) p
      let target := .app .here (.app (.app (.val (opAdd hA))
        (.app (.app (.val (opAdd hA)) p) (.val (arith.ofNat 2)))) p)
      .app (.app (.val (opAnd01 hC hA))
        (.app (.app (.val (opAnd01 hC hA)) b0) hasZ))
        (.app (.app (.val (opAnd01 hC hA)) cells) target)).compile
  let ValidProp (b : arith.carrier (.base ⇒ .base)) : Prop :=
    arith.evalNat1 b 0 ≠ 0 ∧
    (∃ i : ANat, arith.evalNat1 b (1 + i) = 0) ∧
    (∀ q : ANat, arith.evalNat1 b (arith.evalApp2 pOfOp b + 2 + q) =
      if aUnpair1 q = 0 then 0
      else if aUnpair1 q ≤ aUnpair1 (arith.evalApp2 pOfOp b) then
        arith.evalNat1 (arith.app jumpOp
          (arith.app (arith.app (arith.app rowOp b) (arith.ofNat (arith.evalApp2 pOfOp b)))
            (arith.ofNat (ExpArith.subM (aUnpair1 q) 1)))) (aUnpair2 q)
      else 0) ∧
    arith.evalNat1 b (arith.evalApp2 pOfOp b + 2 + arith.evalApp2 pOfOp b) ≠ 0
  have hvalid_spec (b : arith.carrier (.base ⇒ .base)) :
      arith.evalApp2 validOp b ≤ 1 ∧ (arith.evalApp2 validOp b = 1 ↔ ValidProp b) := by
    set p : ANat := arith.evalApp2 pOfOp b
    set v0 : ANat := arith.evalNat1 b 0
    set vZ : ANat := arith.evalNat1 (opNot01 hC hA) (arith.evalApp2 E (arith.app tailShift b))
    set vC : ANat := arith.evalNat1 (arith.app allCellsOkOp b) p
    set vT : ANat := arith.evalNat1 b (p + 2 + p)
    set L1 : ANat := arith.toNat (arith.app (arith.app (opAnd01 hC hA)
      (arith.ofNat v0)) (arith.ofNat vZ))
    set L2 : ANat := arith.toNat (arith.app (arith.app (opAnd01 hC hA)
      (arith.ofNat vC)) (arith.ofNat vT))
    have hev : arith.evalApp2 validOp b =
        arith.toNat (arith.app (arith.app (opAnd01 hC hA)
          (arith.ofNat L1)) (arith.ofNat L2)) := by
      simp only [validOp, arith.evalApp2_def, compile_lam, eval_app, eval_val, eval_here]
      have hp_rw : arith.app pOfOp b = arith.ofNat p := (arith.ofNat_toNat _).symm
      have hb0_rw : arith.app b (arith.ofNat 0) = arith.ofNat v0 := (arith.ofNat_toNat _).symm
      have hvZ_rw : arith.app (opNot01 hC hA) (arith.app E (arith.app tailShift b)) =
          arith.ofNat vZ := by
        conv_lhs => rw [← arith.ofNat_toNat (arith.app E (arith.app tailShift b))]
        exact (arith.ofNat_toNat _).symm
      rw [hp_rw, hb0_rw, hvZ_rw, app_opAdd, app_opAdd,
        show arith.app b (arith.ofNat (p + 2 + p)) = arith.ofNat vT from
          (arith.ofNat_toNat _).symm,
        show arith.app (arith.app allCellsOkOp b) (arith.ofNat p) = arith.ofNat vC from
          (arith.ofNat_toNat _).symm,
        show arith.app (arith.app (opAnd01 hC hA) (arith.ofNat v0)) (arith.ofNat vZ) =
          arith.ofNat L1 from (arith.ofNat_toNat _).symm,
        show arith.app (arith.app (opAnd01 hC hA) (arith.ofNat vC)) (arith.ofNat vT) =
          arith.ofNat L2 from (arith.ofNat_toNat _).symm]
    rw [hev]
    refine ⟨toNat_app_opAnd01_le hC hA _ _, (toNat_app_opAnd01_eq_one_iff hC hA _ _).trans ?_⟩
    have hL1 : L1 ≠ 0 ↔ v0 ≠ 0 ∧ vZ ≠ 0 :=
      (⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _),
        fun h1 ↦ h1 ▸ one_ne_zero⟩ : L1 ≠ 0 ↔ L1 = 1).trans (toNat_app_opAnd01_eq_one_iff hC hA _ _)
    have hL2 : L2 ≠ 0 ↔ vC ≠ 0 ∧ vT ≠ 0 :=
      (⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _),
        fun h1 ↦ h1 ▸ one_ne_zero⟩ : L2 ≠ 0 ↔ L2 = 1).trans (toNat_app_opAnd01_eq_one_iff hC hA _ _)
    have hvZ_iff : vZ ≠ 0 ↔ ∃ i : ANat, arith.evalNat1 b (1 + i) = 0 := by
      dsimp only [vZ]
      have hne : arith.evalNat1 (opNot01 hC hA) (arith.evalApp2 E (arith.app tailShift b)) ≠ 0 ↔
          arith.evalNat1 (opNot01 hC hA) (arith.evalApp2 E (arith.app tailShift b)) = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (evalNat1_opNot01_le hC hA _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      rw [hne, evalNat1_opNot01_eq_one_iff, hE.2]
      exact exists_congr fun i ↦ by rw [htailShift_ev]
    have hvC_sp := hallCells_spec b p
    have hvC_iff : vC ≠ 0 ↔ _ :=
      (⟨eq_one_of_le_one_of_ne_zero hvC_sp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩ : vC ≠ 0 ↔ vC = 1).trans
        hvC_sp.2
    rw [hL1, hL2, hvZ_iff, hvC_iff, and_assoc]
  have hvalid_rows {b : arith.carrier (.base ⇒ .base)} (hb : arith.IsBinSeq b) (hv : ValidProp b) :
      ∀ k : ℕ, k ≤ toN (aUnpair1 (arith.evalApp2 pOfOp b)) → ∀ z : ANat,
        arith.evalNat1 b (arith.evalApp2 pOfOp b + 2 + aPair (ofN k) z) =
          ofN ((Set.jump^[k] (∅ : Set ℕ)).indicator 1 (toN z)) := by
    intro k hk
    induction k with
    | zero =>
      intro z
      have hcell := hv.2.2.1 (aPair (ofN 0) z)
      have h0 : ofN 0 = 0 := rfl
      rw [aUnpair1_aPair, ite_eq_left h0] at hcell
      rw [hcell, Function.iterate_zero_apply, Set.indicator_of_notMem (Set.notMem_empty _)]; rfl
    | succ k ih =>
      intro z
      let p : ANat := arith.evalApp2 pOfOp b
      have hk_le : k ≤ toN (aUnpair1 p) := Nat.le_of_succ_le hk
      have hrow_eq : ∀ w : ℕ,
          arith.evalNat1 (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p))
            (arith.ofNat (ofN k))) (ofN w) = 1 ↔
            w ∈ Set.jump^[k] (∅ : Set ℕ) := fun w ↦ by
        rw [hrow_ev, ih hk_le (ofN w), toN_ofN]
        by_cases hw : w ∈ Set.jump^[k] (∅ : Set ℕ)
        · rw [Set.indicator_of_mem hw, Pi.one_apply]; exact ⟨fun _ ↦ hw, fun _ ↦ rfl⟩
        · rw [Set.indicator_of_notMem hw]
          change (0 : ANat) = 1 ↔ _
          exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun h ↦ absurd h hw⟩
      have hset_eq : ({w : ℕ | arith.evalNat1
          (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p)) (arith.ofNat (ofN k)))
          (ofN w) = 1} : Set ℕ) = Set.jump^[k] (∅ : Set ℕ) := Set.ext hrow_eq
      let ks : ANat := ofN (k + 1)
      have hcell := hv.2.2.1 (aPair ks z)
      have hk0 : ks ≠ 0 := fun h0 ↦ Nat.succ_ne_zero k (congrArg toN h0)
      have hk_anat : ks ≤ aUnpair1 p := hk
      have hks_eq : ks = ofN k + 1 := rfl
      have hsub_ks : ExpArith.subM ks 1 = ofN k := by
        rw [hks_eq]; exact ExpArith.add_subM_cancel_right (ofN k) 1
      rw [aUnpair1_aPair, aUnpair2_aPair, ite_eq_right hk0, ite_eq_left hk_anat, hsub_ks] at hcell
      change arith.evalNat1 b (p + 2 + aPair ks z) = _
      rw [hcell, Function.iterate_succ_apply']
      have hj_bin := hjump_bin (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p))
        (arith.ofNat (ofN k))) z
      have hj_iff := hjump_iff (arith.app (arith.app (arith.app rowOp b) (arith.ofNat p))
        (arith.ofNat (ofN k))) z
      rw [hset_eq] at hj_iff
      by_cases hz : toN z ∈ (Set.jump^[k] (∅ : Set ℕ)).jump
      · rw [Set.indicator_of_mem hz, Pi.one_apply, hj_iff.mpr hz]; rfl
      · rw [Set.indicator_of_notMem hz]
        exact eq_zero_of_le_one_of_ne_one hj_bin (mt hj_iff.mp hz)
  have hvalid_unique {b₁ b₂ : arith.carrier (.base ⇒ .base)}
      (hb₁ : arith.IsBinSeq b₁) (hb₂ : arith.IsBinSeq b₂)
      (hv₁ : ValidProp b₁) (hv₂ : ValidProp b₂)
      (hp_eq : arith.evalApp2 pOfOp b₁ = arith.evalApp2 pOfOp b₂) : b₁ = b₂ := by
    set p : ANat := arith.evalApp2 pOfOp b₁
    have hex₁ : ∃ i, arith.evalNat1 (arith.app tailShift b₁) i = 0 := by
      obtain ⟨i, hi⟩ := hv₁.2.1; exact ⟨i, (htailShift_ev b₁ i).trans hi⟩
    have hex₂ : ∃ i, arith.evalNat1 (arith.app tailShift b₂) i = 0 := by
      obtain ⟨i, hi⟩ := hv₂.2.1; exact ⟨i, (htailShift_ev b₂ i).trans hi⟩
    obtain ⟨hp₁_0, hp₁_min⟩ := hμ (arith.app tailShift b₁) hex₁
    obtain ⟨hp₂_0, hp₂_min⟩ := hμ (arith.app tailShift b₂) hex₂
    rw [← hpOf_ev b₁] at hp₁_0 hp₁_min
    rw [← hpOf_ev b₂, ← hp_eq] at hp₂_0 hp₂_min
    rw [htailShift_ev] at hp₁_0 hp₂_0
    refine arith.ext_evalNat1 fun n ↦ ?_
    by_cases hn0 : n = 0
    · rw [hn0, eq_one_of_le_one_of_ne_zero (hb₁ 0) hv₁.1,
        eq_one_of_le_one_of_ne_zero (hb₂ 0) hv₂.1]
    · by_cases hnp : n ≤ p
      · have hn_ge1 : 1 ≤ n := one_le_of_ne_zero hn0
        set nm1 : ANat := ExpArith.subM n 1
        have hn_eq : 1 + nm1 = n := by
          rw [add_comm]; exact ExpArith.subM_add_cancel hn_ge1
        have hi_lt : nm1 < p :=
          lt_of_lt_of_le (by rw [← hn_eq, add_comm]; exact ExpArith.lt_add_one nm1) hnp
        have h1 : arith.evalNat1 b₁ n = 1 := eq_one_of_le_one_of_ne_zero (hb₁ n)
          (hn_eq ▸ (htailShift_ev b₁ nm1) ▸ hp₁_min nm1 hi_lt)
        have h2 : arith.evalNat1 b₂ n = 1 := eq_one_of_le_one_of_ne_zero (hb₂ n)
          (hn_eq ▸ (htailShift_ev b₂ nm1) ▸ hp₂_min nm1 hi_lt)
        rw [h1, h2]
      · by_cases hnp1 : n = p + 1
        · have hn_eq : 1 + p = p + 1 := by ring
          rw [hnp1, ← hn_eq, hp₁_0, hp₂_0]
        · have hq_ge : p + 2 ≤ n := by
            rw [show p + 2 = (p + 1) + 1 by ring]
            exact ExpArith.add_one_le_iff.mpr
              (lt_of_le_of_ne (ExpArith.add_one_le_iff.mpr (not_le.mp hnp)) (Ne.symm hnp1))
          set q : ANat := ExpArith.subM n (p + 2)
          have hnq : n = p + 2 + q := by
            rw [add_comm (p + 2) q, ExpArith.subM_add_cancel hq_ge]
          rw [hnq]
          by_cases hqk : aUnpair1 q = 0
          · have hc₁ := hv₁.2.2.1 q; have hc₂ := hv₂.2.2.1 q
            rw [← hp_eq] at hc₂
            rw [hc₁, hc₂, ite_eq_left hqk, ite_eq_left hqk]
          · by_cases hqd : aUnpair1 q ≤ aUnpair1 p
            · have hqp : aPair (aUnpair1 q) (aUnpair2 q) = q := aPair_aUnpair q
              have hqd_nat : toN (aUnpair1 q) ≤ toN (aUnpair1 p) := hqd
              have hr₁ := hvalid_rows hb₁ hv₁ (toN (aUnpair1 q)) hqd_nat (aUnpair2 q)
              have hr₂ := hvalid_rows hb₂ hv₂ (toN (aUnpair1 q))
                (by rw [← hp_eq]; exact hqd_nat) (aUnpair2 q)
              rw [← hp_eq] at hr₂
              rw [ofN_toN, hqp] at hr₁ hr₂
              exact hr₁.trans hr₂.symm
            · have hc₁ := hv₁.2.2.1 q; have hc₂ := hv₂.2.2.1 q
              rw [← hp_eq] at hc₂
              rw [hc₁, hc₂, ite_eq_right hqk, ite_eq_right hqd,
                ite_eq_right hqk, ite_eq_right hqd]
  let rawG : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| .app (.app (.app (.val (opItePt hC hA)) (.app (.val validOp) .here))
      (.app (.val rawZ) (.app (.val pOfOp) .here)))
      (.app (.val rawShift0) .here)).compile
  have hrawG_split (b : arith.carrier (.base ⇒ .base)) :
      arith.app rawG b =
        if ValidProp b then arith.app rawZ (arith.ofNat (arith.evalApp2 pOfOp b))
        else arith.app rawShift0 b := by
    simp only [rawG, compile_lam, eval_app, eval_val, eval_here]
    have hsp := hvalid_spec b
    have hp_rw : arith.app pOfOp b = arith.ofNat (arith.evalApp2 pOfOp b) :=
      (arith.ofNat_toNat _).symm
    rw [hp_rw]
    by_cases hv : ValidProp b
    · rw [ite_eq_left hv]
      exact app_opItePt_of_ne_zero hC hA
        (by rw [← arith.evalApp2_def, hsp.2.mpr hv]; exact one_ne_zero) _ _
    · rw [ite_eq_right hv]
      exact app_opItePt_of_eq_zero hC hA
        (by rw [← arith.evalApp2_def]; exact eq_zero_of_le_one_of_ne_one hsp.1 (mt hsp.2.mp hv))
        _ _
  have hrawG_bin (b : arith.carrier (.base ⇒ .base)) (hb : arith.IsBinSeq b) :
      arith.IsBinSeq (arith.app rawG b) := by
    rw [hrawG_split]; split_ifs <;> [exact hrawZ_bin _; exact hrawShift0_bin b hb]
  let f : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| .app (.val (toCantorPoint hC hA))
      (.app (.val rawShift0) (.app (.val (fromCantorPoint hC hA)) .here))).compile
  let g : arith.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| .app (.val (toCantorPoint hC hA))
      (.app (.val rawG) (.app (.val (fromCantorPoint hC hA)) .here))).compile
  have hf_app (x : arith.carrier (.base ⇒ .base)) :
      arith.app f x = arith.app (toCantorPoint hC hA)
        (arith.app rawShift0 (arith.app (fromCantorPoint hC hA) x)) := by
    simp only [f, compile_lam, eval_app, eval_val, eval_here]
  have hg_app (w : arith.carrier (.base ⇒ .base)) :
      arith.app g w = arith.app (toCantorPoint hC hA)
        (arith.app rawG (arith.app (fromCantorPoint hC hA) w)) := by
    simp only [g, compile_lam, eval_app, eval_val, eval_here]
  have hfrom_congr {x y : arith.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
      (hxy : X.PointEq x y) :
      arith.app (fromCantorPoint hC hA) x = arith.app (fromCantorPoint hC hA) y := by
    set bx := arith.app (fromCantorPoint hC hA) x
    set by_ := arith.app (fromCantorPoint hC hA) y
    have hbx := isBinSeq_fromCantorPoint hC hA hQF hI0 x
    have hby := isBinSeq_fromCantorPoint hC hA hQF hI0 y
    have hpeq : X.PointEq (arith.app (toCantorPoint hC hA) bx)
        (arith.app (toCantorPoint hC hA) by_) :=
      X.pointEq_trans (isPoint_toCantorPoint hRCA bx) hx (isPoint_toCantorPoint hRCA by_)
        (toCantorPoint_fromCantorPoint_pointEq hRCA hx)
        (X.pointEq_trans hx hy (isPoint_toCantorPoint hRCA by_) hxy
          (X.pointEq_symm (isPoint_toCantorPoint hRCA by_) hy
            (toCantorPoint_fromCantorPoint_pointEq hRCA hy)))
    exact (cantorCSMS_pointEq_toCantorPoint_iff hRCA hbx hby).mp hpeq
  have hf_inj : X.IsInj X f := by
    refine (X.isInj_iff X).mpr ⟨(X.isMap_iff X).mpr
      ⟨(X.mapsPoints_iff X).mpr fun x _ ↦ by rw [hf_app]; exact isPoint_toCantorPoint hRCA _,
        (X.respectsPointEq_iff X).mpr fun x y hx hy hxy ↦ by
          rw [hf_app, hf_app, hfrom_congr hx hy hxy]
          exact X.pointEq_refl (isPoint_toCantorPoint hRCA _)⟩,
      fun x y hx hy hxy ↦ ?_⟩
    set bx := arith.app (fromCantorPoint hC hA) x
    set by_ := arith.app (fromCantorPoint hC hA) y
    have hbx := isBinSeq_fromCantorPoint hC hA hQF hI0 x
    have hby := isBinSeq_fromCantorPoint hC hA hQF hI0 y
    rw [hf_app, hf_app, cantorCSMS_pointEq_toCantorPoint_iff hRCA
      (hrawShift0_bin bx hbx) (hrawShift0_bin by_ hby)] at hxy
    have hb_eq : bx = by_ := arith.ext_evalNat1 fun n ↦ by
      have hn := congrArg (fun s ↦ arith.evalNat1 s (n + 1)) hxy
      change arith.evalNat1 (arith.app rawShift0 bx) (n + 1) =
        arith.evalNat1 (arith.app rawShift0 by_) (n + 1) at hn
      have hn1_ne0 : n + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one n))
      rw [hrawShift0_ev, hrawShift0_ev, ite_eq_right hn1_ne0, ite_eq_right hn1_ne0,
        ExpArith.add_subM_cancel_right] at hn
      exact hn
    exact X.pointEq_trans hx (isPoint_toCantorPoint hRCA bx) hy
      (X.pointEq_symm (isPoint_toCantorPoint hRCA bx) hx
        (toCantorPoint_fromCantorPoint_pointEq hRCA hx))
      (hb_eq ▸ toCantorPoint_fromCantorPoint_pointEq hRCA hy)
  have hg_inj : X.IsInj X g := by
    refine (X.isInj_iff X).mpr ⟨(X.isMap_iff X).mpr
      ⟨(X.mapsPoints_iff X).mpr fun w _ ↦ by rw [hg_app]; exact isPoint_toCantorPoint hRCA _,
        (X.respectsPointEq_iff X).mpr fun w₁ w₂ hw₁ hw₂ hw₁₂ ↦ by
          rw [hg_app, hg_app, hfrom_congr hw₁ hw₂ hw₁₂]
          exact X.pointEq_refl (isPoint_toCantorPoint hRCA _)⟩,
      fun w₁ w₂ hw₁ hw₂ hgw ↦ ?_⟩
    set b₁ := arith.app (fromCantorPoint hC hA) w₁
    set b₂ := arith.app (fromCantorPoint hC hA) w₂
    have hb₁ := isBinSeq_fromCantorPoint hC hA hQF hI0 w₁
    have hb₂ := isBinSeq_fromCantorPoint hC hA hQF hI0 w₂
    rw [hg_app, hg_app, cantorCSMS_pointEq_toCantorPoint_iff hRCA
      (hrawG_bin b₁ hb₁) (hrawG_bin b₂ hb₂)] at hgw
    have hb_eq : b₁ = b₂ := by
      by_cases hv₁ : ValidProp b₁ <;> by_cases hv₂ : ValidProp b₂
      · rw [hrawG_split b₁, ite_eq_left hv₁, hrawG_split b₂, ite_eq_left hv₂] at hgw
        exact hvalid_unique hb₁ hb₂ hv₁ hv₂ (hrawZ_inj hgw)
      · exfalso
        have h0 := congrArg (fun s ↦ arith.evalNat1 s 0) hgw
        change arith.evalNat1 (arith.app rawG b₁) 0 = arith.evalNat1 (arith.app rawG b₂) 0 at h0
        rw [hrawG_split b₁, ite_eq_left hv₁, hrawG_split b₂, ite_eq_right hv₂,
          hrawZ_ev, hrawShift0_ev, ite_eq_left rfl, ite_eq_left rfl] at h0
        exact one_ne_zero h0
      · exfalso
        have h0 := congrArg (fun s ↦ arith.evalNat1 s 0) hgw
        change arith.evalNat1 (arith.app rawG b₁) 0 = arith.evalNat1 (arith.app rawG b₂) 0 at h0
        rw [hrawG_split b₁, ite_eq_right hv₁, hrawG_split b₂, ite_eq_left hv₂,
          hrawShift0_ev, hrawZ_ev, ite_eq_left rfl, ite_eq_left rfl] at h0
        exact zero_ne_one h0
      · rw [hrawG_split b₁, ite_eq_right hv₁, hrawG_split b₂, ite_eq_right hv₂] at hgw
        exact arith.ext_evalNat1 fun n ↦ by
          have hn := congrArg (fun s ↦ arith.evalNat1 s (n + 1)) hgw
          change arith.evalNat1 (arith.app rawShift0 b₁) (n + 1) =
            arith.evalNat1 (arith.app rawShift0 b₂) (n + 1) at hn
          have hn1_ne0 : n + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one n))
          rw [hrawShift0_ev, hrawShift0_ev, ite_eq_right hn1_ne0, ite_eq_right hn1_ne0,
            ExpArith.add_subM_cancel_right] at hn
          exact hn
    exact X.pointEq_trans hw₁ (isPoint_toCantorPoint hRCA b₁) hw₂
      (X.pointEq_symm (isPoint_toCantorPoint hRCA b₁) hw₁
        (toCantorPoint_fromCantorPoint_pointEq hRCA hw₁))
      (hb_eq ▸ toCantorPoint_fromCantorPoint_pointEq hRCA hw₂)
  refine ⟨f, g, hf_inj, hg_inj, ?_⟩
  rintro ⟨H, hH_bij, hH_disj⟩
  obtain ⟨hH_inj, hH_surj0⟩ := (X.isBij_iff X).mp hH_bij
  obtain ⟨hMP_H, hRP_H⟩ := (X.isMap_iff X).mp ((X.isInj_iff X).mp hH_inj).1
  have hH_pt := (X.mapsPoints_iff X).mp hMP_H
  have hH_res := (X.respectsPointEq_iff X).mp hRP_H
  have hH_surj := ((X.isSurj_iff X).mp hH_surj0).2
  let zPt : arith.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| .app (.val (toCantorPoint hC hA)) (.app (.val rawZ) .here)).compile
  have hzPt_app (p : ANat) :
      arith.app zPt (arith.ofNat p) =
        arith.app (toCantorPoint hC hA) (arith.app rawZ (arith.ofNat p)) := by
    simp only [zPt, compile_lam, eval_app, eval_val, eval_here]
  let ψ : arith.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.app (.val (fromCantorPoint hC hA))
      (.app (.val H) (.app (.val zPt) .here))) (.val (arith.ofNat 0))).compile
  have hψ_ev (p : ANat) :
      arith.evalNat1 ψ p =
        arith.evalNat1 (arith.app (fromCantorPoint hC hA)
          (arith.app H (arith.app zPt (arith.ofNat p)))) 0 := by
    conv_lhs => rw [arith.evalNat1_def]
    simp only [ψ, compile_lam, eval_app, eval_val, eval_here, ← arith.evalNat1_def]
  let ωSet : Set ANat := {p : ANat | toN p ∈ Set.omegaJump (∅ : Set ℕ)}
  have hno_omega : ωSet ∉ arith.omegaModel := not_omegaJump_mem_arith_omegaModel
  refine hno_omega (arith.mem_omegaModel_iff.mpr ⟨ψ, fun (p : ANat) ↦ ?_⟩)
  rw [hψ_ev]
  have hz_pt : X.IsPoint (arith.app zPt (arith.ofNat p)) := by
    rw [hzPt_app]; exact isPoint_toCantorPoint hRCA _
  constructor
  · intro hp_mem
    have hp_jump : toN (aUnpair2 p) ∈ Set.jump^[toN (aUnpair1 p)] (∅ : Set ℕ) :=
      (Set.mem_omegaJump (Z := ∅) (p := toN p)).mp hp_mem
    obtain ⟨tab, htab_bin, htab⟩ := exists_arith_jumpTable (toN (aUnpair1 p))
    let bp : arith.carrier (.base ⇒ .base) :=
      (lam hC <|
        .app (.app (.app (.val (opIte01 hC hA)) .here)
          (.app (.app (.app (.val (opIte01 hC hA))
            (.app (.app (.val (opLeInd hA)) .here) (.val (arith.ofNat p))))
            (.val (arith.ofNat 1)))
            (.app (.app (.app (.val (opIte01 hC hA))
              (.app (.app (.val (opEqInd hA)) .here) (.val (arith.ofNat (p + 1)))))
              (.val (arith.ofNat 0)))
              (.app (.val tab)
                (.app (.app (.val (opSub hC hA)) .here) (.val (arith.ofNat (p + 2))))))))
          (.val (arith.ofNat 1))).compile
    have hbp_ev (n : ANat) : arith.evalNat1 bp n =
        if n = 0 then 1
        else if n ≤ p then 1
        else if n = p + 1 then 0
        else arith.evalNat1 tab (ExpArith.subM n (p + 2)) := by
      conv_lhs => rw [arith.evalNat1_def]
      simp only [bp, compile_lam, eval_app, eval_val, eval_here,
        app_opLeInd_b, app_opSub hC hA hQF, app_base_b tab, arith.toNat_ofNat]
      have heq1 : arith.app (arith.app (opEqInd hA) (arith.ofNat n)) (arith.ofNat (p + 1)) =
          arith.ofNat (if n = p + 1 then 1 else 0) :=
        bool_app_eq_ite _ _ (eval_opEqInd_le hA _ _) (eval_opEqInd_eq_one_iff hA _ _)
      simp only [heq1, app_opIte01_b, arith.toNat_ofNat]
      by_cases hn0 : n = 0
      · rw [ite_eq_left hn0, ite_eq_left hn0]
      · rw [ite_eq_right hn0, ite_eq_right hn0]
        by_cases hnp : n ≤ p
        · rw [ite_eq_left hnp, ite_eq_right one_ne_zero, ite_eq_left hnp]
        · rw [ite_eq_right hnp, ite_eq_left rfl, ite_eq_right hnp]
          by_cases hnp1 : n = p + 1
          · rw [ite_eq_left hnp1, ite_eq_right one_ne_zero, ite_eq_left hnp1]
          · rw [ite_eq_right hnp1, ite_eq_left rfl, ite_eq_right hnp1]
    have hbp_bin : arith.IsBinSeq bp := fun n ↦ by
      rw [hbp_ev]; split_ifs <;> [exact le_rfl; exact le_rfl; exact zero_le; exact htab_bin _]
    have hpOf_bp : arith.evalApp2 pOfOp bp = p := by
      have hex_p : arith.evalNat1 (arith.app tailShift bp) p = 0 := by
        rw [htailShift_ev, hbp_ev]
        have h1 : 1 + p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)
        have h2 : ¬ (1 + p ≤ p) := not_le_of_gt (by rw [add_comm]; exact ExpArith.lt_add_one p)
        have h3 : 1 + p = p + 1 := add_comm 1 p
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      obtain ⟨h0, hmin⟩ := hμ (arith.app tailShift bp) ⟨p, hex_p⟩
      rw [← hpOf_ev bp] at h0 hmin
      set p' : ANat := arith.evalApp2 pOfOp bp
      have hnot_lt : ¬ (p' < p) := fun hlt ↦ by
        rw [htailShift_ev, hbp_ev] at h0
        have h1 : 1 + p' ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)
        have h2 : 1 + p' ≤ p := by rw [add_comm]; exact ExpArith.add_one_le_iff.mpr hlt
        rw [ite_eq_right h1, ite_eq_left h2] at h0
        exact one_ne_zero h0
      exact le_antisymm (not_lt.mp fun hgt ↦ hmin p hgt hex_p) (not_lt.mp hnot_lt)
    have hbp_valid : ValidProp bp := by
      refine ⟨by rw [hbp_ev, ite_eq_left rfl]; exact one_ne_zero, ⟨p, ?_⟩, fun q ↦ ?_, ?_⟩
      · rw [hbp_ev]
        have h1 : 1 + p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)
        have h2 : ¬ (1 + p ≤ p) := not_le_of_gt (by rw [add_comm]; exact ExpArith.lt_add_one p)
        have h3 : 1 + p = p + 1 := add_comm 1 p
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      · rw [hpOf_bp, hbp_ev]
        have h1 : p + 2 + q ≠ 0 := add_two_add_ne_zero p q
        have h2 : ¬ (p + 2 + q ≤ p) := not_add_two_add_le p q
        have h3 : p + 2 + q ≠ p + 1 := add_two_add_ne_succ p q
        have hsub : ExpArith.subM (p + 2 + q) (p + 2) = q := by
          rw [add_comm (p + 2) q, ExpArith.add_subM_cancel_right]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hsub]
        by_cases hqk : aUnpair1 q = 0
        · rw [ite_eq_left hqk]
          exact eq_zero_of_le_one_of_ne_one (htab_bin q) fun h1 ↦ (htab q).mp h1 |>.1 hqk
        · rw [ite_eq_right hqk]
          by_cases hqd : aUnpair1 q ≤ aUnpair1 p
          · have hqd_nat : toN (aUnpair1 q) ≤ toN (aUnpair1 p) := hqd
            rw [ite_eq_left hqd]
            have hqk_ge1 : 1 ≤ aUnpair1 q := one_le_of_ne_zero hqk
            have hsucc : toN (aUnpair1 q) = toN (ExpArith.subM (aUnpair1 q) 1) + 1 :=
              (congrArg toN (ExpArith.subM_add_cancel hqk_ge1)).symm
            have hrow_iff (w : ℕ) : arith.evalNat1
                (arith.app (arith.app (arith.app rowOp bp) (arith.ofNat p))
                  (arith.ofNat (ExpArith.subM (aUnpair1 q) 1))) (ofN w) = 1 ↔
                w ∈ Set.jump^[toN (ExpArith.subM (aUnpair1 q) 1)] (∅ : Set ℕ) := by
              rw [hrow_ev, hbp_ev]
              set pairKW := aPair (ExpArith.subM (aUnpair1 q) 1) (ofN w)
              have hw1 : p + 2 + pairKW ≠ 0 := add_two_add_ne_zero p pairKW
              have hw2 : ¬ (p + 2 + pairKW ≤ p) := not_add_two_add_le p pairKW
              have hw3 : p + 2 + pairKW ≠ p + 1 := add_two_add_ne_succ p pairKW
              have hwsub : ExpArith.subM (p + 2 + pairKW) (p + 2) = pairKW := by
                rw [add_comm (p + 2) pairKW, ExpArith.add_subM_cancel_right]
              rw [ite_eq_right hw1, ite_eq_right hw2, ite_eq_right hw3, hwsub, htab pairKW]
              dsimp only [pairKW]
              rw [aUnpair1_aPair, aUnpair2_aPair, toN_ofN]
              by_cases hk1 : ExpArith.subM (aUnpair1 q) 1 = 0
              · rw [congrArg toN hk1]
                exact ⟨fun ⟨hne, _, _⟩ ↦ absurd hk1 hne, fun hm ↦ absurd hm (Set.notMem_empty _)⟩
              · have hk1_le : toN (ExpArith.subM (aUnpair1 q) 1) ≤ toN (aUnpair1 p) :=
                  le_trans (Nat.le_add_right _ 1) (hsucc ▸ hqd_nat)
                exact ⟨fun ⟨_, _, hm⟩ ↦ hm, fun hm ↦ ⟨hk1, hk1_le, hm⟩⟩
            have hset_eq : ({w : ℕ | arith.evalNat1
                (arith.app (arith.app (arith.app rowOp bp) (arith.ofNat p))
                  (arith.ofNat (ExpArith.subM (aUnpair1 q) 1))) (ofN w) = 1} : Set ℕ) =
                Set.jump^[toN (ExpArith.subM (aUnpair1 q) 1)] (∅ : Set ℕ) := Set.ext hrow_iff
            have hj_iff := hjump_iff (arith.app (arith.app (arith.app rowOp bp) (arith.ofNat p))
              (arith.ofNat (ExpArith.subM (aUnpair1 q) 1))) (aUnpair2 q)
            have hj_bin := hjump_bin (arith.app (arith.app (arith.app rowOp bp) (arith.ofNat p))
              (arith.ofNat (ExpArith.subM (aUnpair1 q) 1))) (aUnpair2 q)
            rw [hset_eq] at hj_iff
            have htab_iff : arith.evalNat1 tab q = 1 ↔
                toN (aUnpair2 q) ∈
                  (Set.jump^[toN (ExpArith.subM (aUnpair1 q) 1)] (∅ : Set ℕ)).jump := by
              rw [htab q, hsucc, Function.iterate_succ_apply']
              exact ⟨fun ⟨_, _, hm⟩ ↦ hm, fun hm ↦ ⟨hqk, hsucc ▸ hqd_nat, hm⟩⟩
            by_cases hzm :
                toN (aUnpair2 q) ∈ (Set.jump^[toN (ExpArith.subM (aUnpair1 q) 1)] (∅ : Set ℕ)).jump
            · rw [htab_iff.mpr hzm, hj_iff.mpr hzm]
            · rw [eq_zero_of_le_one_of_ne_one (htab_bin q) (mt htab_iff.mp hzm),
                eq_zero_of_le_one_of_ne_one hj_bin (mt hj_iff.mp hzm)]
          · have hqd_nat : ¬ (toN (aUnpair1 q) ≤ toN (aUnpair1 p)) := hqd
            rw [ite_eq_right hqd]
            exact eq_zero_of_le_one_of_ne_one (htab_bin q) fun h1 ↦ hqd_nat ((htab q).mp h1).2.1
      · rw [hpOf_bp, hbp_ev]
        have h1 : p + 2 + p ≠ 0 := add_two_add_ne_zero p p
        have h2 : ¬ (p + 2 + p ≤ p) := not_add_two_add_le p p
        have h3 : p + 2 + p ≠ p + 1 := add_two_add_ne_succ p p
        have hsub : ExpArith.subM (p + 2 + p) (p + 2) = p := by
          rw [add_comm (p + 2) p, ExpArith.add_subM_cancel_right]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hsub]
        have hp0 : aUnpair1 p ≠ 0 := fun h0 ↦ by
          rw [congrArg toN h0] at hp_jump; exact Set.notMem_empty _ hp_jump
        rw [(htab p).mpr ⟨hp0, le_rfl, hp_jump⟩]
        exact one_ne_zero
    let wp := arith.app (toCantorPoint hC hA) bp
    have hwp_pt : X.IsPoint wp := isPoint_toCantorPoint hRCA bp
    obtain ⟨u, hu_pt, hHu⟩ := hH_surj wp hwp_pt
    have hf_pt := (X.mapsPoints_iff X).mp ((X.isMap_iff X).mp ((X.isInj_iff X).mp hf_inj).1).1
    have hg_pt := (X.mapsPoints_iff X).mp ((X.isMap_iff X).mp ((X.isInj_iff X).mp hg_inj).1).1
    have hnot_fu : ¬ X.PointEq (arith.app H u) (arith.app f u) := by
      intro hfu
      have hfu_wp : X.PointEq (arith.app f u) wp :=
        X.pointEq_trans (hf_pt u hu_pt) (hH_pt u hu_pt) hwp_pt
          (X.pointEq_symm (hH_pt u hu_pt) (hf_pt u hu_pt) hfu) hHu
      have hbu := isBinSeq_fromCantorPoint hC hA hQF hI0 u
      dsimp only [wp] at hfu_wp
      rw [hf_app, cantorCSMS_pointEq_toCantorPoint_iff hRCA
        (hrawShift0_bin _ hbu) hbp_bin] at hfu_wp
      have h0 := congrArg (fun s ↦ arith.evalNat1 s 0) hfu_wp
      change arith.evalNat1 (arith.app rawShift0 _) 0 = arith.evalNat1 bp 0 at h0
      rw [hrawShift0_ev, hbp_ev, ite_eq_left rfl, ite_eq_left rfl] at h0
      exact zero_ne_one h0
    have hgu : X.PointEq (arith.app g (arith.app H u)) u :=
      (hH_disj u hu_pt).resolve_left hnot_fu
    have hgwp_eq : arith.app g wp = arith.app zPt (arith.ofNat p) := by
      rw [hg_app, hzPt_app]
      have hfrom_wp : arith.app (fromCantorPoint hC hA) wp = bp :=
        fromCantorPoint_toCantorPoint hRCA hbp_bin
      rw [hfrom_wp, hrawG_split bp, ite_eq_left hbp_valid, hpOf_bp]
    have hg_res := (X.respectsPointEq_iff X).mp ((X.isMap_iff X).mp ((X.isInj_iff X).mp hg_inj).1).2
    have hu_eq_zp : X.PointEq u (arith.app zPt (arith.ofNat p)) :=
      hgwp_eq ▸ X.pointEq_trans hu_pt (hg_pt _ (hH_pt u hu_pt)) (hg_pt wp hwp_pt)
        (X.pointEq_symm (hg_pt _ (hH_pt u hu_pt)) hu_pt hgu)
        (hg_res _ wp (hH_pt u hu_pt) hwp_pt hHu)
    have hHzp_wp : X.PointEq (arith.app H (arith.app zPt (arith.ofNat p))) wp :=
      X.pointEq_trans (hH_pt _ hz_pt) (hH_pt u hu_pt) hwp_pt
        (hH_res _ u hz_pt hu_pt (X.pointEq_symm hu_pt hz_pt hu_eq_zp)) hHu
    have hfrom_Hzp := hfrom_congr (hH_pt _ hz_pt) hwp_pt hHzp_wp
    have hfrom_wp : arith.app (fromCantorPoint hC hA) wp = bp :=
      fromCantorPoint_toCantorPoint hRCA hbp_bin
    rw [hfrom_Hzp, hfrom_wp, hbp_ev, ite_eq_left rfl]
  · intro hψ1
    rcases hH_disj (arith.app zPt (arith.ofNat p)) hz_pt with hfz | hgz
    · exfalso
      have hfrom_eq := hfrom_congr (hH_pt _ hz_pt)
        (((X.mapsPoints_iff X).mp ((X.isMap_iff X).mp ((X.isInj_iff X).mp hf_inj).1).1) _ hz_pt)
        hfz
      have hbz := isBinSeq_fromCantorPoint hC hA hQF hI0 (arith.app zPt (arith.ofNat p))
      have hfrom_fz : arith.app (fromCantorPoint hC hA)
          (arith.app f (arith.app zPt (arith.ofNat p))) =
          arith.app rawShift0 (arith.app (fromCantorPoint hC hA)
            (arith.app zPt (arith.ofNat p))) := by
        rw [hf_app]; exact fromCantorPoint_toCantorPoint hRCA (hrawShift0_bin _ hbz)
      rw [hfrom_eq, hfrom_fz, hrawShift0_ev, ite_eq_left rfl] at hψ1
      exact zero_ne_one hψ1
    · set w := arith.app H (arith.app zPt (arith.ofNat p))
      set b := arith.app (fromCantorPoint hC hA) w
      have hb : arith.IsBinSeq b := isBinSeq_fromCantorPoint hC hA hQF hI0 w
      rw [hg_app, hzPt_app, cantorCSMS_pointEq_toCantorPoint_iff hRCA
        (hrawG_bin b hb) (hrawZ_bin p)] at hgz
      have hb_valid : ValidProp b := by
        by_contra hnv
        have h0 := congrArg (fun s ↦ arith.evalNat1 s 0) hgz
        change arith.evalNat1 (arith.app rawG b) 0 =
          arith.evalNat1 (arith.app rawZ (arith.ofNat p)) 0 at h0
        rw [hrawG_split b, ite_eq_right hnv, hrawShift0_ev, hrawZ_ev,
          ite_eq_left rfl, ite_eq_left rfl] at h0
        exact zero_ne_one h0
      rw [hrawG_split b, ite_eq_left hb_valid] at hgz
      have hp_eq : arith.evalApp2 pOfOp b = p := hrawZ_inj hgz
      have hrow_p := hvalid_rows hb hb_valid (toN (aUnpair1 p))
        (by rw [hp_eq]) (aUnpair2 p)
      have hpp : aPair (aUnpair1 p) (aUnpair2 p) = p := aPair_aUnpair p
      have hnz := hb_valid.2.2.2
      rw [ofN_toN, hp_eq, hpp] at hrow_p
      rw [hp_eq, hrow_p] at hnz
      by_contra hnot_mem
      have hnot_j : toN (aUnpair2 p) ∉ Set.jump^[toN (aUnpair1 p)] (∅ : Set ℕ) :=
        mt (Set.mem_omegaJump (Z := ∅) (p := toN p)).mpr hnot_mem
      have hnz' : (Set.jump^[toN (aUnpair1 p)] (∅ : Set ℕ)).indicator 1 (toN (aUnpair2 p)) ≠ 0 :=
        fun h0 ↦ hnz (congrArg ofN h0)
      rw [Set.indicator_of_notMem hnot_j] at hnz'
      exact hnz' rfl

/-- `TypeStructure.arith` refutes the unguarded Banach-functional principle on compact Cantor space
$2^{\mathbb{N}}$, even though `TypeStructure.arith` satisfies `IsRCA0Omega` and `ModelsExists2`. -/
theorem not_modelsUnguardedBanachCompact_arith_cantor :
    ¬ ModelsUnguardedBanachCompact (cantorCSMS arith_isRCA0Omega) := by
  rintro ⟨B', hB'⟩
  obtain ⟨f, g, hf, hg, hno⟩ := exists_arith_cantor_inj_without_banachBij
  exact hno ⟨arith.app (arith.app B' f) g, hB' f g hf hg⟩

/-- Public `0`-`sorry` disproof under standard Lean axioms of the literal unguarded statement of
Theorem 7.3 (`main.tex` lines 1562–1566), paired with non-vacuity of all hypotheses on
`TypeStructure.arith`. -/
theorem not_unguarded_thm73 :
    (arith.IsRCA0Omega ∧ arith.ModelsExists2 ∧ (cantorCSMS arith_isRCA0Omega).IsCompact) ∧
    ¬ (∀ M : TypeStructure, M.IsRCA0Omega →
        (M.ModelsExists2 ↔
          ∀ X : CodedCSMS M, X.IsCompact → ModelsUnguardedBanachCompact X)) :=
  ⟨⟨arith_isRCA0Omega, arith_modelsExists2, isCompact_cantorCSMS arith_isRCA0Omega⟩,
    fun hall ↦ not_modelsUnguardedBanachCompact_arith_cantor
      ((hall arith arith_isRCA0Omega).mp arith_modelsExists2
        (cantorCSMS arith_isRCA0Omega) (isCompact_cantorCSMS arith_isRCA0Omega))⟩

end ArithCounterexample

end Papers.arxiv_2303_05355
