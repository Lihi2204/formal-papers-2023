module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLAlgorithm
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.OptionMatch

/-!
# Polynomial-Time Model Checking for `rPCTL` (Theorem 1)

This module proves **Theorem 1** (`theorem:rpctlmodelchecking`, `main.tex:443-446`): the
`rPCTL` model-checking decider `decideRPCTLMC` is computable in polynomial time on multi-tape
Turing machines (`ComputableInPolyTime`), placing `rPCTLModelChecking ∈ Cslib.Complexity.P`.

## Main results

* `Papers.arxiv_2306_05806.decideRPCTLMC_computableInPolyTime`: polynomial-time certificate.
* `Papers.arxiv_2306_05806.rpctlModelChecking_mem_P`: **Theorem 1** (`rPCTL` model-checking
  belongs to `P`).
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra
open scoped Papers.arxiv_2306_05806 RatTable LinearSystemInput LinearSolveResult

section PolyTimeCerts

@[local fun_prop]
private theorem tokens_poly :
    ComputableInPolyTime PCTLFormula.tokens encRPCTLFormula (encList encRPCTLToken) :=
  of_eq fun _ => rfl

attribute [local irreducible] encRat encIntBin encNat encUnary
  encRatDTMC encRPCTLToken encRPCTLFormula encRPCTLMCInstance
  RatTable.enc LinearSystemInput.enc LinearSolveResult.enc

private theorem length_encRat_le_of_prefix_sum {l consumed : List ℚ} {acc : ℚ}
    (hpre : consumed <+: l)
    (hnum : acc.num.natAbs ≤
      consumed.length * (2 ^ (encList encRat l).length) ^ (consumed.length + 1))
    (hden : acc.den ≤ (2 ^ (encList encRat l).length) ^ consumed.length) :
    (encRat acc).length ≤
      3 * ((encList encRat l).length + 1) * ((encList encRat l).length + 1) + 10 := by
  set L := (encList encRat l).length
  have hclen : consumed.length ≤ L :=
    hpre.length_le.trans (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) l)
  have h1 : acc.num.natAbs.size ≤ (L + 1) * (L + 1) + 1 := by
    have hpow : consumed.length * (2 ^ L) ^ (consumed.length + 1) <
        2 ^ ((L + 1) * (L + 1) + 1) := by
      calc consumed.length * (2 ^ L) ^ (consumed.length + 1)
          ≤ L * 2 ^ (L * (L + 1)) := by
            rw [← Nat.pow_mul]
            exact Nat.mul_le_mul hclen (Nat.pow_le_pow_right (by omega)
              (Nat.mul_le_mul_left L (Nat.add_le_add_right hclen 1)))
        _ < 2 ^ L * 2 ^ (L * (L + 1)) := by
            exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by omega))
        _ = 2 ^ (L + L * (L + 1)) := by rw [← Nat.pow_add]
        _ ≤ 2 ^ ((L + 1) * (L + 1) + 1) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact Nat.size_le.mpr (lt_of_le_of_lt hnum hpow)
  have h2 : acc.den.size ≤ L * L + 1 := by
    have hpow : (2 ^ L) ^ consumed.length < 2 ^ (L * L + 1) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_lt_pow_right (by omega) (by nlinarith)
    exact Nat.size_le.mpr (lt_of_le_of_lt hden hpow)
  rw [length_encRat]
  nlinarith

@[local fun_prop]
private theorem ratListSum_poly {α : Type} {encIn : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ratListSum (f a)) encIn encRat := by
  have hbase : ComputableInPolyTime ratListSum (encList encRat) encRat := by
    refine (ComputableInPolyTime.foldlWith_spec
      (encP := encBool) (encA := encRat) (encB := encRat)
      (par := fun _ => false) (list := id) (init := fun _ => 0)
      (step := fun _ acc q => acc + q)
      (.const false) (.id') (.const 0)
      (by fun_prop)
      (fun l consumed acc =>
        acc.num.natAbs ≤
          consumed.length * (2 ^ (encList encRat l).length) ^ (consumed.length + 1) ∧
        acc.den ≤ (2 ^ (encList encRat l).length) ^ consumed.length)
      (fun l => by simp)
      (fun l consumed acc q hpre ⟨hnum, hden⟩ => ?_)
      (size := fun l =>
        3 * ((encList encRat l).length + 1) * ((encList encRat l).length + 1) + 10)
      (by growth_poly)
      (fun l consumed acc hpre ⟨hnum, hden⟩ =>
        length_encRat_le_of_prefix_sum hpre hnum hden)).1
    set L := (encList encRat l).length
    have hq_mem : q ∈ l := hpre.subset (by simp)
    have hq_len : (encRat q).length ≤ L := length_le_encList_of_mem encRat hq_mem
    have hq_num : q.num.natAbs ≤ 2 ^ L :=
      (natAbs_num_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hq_len)
    have hq_den : q.den ≤ 2 ^ L :=
      (den_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hq_len)
    have h1 : (acc + q).num.natAbs ≤ (consumed.length + 1) * (2 ^ L) ^ (consumed.length + 2) := by
      have hadd := Rat.natAbs_num_add_le acc q
      calc (acc + q).num.natAbs
          ≤ acc.num.natAbs * q.den + q.num.natAbs * acc.den := hadd
        _ ≤ (consumed.length * (2 ^ L) ^ (consumed.length + 1)) * 2 ^ L +
              2 ^ L * (2 ^ L) ^ consumed.length :=
            Nat.add_le_add (Nat.mul_le_mul hnum hq_den) (Nat.mul_le_mul hq_num hden)
        _ ≤ consumed.length * (2 ^ L) ^ (consumed.length + 2) +
              1 * (2 ^ L) ^ (consumed.length + 2) := by
            have hpow1 : (2 ^ L) ^ (consumed.length + 1) * 2 ^ L =
                (2 ^ L) ^ (consumed.length + 2) := by rw [← pow_succ]
            have hpow2 : 2 ^ L * (2 ^ L) ^ consumed.length ≤
                (2 ^ L) ^ (consumed.length + 2) := by
              rw [← pow_succ']
              exact Nat.pow_le_pow_right (Nat.one_le_two_pow) (by omega)
            rw [Nat.mul_assoc, hpow1, Nat.one_mul]
            exact Nat.add_le_add_left hpow2 _
        _ = (consumed.length + 1) * (2 ^ L) ^ (consumed.length + 2) := by
            rw [← Nat.add_mul]
    have h2 : (acc + q).den ≤ (2 ^ L) ^ (consumed.length + 1) := by
      calc (acc + q).den ≤ acc.den * q.den := Rat.den_add_le acc q
        _ ≤ (2 ^ L) ^ consumed.length * 2 ^ L := Nat.mul_le_mul hden hq_den
        _ = (2 ^ L) ^ (consumed.length + 1) := by rw [pow_succ]
    simpa only [List.length_append, List.length_singleton] using ⟨h1, h2⟩
  exact hbase.comp hf

@[local fun_prop]
theorem transEntry_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {i j : α → ℕ}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => (M a).transEntry (i a) (j a)) encIn encRat :=
  listGetDWithInput (listGetDWithInput (by fun_prop) hi []) hj 0

@[local fun_prop]
theorem labelAt_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {i p : α → ℕ}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun a => (M a).labelAt (i a) (p a)) encIn encBool :=
  listGetDWithInput (listGetDWithInput (by fun_prop) hi []) hp false

@[local fun_prop]
private theorem boolMatGet_poly {α : Type} {encIn : α ↪ List Bool}
    {R : α → List (List Bool)} {i j : α → ℕ}
    (hR : ComputableInPolyTime R encIn (encList (encList encBool)))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => boolMatGet (R a) (i a) (j a)) encIn encBool :=
  listGetDWithInput (listGetDWithInput hR hi []) hj false

@[local fun_prop]
theorem checkValidDTMC_poly :
    ComputableInPolyTime checkValidDTMC encRatDTMC encBool := by
  have h1 : ComputableInPolyTime (fun M : RatDTMC => decide (0 < M.numStates))
      encRatDTMC encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun M : RatDTMC => decide (M.init < M.numStates))
      encRatDTMC encBool := by fun_prop
  have h3 : ComputableInPolyTime (fun M : RatDTMC => decide (M.trans.length = M.numStates))
      encRatDTMC encBool := by fun_prop
  have h4 : ComputableInPolyTime
      (fun M : RatDTMC => M.trans.all fun r => decide (r.length = M.numStates))
      encRatDTMC encBool :=
    allWithInput (by fun_prop) (by fun_prop)
  have h5 : ComputableInPolyTime
      (fun M : RatDTMC => (List.range M.numStates).all fun i =>
        (List.range M.numStates).all fun j => decide ((0 : ℚ) ≤ M.transEntry i j))
      encRatDTMC encBool :=
    allWithInput (unary_range' (by fun_prop))
      (allWithInput (unary_range' (by fun_prop)) (by fun_prop))
  have h6 : ComputableInPolyTime
      (fun M : RatDTMC => (List.range M.numStates).all fun i =>
        decide (ratListSum ((List.range M.numStates).map fun j => M.transEntry i j) = 1))
      encRatDTMC encBool :=
    allWithInput (unary_range' (by fun_prop))
      (rat_eq' (ratListSum_poly (mapWithInput (unary_range' (by fun_prop)) (by fun_prop)))
        (.const 1))
  have h7 : ComputableInPolyTime (fun M : RatDTMC => decide (M.label.length = M.numStates))
      encRatDTMC encBool := by fun_prop
  have h8 : ComputableInPolyTime
      (fun M : RatDTMC => M.label.all fun r => decide (r.length = M.numAP))
      encRatDTMC encBool :=
    allWithInput (by fun_prop) (by fun_prop)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' h1 h2) h3) h4) h5) h6) h7) h8

@[local fun_prop]
private theorem checkValidToken_poly :
    ComputableInPolyTime (fun p : ℕ × RPCTLToken => checkValidToken p.1 p.2)
      (encPair encUnary encRPCTLToken) encBool := by
  let branch : RPCTLTokenKind → ℕ × RPCTLToken → Bool := fun k q =>
    match k with
    | .atom => decide (q.2.atom < q.1)
    | .probNext | .probEventually | .probAlways =>
        decide ((0 : ℚ) ≤ q.2.lam) && decide (q.2.lam ≤ 1)
    | _ => true
  have h : ComputableInPolyTime (fun p : ℕ × RPCTLToken => branch p.2.kind p)
      (encPair encUnary encRPCTLToken) encBool :=
    finite_cases (input := encPair encUnary encRPCTLToken) (output := encBool)
      (tag := fun p : ℕ × RPCTLToken => p.2.kind) (branch := branch)
      (encRPCTLToken_kind_polyTime (snd _ _)) fun k => by
      cases k <;> dsimp only [branch] <;> fun_prop
  exact h.of_enc_eq fun p => congrArg encBool (by
    rcases p with ⟨n, ⟨k, a, op, lam⟩⟩
    cases k <;> rfl)

@[local fun_prop]
private theorem checkValidFormula_poly :
    ComputableInPolyTime (fun p : ℕ × RPCTLFormula ℕ => checkValidFormula p.1 p.2)
      (encPair encUnary encRPCTLFormula) encBool :=
  allWithInput (tokens_poly.comp (snd _ _))
    (checkValidToken_poly.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))

@[local fun_prop]
private theorem initReachMatrix_poly {α : Type} {encIn : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => initReachMatrix (n a)) encIn (encList (encList encBool)) := by
  have hbase : ComputableInPolyTime initReachMatrix encUnary (encList (encList encBool)) :=
    mapWithInput (unary_range' .id') (mapWithInput (unary_range' (fst _ _)) (by fun_prop))
  exact hbase.comp hn

@[local fun_prop]
private theorem reachStep_poly :
    ComputableInPolyTime (fun p : RatDTMC × List (List Bool) => reachStep p.1 p.2)
      (encPair encRatDTMC (encList (encList encBool))) (encList (encList encBool)) := by
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  have h1 : ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × ℕ) × ℕ => boolMatGet p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatDTMC (encList (encList encBool))) encUnary) encUnary)
      encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × ℕ) × ℕ =>
        (List.range p.1.1.1.numStates).any fun u =>
          boolMatGet p.1.1.2 p.1.2 u && decide ((0 : ℚ) < p.1.1.1.transEntry u p.2))
      (encPair (encPair (encPair encRatDTMC (encList (encList encBool))) encUnary) encUnary)
      encBool :=
    anyWithInput (unary_range' (by fun_prop)) (by fun_prop)
  exact bool_or' h1 h2

private theorem length_encBoolMat_le {n : ℕ} {R : List (List Bool)}
    (hlen : R.length = n) (hrows : ∀ r ∈ R, r.length = n) :
    (encList (encList encBool) R).length ≤ n * (2 * (n * 3) + 1) := by
  refine (length_encList_le (encList encBool) R (b := n * 3) fun r hr => ?_).trans
    (by rw [hlen])
  refine (length_encList_le encBool r (b := 1) fun b _ => by change ([b]).length ≤ 1; simp).trans ?_
  rw [hrows r hr]

@[local fun_prop]
private theorem reachMatrix_poly :
    ComputableInPolyTime reachMatrix encRatDTMC (encList (encList encBool)) := by
  have hnum_le : ∀ M : RatDTMC, M.numStates ≤ (encRatDTMC M).length := fun M => by
    have h := encRatDTMC_numStates_length_le M
    simpa [encUnary_apply] using h
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encRatDTMC) (encA := encUnary) (encB := encList (encList encBool))
    (par := id) (list := fun M => List.range M.numStates)
    (init := fun M => initReachMatrix M.numStates)
    (step := fun M R _ => reachStep M R)
    (.id') (unary_range' (by fun_prop)) (initReachMatrix_poly (by fun_prop))
    (reachStep_poly.comp (fst _ _))
    (fun M _ R => R.length = M.numStates ∧ ∀ r ∈ R, r.length = M.numStates)
    (fun M => initReachMatrix_shape M.numStates)
    (fun M _ R _ _ _ => reachStep_shape M R)
    (size := fun M => (encRatDTMC M).length * (2 * ((encRatDTMC M).length * 3) + 1))
    (by growth_poly)
    (fun M _ R _ ⟨hl, hr⟩ =>
      (length_encBoolMat_le hl hr).trans (by
        have h := hnum_le M
        nlinarith))).1

attribute [local irreducible] reachMatrix

@[local fun_prop]
private theorem inBSCCMask_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {R : α → List (List Bool)}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hR : ComputableInPolyTime R encIn (encList (encList encBool))) :
    ComputableInPolyTime (fun a => inBSCCMask (M a) (R a)) encIn (encList encBool) := by
  have hbase : ComputableInPolyTime (fun p : RatDTMC × List (List Bool) => inBSCCMask p.1 p.2)
      (encPair encRatDTMC (encList (encList encBool))) (encList encBool) :=
    mapWithInput (unary_range' (by fun_prop))
      (allWithInput (unary_range' (by fun_prop)) (by fun_prop))
  exact hbase.comp (hM.prod hR)

@[local fun_prop]
private theorem bsccSubMask_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {R : α → List (List Bool)} {A : α → List Bool}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hR : ComputableInPolyTime R encIn (encList (encList encBool)))
    (hA : ComputableInPolyTime A encIn (encList encBool)) :
    ComputableInPolyTime (fun a => bsccSubMask (M a) (R a) (A a)) encIn (encList encBool) := by
  have hbase : ComputableInPolyTime
      (fun p : (RatDTMC × List (List Bool)) × List Bool => bsccSubMask p.1.1 p.1.2 p.2)
      (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
      (encList encBool) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact bool_and'
      (listGetDWithInput (inBSCCMask_poly (by fun_prop) (by fun_prop)) (by fun_prop) false)
      (allWithInput (unary_range' (by fun_prop))
        (bool_or' (bool_not.comp (by fun_prop))
          (listGetDWithInput (by fun_prop) (by fun_prop) false)))
  exact hbase.comp ((hM.prod hR).prod hA)

@[local fun_prop]
private theorem bsccInterMask_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {R : α → List (List Bool)} {A : α → List Bool}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hR : ComputableInPolyTime R encIn (encList (encList encBool)))
    (hA : ComputableInPolyTime A encIn (encList encBool)) :
    ComputableInPolyTime (fun a => bsccInterMask (M a) (R a) (A a)) encIn (encList encBool) := by
  have hbase : ComputableInPolyTime
      (fun p : (RatDTMC × List (List Bool)) × List Bool => bsccInterMask p.1.1 p.1.2 p.2)
      (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
      (encList encBool) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact bool_and'
      (listGetDWithInput (inBSCCMask_poly (by fun_prop) (by fun_prop)) (by fun_prop) false)
      (anyWithInput (unary_range' (by fun_prop))
        (bool_and' (by fun_prop)
          (listGetDWithInput (by fun_prop) (by fun_prop) false)))
  exact hbase.comp ((hM.prod hR).prod hA)

@[local fun_prop]
private theorem canReachMask_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {R : α → List (List Bool)} {T : α → List Bool}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hR : ComputableInPolyTime R encIn (encList (encList encBool)))
    (hT : ComputableInPolyTime T encIn (encList encBool)) :
    ComputableInPolyTime (fun a => canReachMask (M a) (R a) (T a)) encIn (encList encBool) := by
  have hbase : ComputableInPolyTime
      (fun p : (RatDTMC × List (List Bool)) × List Bool => canReachMask p.1.1 p.1.2 p.2)
      (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
      (encList encBool) :=
    mapWithInput (unary_range' (by fun_prop))
      (anyWithInput (unary_range' (by fun_prop))
        (bool_and' (by fun_prop) (listGetDWithInput (by fun_prop) (by fun_prop) false)))
  exact hbase.comp ((hM.prod hR).prod hT)

@[local fun_prop]
private theorem buildReachSystem_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {R : α → List (List Bool)} {T : α → List Bool}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hR : ComputableInPolyTime R encIn (encList (encList encBool)))
    (hT : ComputableInPolyTime T encIn (encList encBool)) :
    ComputableInPolyTime (fun a => buildReachSystem (M a) (R a) (T a)) encIn
      LinearSystemInput.enc := by
  have hbase : ComputableInPolyTime
      (fun p : (RatDTMC × List (List Bool)) × List Bool => buildReachSystem p.1.1 p.1.2 p.2)
      (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
      LinearSystemInput.enc := by
    have hrows : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool =>
          (List.range p.1.1.numStates).map fun i =>
            if p.2.getD i false || !(canReachMask p.1.1 p.1.2 p.2).getD i false then
              (List.range p.1.1.numStates).map fun j => if i = j then (1 : ℚ) else 0
            else
              (List.range p.1.1.numStates).map fun j =>
                (if i = j then (1 : ℚ) else 0) - p.1.1.transEntry i j)
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList (encList encRat)) := by
      refine mapWithInput (unary_range' (by fun_prop)) ?_
      refine (bool_or' (listGetDWithInput (by fun_prop) (by fun_prop) false)
        (bool_not.comp (listGetDWithInput
          (canReachMask_poly (by fun_prop) (by fun_prop) (by fun_prop))
          (by fun_prop) false))).ite ?_ ?_
      · exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
      · exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
    have hrhs : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool =>
          (List.range p.1.1.numStates).map fun i => if p.2.getD i false then (1 : ℚ) else 0)
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList encRat) :=
      mapWithInput (unary_range' (by fun_prop))
        ((listGetDWithInput (by fun_prop) (by fun_prop) false).ite (.const 1) (.const 0))
    exact LinearSystemInput.enc_mk_polyTime
      (RatTable.enc_mk_polyTime (by fun_prop) (by fun_prop) hrows) hrhs
  exact hbase.comp ((hM.prod hR).prod hT)

@[local fun_prop]
private theorem computeReachProbs_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {R : α → List (List Bool)} {T : α → List Bool}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hR : ComputableInPolyTime R encIn (encList (encList encBool)))
    (hT : ComputableInPolyTime T encIn (encList encBool)) :
    ComputableInPolyTime (fun a => computeReachProbs (M a) (R a) (T a)) encIn (encList encRat) := by
  have hbase : ComputableInPolyTime
      (fun p : (RatDTMC × List (List Bool)) × List Bool => computeReachProbs p.1.1 p.1.2 p.2)
      (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
      (encList encRat) := by
    have hsol : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool =>
          (ratSolve (buildReachSystem p.1.1 p.1.2 p.2)).solution)
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encOption (encList encRat)) :=
      LinearSolveResult.enc_solution_polyTime
        (ratSolve_computableInPolyTime.comp
          (buildReachSystem_poly (by fun_prop) (by fun_prop) (by fun_prop)))
    have hnone : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool =>
          List.replicate p.1.1.numStates (0 : ℚ))
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList encRat) := by fun_prop
    have hopt : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool =>
          Option.elim ((ratSolve (buildReachSystem p.1.1 p.1.2 p.2)).solution)
            (List.replicate p.1.1.numStates (0 : ℚ)) id)
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList encRat) :=
      optionElimWithInput hsol hnone (snd _ _)
    exact hopt.of_enc_eq fun p => congrArg (encList encRat) (by
      change Option.getD ((ratSolve (buildReachSystem p.1.1 p.1.2 p.2)).solution) _ =
        Option.elim ((ratSolve (buildReachSystem p.1.1 p.1.2 p.2)).solution) _ id
      cases (ratSolve (buildReachSystem p.1.1 p.1.2 p.2)).solution <;> rfl)
  exact hbase.comp ((hM.prod hR).prod hT)

attribute [local irreducible] computeReachProbs

@[local fun_prop]
private theorem computeNextProbs_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {T : α → List Bool}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hT : ComputableInPolyTime T encIn (encList encBool)) :
    ComputableInPolyTime (fun a => computeNextProbs (M a) (T a)) encIn (encList encRat) := by
  have hbase : ComputableInPolyTime (fun p : RatDTMC × List Bool => computeNextProbs p.1 p.2)
      (encPair encRatDTMC (encList encBool)) (encList encRat) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    refine ratListSum_poly (mapWithInput (unary_range' (by fun_prop)) ?_)
    exact (listGetDWithInput (by fun_prop) (by fun_prop) false).ite (by fun_prop) (.const 0)
  exact hbase.comp (hM.prod hT)

private theorem computeSafeProbs_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {R : α → List (List Bool)} {A : α → List Bool}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hR : ComputableInPolyTime R encIn (encList (encList encBool)))
    (hA : ComputableInPolyTime A encIn (encList encBool)) :
    ComputableInPolyTime (fun a => computeSafeProbs (M a) (R a) (A a)) encIn (encList encRat) := by
  have hbase : ComputableInPolyTime
      (fun p : (RatDTMC × List (List Bool)) × List Bool => computeSafeProbs p.1.1 p.1.2 p.2)
      (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
      (encList encRat) := by
    have hM0 : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool => p.1.1)
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        encRatDTMC := (fst _ _).comp (fst _ _)
    have hR0 : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool => p.1.2)
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList (encList encBool)) := (snd _ _).comp (fst _ _)
    have hA0 : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool => p.2)
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList encBool) := snd _ _
    have hn0 := encRatDTMC_numStates_polyTime hM0
    have hcomp : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool =>
          (List.range p.1.1.numStates).map fun s => !(p.2.getD s false))
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList encBool) :=
      mapWithInput (unary_range' hn0)
        (bool_not.comp (listGetDWithInput (hA0.comp (fst _ _)) (snd _ _) false))
    have hreach : ComputableInPolyTime
        (fun p : (RatDTMC × List (List Bool)) × List Bool =>
          computeReachProbs p.1.1 p.1.2
            ((List.range p.1.1.numStates).map fun s => !(p.2.getD s false)))
        (encPair (encPair encRatDTMC (encList (encList encBool))) (encList encBool))
        (encList encRat) :=
      computeReachProbs_poly hM0 hR0 hcomp
    exact mapWithInput (unary_range' hn0)
      (rat_sub' (.const 1) (listGetDWithInput (hreach.comp (fst _ _)) (snd _ _) 0))
  exact hbase.comp ((hM.prod hR).prod hA)

attribute [local irreducible] computeSafeProbs

@[local fun_prop]
private theorem compOp_evalRat_poly {α : Type} {encIn : α ↪ List Bool}
    {op : α → CompOp} {p q : α → ℚ}
    (hop : ComputableInPolyTime op encIn encCompOp)
    (hp : ComputableInPolyTime p encIn encRat)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun a => (op a).evalRat (p a) (q a)) encIn encBool := by
  have hbase : ComputableInPolyTime (fun x : CompOp × (ℚ × ℚ) => x.1.evalRat x.2.1 x.2.2)
      (encPair encCompOp (encPair encRat encRat)) encBool :=
    finite_cases (input := encPair encCompOp (encPair encRat encRat)) (output := encBool)
      (tag := fun x : CompOp × (ℚ × ℚ) => x.1)
      (branch := fun c (x : CompOp × (ℚ × ℚ)) => c.evalRat x.2.1 x.2.2) (fst _ _) fun c => by
      cases c <;> simp only [CompOp.evalRat_lt, CompOp.evalRat_le, CompOp.evalRat_eq,
        CompOp.evalRat_ge, CompOp.evalRat_gt] <;> fun_prop
  exact hbase.comp (hop.prod (hp.prod hq))

@[local fun_prop]
private theorem truthVal_bit_poly (k : Fin 4) {α : Type} {encIn : α ↪ List Bool}
    {t : α → TruthVal} (ht : ComputableInPolyTime t encIn encTruthVal) :
    ComputableInPolyTime (fun a => (t a).bit k) encIn encBool :=
  (of_finite (fun v : TruthVal => v.bit k)).comp ht

@[local fun_prop]
private theorem bitMask_poly (k : Fin 4) {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {v : α → List TruthVal}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encTruthVal)) :
    ComputableInPolyTime (fun a => bitMask (n a) (v a) k) encIn (encList encBool) :=
  mapWithInput (unary_range' hn)
    (truthVal_bit_poly k (listGetDWithInput (hv.comp (fst _ _)) (snd _ _) TruthVal.v0000))

@[local fun_prop]
private theorem truthVal_ofBits4_poly {α : Type} {encIn : α ↪ List Bool}
    {b0 b1 b2 b3 : α → Bool}
    (h0 : ComputableInPolyTime b0 encIn encBool)
    (h1 : ComputableInPolyTime b1 encIn encBool)
    (h2 : ComputableInPolyTime b2 encIn encBool)
    (h3 : ComputableInPolyTime b3 encIn encBool) :
    ComputableInPolyTime (fun a =>
      TruthVal.ofBits fun k =>
        match k with
        | ⟨0, _⟩ => b0 a
        | ⟨1, _⟩ => b1 a
        | ⟨2, _⟩ => b2 a
        | ⟨3, _⟩ => b3 a) encIn encTruthVal := by
  have h : ComputableInPolyTime
      (fun a => if b0 a then TruthVal.v1111
        else if b1 a then TruthVal.v0111
        else if b2 a then TruthVal.v0011
        else if b3 a then TruthVal.v0001
        else TruthVal.v0000) encIn encTruthVal :=
    h0.ite (.const TruthVal.v1111)
      (h1.ite (.const TruthVal.v0111)
        (h2.ite (.const TruthVal.v0011)
          (h3.ite (.const TruthVal.v0001) (.const TruthVal.v0000))))
  exact h.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem assembleProbVals_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {op : α → CompOp} {lam : α → ℚ} {p0 p1 p2 p3 : α → List ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hop : ComputableInPolyTime op encIn encCompOp)
    (hlam : ComputableInPolyTime lam encIn encRat)
    (hp0 : ComputableInPolyTime p0 encIn (encList encRat))
    (hp1 : ComputableInPolyTime p1 encIn (encList encRat))
    (hp2 : ComputableInPolyTime p2 encIn (encList encRat))
    (hp3 : ComputableInPolyTime p3 encIn (encList encRat)) :
    ComputableInPolyTime
      (fun a => assembleProbVals (n a) (op a) (lam a) (p0 a) (p1 a) (p2 a) (p3 a))
      encIn (encList encTruthVal) := by
  refine mapWithInput (unary_range' hn) ?_
  exact truthVal_ofBits4_poly
    (compOp_evalRat_poly (hop.comp (fst _ _))
      (listGetDWithInput (hp0.comp (fst _ _)) (snd _ _) 0) (hlam.comp (fst _ _)))
    (compOp_evalRat_poly (hop.comp (fst _ _))
      (listGetDWithInput (hp1.comp (fst _ _)) (snd _ _) 0) (hlam.comp (fst _ _)))
    (compOp_evalRat_poly (hop.comp (fst _ _))
      (listGetDWithInput (hp2.comp (fst _ _)) (snd _ _) 0) (hlam.comp (fst _ _)))
    (compOp_evalRat_poly (hop.comp (fst _ _))
      (listGetDWithInput (hp3.comp (fst _ _)) (snd _ _) 0) (hlam.comp (fst _ _)))

@[local fun_prop]
private theorem listHeadD_poly {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encB)) (d : β) :
    ComputableInPolyTime (fun a => (l a).headD d) encIn encB :=
  (listGetDWithInput hl (.const 0) d).of_enc_eq fun a => congrArg encB (by cases l a <;> rfl)

@[local fun_prop]
private theorem listTail_poly {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun a => (l a).tail) encIn (encList encB) :=
  (listDropWithInput hl (.const 1)).of_enc_eq fun a =>
    congrArg (encList encB) (by cases l a <;> rfl)

@[local fun_prop]
private theorem evalTokenStep_poly :
    ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken =>
        evalTokenStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatDTMC (encList (encList encBool)))
        (encList (encList encTruthVal))) encRPCTLToken)
      (encList (encList encTruthVal)) := by
  let encS := encPair (encPair (encPair encRatDTMC (encList (encList encBool)))
    (encList (encList encTruthVal))) encRPCTLToken
  let encOut := encList (encList encTruthVal)
  let hM : ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken => p.1.1.1)
      encS encRatDTMC := ((fst _ _).comp (fst _ _)).comp (fst _ _)
  let hR : ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken => p.1.1.2)
      encS (encList (encList encBool)) := ((snd _ _).comp (fst _ _)).comp (fst _ _)
  let hstk : ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken => p.1.2)
      encS encOut := (snd _ _).comp (fst _ _)
  let htok : ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken => p.2)
      encS encRPCTLToken := snd _ _
  let hn := encRatDTMC_numStates_polyTime hM
  let hop := encRPCTLToken_op_polyTime htok
  let hlam := encRPCTLToken_lam_polyTime htok
  let hatom := encRPCTLToken_atom_polyTime htok
  let hv1 := listHeadD_poly hstk []
  let htail := listTail_poly hstk
  let hv2 := listHeadD_poly htail []
  let htail2 := listTail_poly htail
  let branch : RPCTLTokenKind →
      (((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken) →
      List (List TruthVal) := fun k q =>
    let M := q.1.1.1
    let R := q.1.1.2
    let stk := q.1.2
    let tok := q.2
    let n := M.numStates
    match k with
    | .atom =>
        ((List.range n).map fun s =>
          if M.labelAt s tok.atom then TruthVal.v1111 else TruthVal.v0000) :: stk
    | .neg =>
        let v := stk.headD []
        ((List.range n).map fun s => TruthVal.rNeg (v.getD s TruthVal.v0000)) :: stk.tail
    | .and =>
        let v1 := stk.headD []
        let v2 := stk.tail.headD []
        ((List.range n).map fun s =>
          TruthVal.rAnd (v1.getD s TruthVal.v0000) (v2.getD s TruthVal.v0000)) ::
          stk.tail.tail
    | .or =>
        let v1 := stk.headD []
        let v2 := stk.tail.headD []
        ((List.range n).map fun s =>
          TruthVal.rOr (v1.getD s TruthVal.v0000) (v2.getD s TruthVal.v0000)) ::
          stk.tail.tail
    | .imp =>
        let v1 := stk.headD []
        let v2 := stk.tail.headD []
        ((List.range n).map fun s =>
          TruthVal.rImp (v1.getD s TruthVal.v0000) (v2.getD s TruthVal.v0000)) ::
          stk.tail.tail
    | .probNext =>
        let v := stk.headD []
        assembleProbVals n tok.op tok.lam
          (computeNextProbs M (bitMask n v 0))
          (computeNextProbs M (bitMask n v 1))
          (computeNextProbs M (bitMask n v 2))
          (computeNextProbs M (bitMask n v 3)) :: stk.tail
    | .probEventually =>
        let v := stk.headD []
        assembleProbVals n tok.op tok.lam
          (computeReachProbs M R (bitMask n v 0))
          (computeReachProbs M R (bitMask n v 1))
          (computeReachProbs M R (bitMask n v 2))
          (computeReachProbs M R (bitMask n v 3)) :: stk.tail
    | .probAlways =>
        let v := stk.headD []
        assembleProbVals n tok.op tok.lam
          (computeSafeProbs M R (bitMask n v 0))
          (computeReachProbs M R (bsccSubMask M R (bitMask n v 1)))
          (computeReachProbs M R (bsccInterMask M R (bitMask n v 2)))
          (computeReachProbs M R (bitMask n v 3)) :: stk.tail
  have h : ComputableInPolyTime
      (fun p : ((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken =>
        branch p.2.kind p)
      encS encOut := by
    refine finite_cases (input := encS) (output := encOut)
      (tag := fun p : ((RatDTMC × List (List Bool)) × List (List TruthVal)) × RPCTLToken =>
        p.2.kind)
      (branch := branch) (encRPCTLToken_kind_polyTime htok) fun k => ?_
    cases k <;> dsimp only [branch]
    · refine cons' ?_ hstk
      refine mapWithInput (unary_range' hn) ?_
      exact (labelAt_poly (hM.comp (fst _ _)) (snd _ _) (hatom.comp (fst _ _))).ite
        (.const TruthVal.v1111) (.const TruthVal.v0000)
    · refine cons' ?_ htail
      refine mapWithInput (unary_range' hn) ?_
      exact (of_finite TruthVal.rNeg).comp
        (listGetDWithInput (hv1.comp (fst _ _)) (snd _ _) TruthVal.v0000)
    · refine cons' ?_ htail2
      refine mapWithInput (unary_range' hn) ?_
      exact (of_finite (fun p : TruthVal × TruthVal => TruthVal.rAnd p.1 p.2)).comp
        ((listGetDWithInput (hv1.comp (fst _ _)) (snd _ _) TruthVal.v0000).prod
          (listGetDWithInput (hv2.comp (fst _ _)) (snd _ _) TruthVal.v0000))
    · refine cons' ?_ htail2
      refine mapWithInput (unary_range' hn) ?_
      exact (of_finite (fun p : TruthVal × TruthVal => TruthVal.rOr p.1 p.2)).comp
        ((listGetDWithInput (hv1.comp (fst _ _)) (snd _ _) TruthVal.v0000).prod
          (listGetDWithInput (hv2.comp (fst _ _)) (snd _ _) TruthVal.v0000))
    · refine cons' ?_ htail2
      refine mapWithInput (unary_range' hn) ?_
      exact (of_finite (fun p : TruthVal × TruthVal => TruthVal.rImp p.1 p.2)).comp
        ((listGetDWithInput (hv1.comp (fst _ _)) (snd _ _) TruthVal.v0000).prod
          (listGetDWithInput (hv2.comp (fst _ _)) (snd _ _) TruthVal.v0000))
    · refine cons' ?_ htail
      exact assembleProbVals_poly hn hop hlam
        (computeNextProbs_poly hM (bitMask_poly 0 hn hv1))
        (computeNextProbs_poly hM (bitMask_poly 1 hn hv1))
        (computeNextProbs_poly hM (bitMask_poly 2 hn hv1))
        (computeNextProbs_poly hM (bitMask_poly 3 hn hv1))
    · refine cons' ?_ htail
      exact assembleProbVals_poly hn hop hlam
        (computeReachProbs_poly hM hR (bitMask_poly 0 hn hv1))
        (computeReachProbs_poly hM hR (bitMask_poly 1 hn hv1))
        (computeReachProbs_poly hM hR (bitMask_poly 2 hn hv1))
        (computeReachProbs_poly hM hR (bitMask_poly 3 hn hv1))
    · refine cons' ?_ htail
      exact assembleProbVals_poly hn hop hlam
        (computeSafeProbs_poly hM hR (bitMask_poly 0 hn hv1))
        (computeReachProbs_poly hM hR (bsccSubMask_poly hM hR (bitMask_poly 1 hn hv1)))
        (computeReachProbs_poly hM hR (bsccInterMask_poly hM hR (bitMask_poly 2 hn hv1)))
        (computeReachProbs_poly hM hR (bitMask_poly 3 hn hv1))
  exact h.of_enc_eq fun p => congrArg encOut (by
    rcases p with ⟨⟨⟨M, R⟩, stk⟩, ⟨k, a, op, lam⟩⟩
    cases k <;> rfl)

private theorem length_encTruthVal_le (t : TruthVal) : (encTruthVal t).length ≤ 5 := by
  change (encFinEnum TruthVal t).length ≤ 5
  have h := length_encFinEnum_lt t
  have hcard : Nat.card TruthVal = 5 := by
    rw [Nat.card_eq_fintype_card]; rfl
  omega

private theorem length_encList_tail_le {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.tail).length ≤ (encList enc l).length := by
  cases l with
  | nil => simp
  | cons a tl =>
    rw [List.tail_cons, encList_cons, List.length_append]
    omega

private theorem length_encList_cons_truthVec_le {n : ℕ} {v : List TruthVal}
    (hv : v.length = n) {stk : List (List TruthVal)} :
    (encList (encList encTruthVal) (v :: stk)).length ≤
      (encList (encList encTruthVal) stk).length + (2 * (n * 11) + 1) := by
  have hv_enc : (encList encTruthVal v).length ≤ n * 11 :=
    (length_encList_le encTruthVal v (b := 5) fun t _ => length_encTruthVal_le t).trans
      (by rw [hv])
  rw [encList_cons, List.length_append, length_frame]
  omega

private theorem evalTokenStep_growth (M : RatDTMC) (R : List (List Bool))
    (stk : List (List TruthVal)) (tok : RPCTLToken) :
    (encList (encList encTruthVal) (evalTokenStep M R stk tok)).length ≤
      (encList (encList encTruthVal) stk).length + (2 * (M.numStates * 11) + 1) := by
  obtain ⟨v, stk', heq, hv, hstk⟩ := evalTokenStep_shape M R stk tok
  rw [heq]
  have hbase := length_encList_cons_truthVec_le hv (stk := stk')
  rcases hstk with rfl | rfl | rfl
  · exact hbase
  · exact hbase.trans (Nat.add_le_add_right (length_encList_tail_le _ stk) _)
  · exact hbase.trans (Nat.add_le_add_right
      ((length_encList_tail_le _ stk.tail).trans (length_encList_tail_le _ stk)) _)

attribute [local irreducible] evalTokenStep

private theorem evalRPCTL_poly :
    ComputableInPolyTime (fun inst : RPCTLMCInstance => evalRPCTL inst.dtmc inst.formula)
      encRPCTLMCInstance (encList encTruthVal) := by
  have hfold : ComputableInPolyTime
      (fun inst : RPCTLMCInstance =>
        inst.formula.tokens.reverse.foldl
          (evalTokenStep inst.dtmc (reachMatrix inst.dtmc)) [])
      encRPCTLMCInstance (encList (encList encTruthVal)) := by
    have hnum_le : ∀ inst : RPCTLMCInstance,
        inst.dtmc.numStates ≤ (encRPCTLMCInstance inst).length := fun inst => by
      have h1 : (encUnary inst.dtmc.numStates).length ≤ (encRatDTMC inst.dtmc).length :=
        encRatDTMC_numStates_length_le inst.dtmc
      have h2 : (encRatDTMC inst.dtmc).length ≤ (encRPCTLMCInstance inst).length :=
        encRPCTLMCInstance_dtmc_length_le inst
      have h3 := h1.trans h2
      simpa [encUnary_apply] using h3
    refine foldlWith_of_bounded_growth
      (encP := encPair encRatDTMC (encList (encList encBool)))
      (encA := encRPCTLToken) (encB := encList (encList encTruthVal))
      (par := fun inst => (inst.dtmc, reachMatrix inst.dtmc))
      (list := fun inst => inst.formula.tokens.reverse)
      (init := fun _ => [])
      (step := fun p stk tok => evalTokenStep p.1 p.2 stk tok)
      ((encRPCTLMCInstance_dtmc_polyTime .id').prod
        (reachMatrix_poly.comp (encRPCTLMCInstance_dtmc_polyTime .id')))
      (listReverseWithInput (tokens_poly.comp (encRPCTLMCInstance_formula_polyTime .id')))
      (.const [])
      evalTokenStep_poly
      (growth := fun inst => 2 * ((encRPCTLMCInstance inst).length * 11) + 1)
      (by growth_poly)
      (fun inst stk tok _ =>
        (evalTokenStep_growth inst.dtmc (reachMatrix inst.dtmc) stk tok).trans (by
          have h := hnum_le inst
          omega))
  exact listHeadD_poly hfold []

/-- `decideRPCTLMC` runs in polynomial time on multi-tape Turing machines. -/
theorem decideRPCTLMC_computableInPolyTime :
    ComputableInPolyTime decideRPCTLMC encRPCTLMCInstance encBool := by
  have hdtmc := encRPCTLMCInstance_dtmc_polyTime .id'
  have hform := encRPCTLMCInstance_formula_polyTime .id'
  refine (bool_and' (checkValidDTMC_poly.comp hdtmc)
    (checkValidFormula_poly.comp ((encRatDTMC_numAP_polyTime hdtmc).prod hform))).ite
    ?_ (.const false)
  have hle : ComputableInPolyTime
      (fun p : TruthVal × TruthVal => decide (p.1 ≤ p.2))
      (encPair encTruthVal encTruthVal) encBool :=
    of_finite _
  exact hle.comp ((encRPCTLMCInstance_threshold_polyTime .id').prod
    (listGetDWithInput evalRPCTL_poly (encRatDTMC_init_polyTime hdtmc) TruthVal.v0000))

end PolyTimeCerts

/-! ### Theorem 1: `rPCTL` Model Checking is in `P` -/

/-- **Theorem 1** (`theorem:rpctlmodelchecking`, `main.tex:443-446`):
The `rPCTL` model-checking problem is decidable in polynomial time (`P`). -/
theorem rpctlModelChecking_mem_P :
    rPCTLModelChecking ∈ Cslib.Complexity.P encRPCTLMCInstance :=
  ⟨decideRPCTLMC, decideRPCTLMC_computableInPolyTime, fun inst =>
    (decideRPCTLMC_eq_true_iff inst).symm⟩

end Papers.arxiv_2306_05806
