module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2311_06582.Presburger
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_06582.Papadimitriou

/-!
# Linear Integer Arithmetic with Sum Cardinalities (`LIA^{card}`) in `NP`

This module formalizes Definition (`main.tex:249-251`) and Proposition `prop:minimal`
(`main.tex:253-255`, Appendix C) of Rodrigo Raya, *Combinatory Array Logic with Sums*
(`arXiv:2311.06582`):

* `LIACardInstance`: formulas `F₀ ∧ ⋀_{i=1}^n u ∈ {x | F_i(x)}^{x_i}` where `F₀, F_i` are
  quantifier-free linear integer arithmetic formulas.
* `LIACardMultiInstance`: multi-target generalization `F₀ ∧ ⋀_{i=1}^n u_i ∈ {x | F_i(x)}^{x_i}`
  (also powering the full generalised-powers-with-sums decision procedure in `SumsDecision.lean`).
* `liaCard_mem_NP` and `liaCardMulti_mem_NP`: membership in `Cslib.Complexity.NP`, verified by
  polynomial-time multi-tape Turing machines via `Cslib.Complexity.mem_NP_of_check`, using
  `semilinear_normal_form`, `poly_generators_for_sums`, and `papadimitriou_small_solution`.
* `fig1_single_dnf_disjunct_counterexample`: counterexample to the single-DNF-disjunct assumption
  in Figure 1 / `main.tex:674` on `(x = 2) ∨ (x = 3)` with `u = 5`, `x₁ = 2`.

## Main definitions

* `Papers.arxiv_2311_06582.SumCardConstraint`
* `Papers.arxiv_2311_06582.LIACardMultiInstance`, `LIACardMultiSat`, `encLIACardMulti`
* `Papers.arxiv_2311_06582.LIACardInstance`, `LIACardSat`, `encLIACard`

## Main results

* `Papers.arxiv_2311_06582.liaCardMulti_mem_NP`
* `Papers.arxiv_2311_06582.liaCard_mem_NP` (Proposition `prop:minimal`, `main.tex:253-255`)
* `Papers.arxiv_2311_06582.fig1_single_dnf_disjunct_counterexample`
-/

public section

namespace Papers.arxiv_2311_06582

open Finset Matrix Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Multi-target `LIA^{card}` instances and verifier -/

/-- One sum-cardinality constraint `u ∈ {y | body(y)}^{x}` referencing variables of an ambient
`QFLIAFormula` `f0` by their unary indices (`uVars` for the coordinates of `u`, `cardVar` for
the cardinality `x`). -/
@[ext]
structure SumCardConstraint where
  /-- Variable indices in `f0` forming the target vector `u`. -/
  uVars : List ℕ
  /-- Variable index in `f0` for the sum cardinality `x`. -/
  cardVar : ℕ
  /-- Quantifier-free LIA formula characterizing the summand set. -/
  body : QFLIAFormula
  deriving DecidableEq, Repr

/-- Canonical binary encoding of a `SumCardConstraint` (variable indices in unary). -/
@[expose] def encSumCardConstraint : SumCardConstraint ↪ List Bool :=
  ⟨fun c => encPair (encPair (encList encUnary) encUnary) encQFLIA ((c.uVars, c.cardVar), c.body),
    fun a b h => by
      have hp := (encPair (encPair (encList encUnary) encUnary) encQFLIA).injective h
      have hp1 := congrArg Prod.fst hp
      exact SumCardConstraint.ext (congrArg Prod.fst hp1) (congrArg Prod.snd hp1)
        (congrArg Prod.snd hp)⟩

/-- Multi-target `LIA^{card}` instance: a quantifier-free LIA formula `f0` over `numVars`
natural-number variables conjoined with sum-cardinality constraints `u_i ∈ {y | F_i(y)}^{x_i}`. -/
@[ext]
structure LIACardMultiInstance where
  /-- Number of variables of `f0` (encoded in unary). -/
  numVars : ℕ
  /-- Ambient quantifier-free LIA formula `F₀`. -/
  f0 : QFLIAFormula
  /-- List of sum-cardinality constraints `u_i ∈ {y | F_i(y)}^{x_i}`. -/
  constraints : List SumCardConstraint
  deriving DecidableEq, Repr

/-- Canonical binary encoding of a `LIACardMultiInstance`. -/
@[expose] def encLIACardMulti : LIACardMultiInstance ↪ List Bool :=
  ⟨fun P =>
      encPair (encPair encUnary encQFLIA) (encList encSumCardConstraint)
        ((P.numVars, P.f0), P.constraints),
    fun a b h => by
      have hp := (encPair (encPair encUnary encQFLIA) (encList encSumCardConstraint)).injective h
      have hp1 := congrArg Prod.fst hp
      exact LIACardMultiInstance.ext (congrArg Prod.fst hp1) (congrArg Prod.snd hp1)
        (congrArg Prod.snd hp)⟩

/-- Helper reading variable index `idx` from `w : Fin n → ℕ` (defaulting to `0` if `idx ≥ n`). -/
@[expose] def lookupFin {n : ℕ} (w : Fin n → ℕ) (idx : ℕ) : ℕ :=
  if h : idx < n then w ⟨idx, h⟩ else 0

private lemma lookupFin_eq_getD_ofFn {n : ℕ} (w : Fin n → ℕ) (idx : ℕ) :
    (List.ofFn w).getD idx 0 = lookupFin w idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  unfold lookupFin
  split_ifs <;> rfl

/-- Satisfiability of a `LIACardMultiInstance`. -/
@[expose] def LIACardMultiSat : Set LIACardMultiInstance :=
  {P | ∃ w : Fin P.numVars → ℕ,
    P.f0.Holds w ∧
    ∀ c ∈ P.constraints,
      (fun k : Fin c.uVars.length => lookupFin w c.uVars[k.1]) ∈
        sumPow {y : Fin c.uVars.length → ℕ | c.body.Holds y} (lookupFin w c.cardVar)}

/-- Certificate type for `LIACardMultiSat`: an assignment `val : List ℕ` for `f0`, and for each
constraint `c`, a list of `(multiplicity, summandVector)` pairs. -/
abbrev LIACardWitness : Type := List ℕ × List (List (ℕ × List ℕ))

/-- Canonical binary encoding of `LIACardWitness`. -/
@[expose] def encLIACardWitness : LIACardWitness ↪ List Bool :=
  encPair (encList encNat) (encList (encList (encPair encNat (encList encNat))))

private def decLIACardWitness : Decoder encLIACardWitness :=
  .pair (.list .nat) (.list (.list (.pair .nat (.list .nat))))

/-- Verify one sum-cardinality constraint `c` against ambient valuation `val` and witness pairs
`pairs : List (ℕ × List ℕ)`. -/
@[expose] def checkOneConstraint (val : List ℕ) (c : SumCardConstraint)
    (pairs : List (ℕ × List ℕ)) : Bool :=
  pairs.all (fun p => decide (p.2.length = c.uVars.length) && c.body.eval p.2) &&
  decide ((pairs.map Prod.fst).sum = val.getD c.cardVar 0) &&
  c.uVars.zipIdx.all (fun uk =>
    decide ((pairs.map fun p => p.1 * p.2.getD uk.2 0).sum = val.getD uk.1 0))

/-- Polynomial-time certificate verifier for `LIACardMultiSat`. -/
@[expose] def checkLIACardMulti (x : LIACardMultiInstance × LIACardWitness) : Bool :=
  let P := x.1
  let val := x.2.1
  let certs := x.2.2
  decide (val.length = P.numVars) &&
  P.f0.eval val &&
  decide (certs.length = P.constraints.length) &&
  (P.constraints.zip certs).all (fun cp => checkOneConstraint val cp.1 cp.2)

/-! ### 2. Soundness of `checkLIACardMulti` -/

private lemma ofFn_getD_eq_self {d : ℕ} {l : List ℕ} (hl : l.length = d) :
    List.ofFn (fun k : Fin d => l.getD k.1 0) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i hi _
  simp only [List.getElem_ofFn]
  exact List.getD_eq_getElem l 0 (by omega)

private lemma checkOneConstraint_sound {n : ℕ} {w : Fin n → ℕ} {c : SumCardConstraint}
    {pairs : List (ℕ × List ℕ)}
    (h : checkOneConstraint (List.ofFn w) c pairs = true) :
    (fun k : Fin c.uVars.length => lookupFin w c.uVars[k.1]) ∈
      sumPow {y : Fin c.uVars.length → ℕ | c.body.Holds y} (lookupFin w c.cardVar) := by
  simp only [checkOneConstraint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbody, hcard⟩, hcoords⟩ := h
  let d := c.uVars.length
  let vecOf (v : List ℕ) : Fin d → ℕ := fun k => v.getD k.1 0
  let allElems : List (Fin d → ℕ) :=
    pairs.flatMap fun p => List.replicate p.1 (vecOf p.2)
  have hall_len : allElems.length = lookupFin w c.cardVar := by
    rw [← lookupFin_eq_getD_ofFn, ← hcard]
    simp [allElems, List.length_flatMap]
  refine ⟨fun r => allElems[r.1]'(by omega), fun r => ?_, fun k => ?_⟩
  · have hmem : allElems[r.1]'(by omega) ∈ allElems := List.getElem_mem (by omega)
    simp only [allElems, List.mem_flatMap, List.mem_replicate] at hmem
    obtain ⟨p, hp, _, heq⟩ := hmem
    change c.body.Holds (allElems[r.1]'(by omega))
    rw [show allElems[r.1]'(by omega) = vecOf p.2 from heq]
    obtain ⟨hlen, hev⟩ := hbody p hp
    have hofFn : List.ofFn (vecOf p.2) = p.2 := ofFn_getD_eq_self hlen
    exact (c.body.eval_ofFn_iff (vecOf p.2)).mp (by rwa [hofFn])
  · have hmem_zip : (c.uVars[k.1], k.1) ∈ c.uVars.zipIdx := by
      have hget : c.uVars.zipIdx[k.1]'(by simp [k.2]) = (c.uVars[k.1], k.1) := by
        simp [List.getElem_zipIdx]
      rw [← hget]
      exact List.getElem_mem (by simp [k.2])
    have hk_eq := hcoords (c.uVars[k.1], k.1) hmem_zip
    have hsum1 : ∑ r : Fin (lookupFin w c.cardVar), (allElems[r.1]'(by omega)) k =
        (allElems.map fun y => y k).sum := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hall_len]); intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_map]
    dsimp only
    rw [hsum1, ← lookupFin_eq_getD_ofFn, ← hk_eq]
    have hflat : ∀ ps : List (ℕ × List ℕ),
        (ps.map fun p => p.1 * p.2.getD k.1 0).sum =
          ((ps.flatMap fun p => List.replicate p.1 (vecOf p.2)).map fun y => y k).sum := by
      intro ps; induction ps with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul, vecOf, ih]
    exact hflat pairs

theorem checkLIACardMulti_sound {P : LIACardMultiInstance} {cert : LIACardWitness}
    (h : checkLIACardMulti (P, cert) = true) : P ∈ LIACardMultiSat := by
  simp only [checkLIACardMulti, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hf0⟩, hclen⟩, hall⟩ := h
  let w : Fin P.numVars → ℕ := fun j => cert.1.getD j.1 0
  have hofFn : List.ofFn w = cert.1 := ofFn_getD_eq_self hlen
  refine ⟨w, (P.f0.eval_ofFn_iff w).mp (by rwa [hofFn]), fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hmem_zip : (P.constraints[i], cert.2[i]'(by omega)) ∈ P.constraints.zip cert.2 := by
    have hget : (P.constraints.zip cert.2)[i]'(by simp [hi, hclen]) =
        (P.constraints[i], cert.2[i]'(by omega)) := by simp [List.getElem_zip]
    rw [← hget]
    exact List.getElem_mem (by simp [hi, hclen])
  have h1 := hall _ hmem_zip
  rw [← hofFn] at h1
  exact checkOneConstraint_sound h1

/-! ### 3. Polynomial-time computability of `checkLIACardMulti` -/

private lemma computableInPolyTime_unpackSCC :
    ComputableInPolyTime (fun c : SumCardConstraint => ((c.uVars, c.cardVar), c.body))
      encSumCardConstraint (encPair (encPair (encList encUnary) encUnary) encQFLIA) :=
  of_eq fun _ => rfl

private lemma computableInPolyTime_scc_uVars :
    ComputableInPolyTime SumCardConstraint.uVars encSumCardConstraint (encList encUnary) :=
  (fst (encList encUnary) encUnary).comp
    ((fst (encPair (encList encUnary) encUnary) encQFLIA).comp computableInPolyTime_unpackSCC)

private lemma computableInPolyTime_scc_cardVar :
    ComputableInPolyTime SumCardConstraint.cardVar encSumCardConstraint encUnary :=
  (snd (encList encUnary) encUnary).comp
    ((fst (encPair (encList encUnary) encUnary) encQFLIA).comp computableInPolyTime_unpackSCC)

private lemma computableInPolyTime_scc_body :
    ComputableInPolyTime SumCardConstraint.body encSumCardConstraint encQFLIA :=
  (snd (encPair (encList encUnary) encUnary) encQFLIA).comp computableInPolyTime_unpackSCC

private lemma computableInPolyTime_checkOneConstraint :
    ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) =>
        checkOneConstraint q.1 q.2.1 q.2.2)
      (encPair (encList encNat)
        (encPair encSumCardConstraint (encList (encPair encNat (encList encNat)))))
      encBool := by
  let encQ := encPair (encList encNat)
    (encPair encSumCardConstraint (encList (encPair encNat (encList encNat))))
  have hval : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.1)
      encQ (encList encNat) := fst _ _
  have hc : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.2.1)
      encQ encSumCardConstraint := (fst _ _).comp (snd _ _)
  have hpairs : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.2.2)
      encQ (encList (encPair encNat (encList encNat))) := (snd _ _).comp (snd _ _)
  have huVars : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.2.1.uVars)
      encQ (encList encUnary) := computableInPolyTime_scc_uVars.comp hc
  have hcardVar : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.2.1.cardVar)
      encQ encUnary := computableInPolyTime_scc_cardVar.comp hc
  have hbody : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.2.1.body)
      encQ encQFLIA := computableInPolyTime_scc_body.comp hc
  -- Part 1: `pairs.all (fun p => decide (p.2.length = c.uVars.length) && c.body.eval p.2)`
  have hpart1 : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) =>
        q.2.2.all (fun p => decide (p.2.length = q.2.1.uVars.length) && q.2.1.body.eval p.2))
      encQ encBool := by
    apply allWithInput hpairs
    have hlenP : ComputableInPolyTime
        (fun x : (List ℕ × (SumCardConstraint × List (ℕ × List ℕ))) × (ℕ × List ℕ) => x.2.2.length)
        (encPair encQ (encPair encNat (encList encNat))) encUnary :=
      (length_list encNat).comp ((snd _ _).comp (snd _ _))
    have hlenU : ComputableInPolyTime
        (fun x : (List ℕ × (SumCardConstraint × List (ℕ × List ℕ))) × (ℕ × List ℕ) =>
          x.1.2.1.uVars.length)
        (encPair encQ (encPair encNat (encList encNat))) encUnary :=
      (length_list encUnary).comp (huVars.comp (fst _ _))
    have heval : ComputableInPolyTime
        (fun x : (List ℕ × (SumCardConstraint × List (ℕ × List ℕ))) × (ℕ × List ℕ) =>
          x.1.2.1.body.eval x.2.2)
        (encPair encQ (encPair encNat (encList encNat))) encBool :=
      computableInPolyTime_evalQFLIA.comp ((hbody.comp (fst _ _)).prod ((snd _ _).comp (snd _ _)))
    exact bool_and' (unary_eq' hlenP hlenU) heval
  -- Part 2: `decide ((pairs.map Prod.fst).sum = val.getD c.cardVar 0)`
  have hpart2 : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) =>
        decide ((q.2.2.map Prod.fst).sum = q.1.getD q.2.1.cardVar 0))
      encQ encBool := by
    have hsum : ComputableInPolyTime
        (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => (q.2.2.map Prod.fst).sum)
        encQ encNat :=
      binary_sum.comp (mapWithInput hpairs ((fst _ _).comp (snd _ _)))
    have hget : ComputableInPolyTime
        (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.1.getD q.2.1.cardVar 0)
        encQ encNat := listGetDWithInput hval hcardVar 0
    exact decide_eq' hsum hget
  -- Part 3: `c.uVars.zipIdx.all (fun uk => decide ((pairs.map fun p => p.1 * p.2.getD uk.2 0).sum =
  -- val.getD uk.1 0))`
  have hpart3 : ComputableInPolyTime
      (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) =>
        q.2.1.uVars.zipIdx.all (fun uk =>
          decide ((q.2.2.map fun p => p.1 * p.2.getD uk.2 0).sum = q.1.getD uk.1 0)))
      encQ encBool := by
    have hzip : ComputableInPolyTime
        (fun q : List ℕ × (SumCardConstraint × List (ℕ × List ℕ)) => q.2.1.uVars.zipIdx)
        encQ (encList (encPair encUnary encUnary)) :=
      (zipIdx encUnary).comp huVars
    apply allWithInput hzip
    let encQU := encPair encQ (encPair encUnary encUnary)
    have hsum : ComputableInPolyTime
        (fun x : (List ℕ × (SumCardConstraint × List (ℕ × List ℕ))) × (ℕ × ℕ) =>
          (x.1.2.2.map fun p => p.1 * p.2.getD x.2.2 0).sum)
        encQU encNat := by
      apply binary_sum.comp
      apply mapWithInput (hpairs.comp (fst _ _))
      have hm : ComputableInPolyTime
          (fun y : ((List ℕ × (SumCardConstraint × List (ℕ × List ℕ))) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
            y.2.1)
          (encPair encQU (encPair encNat (encList encNat))) encNat := (fst _ _).comp (snd _ _)
      have hcoord : ComputableInPolyTime
          (fun y : ((List ℕ × (SumCardConstraint × List (ℕ × List ℕ))) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
            y.2.2.getD y.1.2.2 0)
          (encPair encQU (encPair encNat (encList encNat))) encNat :=
        listGetDWithInput ((snd _ _).comp (snd _ _)) ((snd _ _).comp ((snd _ _).comp (fst _ _))) 0
      exact binary_mul' hm hcoord
    have hget : ComputableInPolyTime
        (fun x : (List ℕ × (SumCardConstraint × List (ℕ × List ℕ))) × (ℕ × ℕ) =>
          x.1.1.getD x.2.1 0)
        encQU encNat :=
      listGetDWithInput (hval.comp (fst _ _)) ((fst _ _).comp (snd _ _)) 0
    exact decide_eq' hsum hget
  exact bool_and' (bool_and' hpart1 hpart2) hpart3

theorem computableInPolyTime_checkLIACardMulti :
    ComputableInPolyTime checkLIACardMulti
      (encPair encLIACardMulti encLIACardWitness) encBool := by
  let encX := encPair encLIACardMulti encLIACardWitness
  have hP : ComputableInPolyTime (fun x : LIACardMultiInstance × LIACardWitness =>
      ((x.1.numVars, x.1.f0), x.1.constraints))
      encX (encPair (encPair encUnary encQFLIA) (encList encSumCardConstraint)) :=
    (of_eq (f := fun P : LIACardMultiInstance => ((P.numVars, P.f0), P.constraints))
      (encIn := encLIACardMulti)
      (encOut := encPair (encPair encUnary encQFLIA) (encList encSumCardConstraint))
      fun _ => rfl).comp (fst _ _)
  have hnumVars :
      ComputableInPolyTime (fun x : LIACardMultiInstance × LIACardWitness => x.1.numVars)
      encX encUnary := (fst _ _).comp ((fst _ _).comp hP)
  have hf0 : ComputableInPolyTime (fun x : LIACardMultiInstance × LIACardWitness => x.1.f0)
      encX encQFLIA := (snd _ _).comp ((fst _ _).comp hP)
  have hcons :
      ComputableInPolyTime (fun x : LIACardMultiInstance × LIACardWitness => x.1.constraints)
      encX (encList encSumCardConstraint) := (snd _ _).comp hP
  have hval : ComputableInPolyTime (fun x : LIACardMultiInstance × LIACardWitness => x.2.1)
      encX (encList encNat) := (fst _ _).comp (snd _ _)
  have hcerts : ComputableInPolyTime (fun x : LIACardMultiInstance × LIACardWitness => x.2.2)
      encX (encList (encList (encPair encNat (encList encNat)))) := (snd _ _).comp (snd _ _)
  have h1 : ComputableInPolyTime
      (fun x : LIACardMultiInstance × LIACardWitness => decide (x.2.1.length = x.1.numVars))
      encX encBool := unary_eq' ((length_list encNat).comp hval) hnumVars
  have h2 : ComputableInPolyTime
      (fun x : LIACardMultiInstance × LIACardWitness => x.1.f0.eval x.2.1)
      encX encBool := computableInPolyTime_evalQFLIA.comp (hf0.prod hval)
  have h3 : ComputableInPolyTime
      (fun x : LIACardMultiInstance × LIACardWitness =>
        decide (x.2.2.length = x.1.constraints.length))
      encX encBool :=
    unary_eq' ((length_list _).comp hcerts) ((length_list _).comp hcons)
  have hzip : ComputableInPolyTime
      (fun x : LIACardMultiInstance × LIACardWitness => x.1.constraints.zip x.2.2)
      encX (encList (encPair encSumCardConstraint (encList (encPair encNat (encList encNat))))) :=
    (zip encSumCardConstraint (encList (encPair encNat (encList encNat)))).comp (hcons.prod hcerts)
  have h4 : ComputableInPolyTime
      (fun x : LIACardMultiInstance × LIACardWitness =>
        (x.1.constraints.zip x.2.2).all fun cp => checkOneConstraint x.2.1 cp.1 cp.2)
      encX encBool :=
    allWith computableInPolyTime_checkOneConstraint hval hzip
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

/-! ### 4. Completeness of `checkLIACardMulti` via Semilinear NF + Carathéodory + Papadimitriou -/

private lemma encLIACardMulti_bounds (P : LIACardMultiInstance) :
    P.numVars ≤ (encLIACardMulti P).length ∧
    (encQFLIA P.f0).length ≤ (encLIACardMulti P).length ∧
    P.constraints.length ≤ (encLIACardMulti P).length ∧
    ∀ c ∈ P.constraints,
      c.uVars.length ≤ (encLIACardMulti P).length ∧
      (encQFLIA c.body).length ≤ (encLIACardMulti P).length := by
  have hL1 : (encPair encUnary encQFLIA (P.numVars, P.f0)).length ≤ (encLIACardMulti P).length :=
    length_le_encPair_left _ _ ((P.numVars, P.f0), P.constraints)
  have hL2 : (encList encSumCardConstraint P.constraints).length ≤ (encLIACardMulti P).length :=
    length_le_encPair_right _ _ ((P.numVars, P.f0), P.constraints)
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · exact (show P.numVars = (encUnary P.numVars).length by simp).le.trans
      ((length_le_encPair_left encUnary encQFLIA (P.numVars, P.f0)).trans hL1)
  · exact (length_le_encPair_right encUnary encQFLIA (P.numVars, P.f0)).trans hL1
  · exact (length_le_length_encList encSumCardConstraint P.constraints).trans hL2
  · have hc_len : (encSumCardConstraint c).length ≤ (encLIACardMulti P).length :=
      (length_le_encList_of_mem encSumCardConstraint hc).trans hL2
    have hc1 := (length_le_encPair_left (encPair (encList encUnary) encUnary) encQFLIA
      ((c.uVars, c.cardVar), c.body)).trans hc_len
    refine ⟨?_, (length_le_encPair_right (encPair (encList encUnary) encUnary) encQFLIA
      ((c.uVars, c.cardVar), c.body)).trans hc_len⟩
    exact (length_le_length_encList encUnary c.uVars).trans
      ((length_le_encPair_left (encList encUnary) encUnary (c.uVars, c.cardVar)).trans hc1)

/-- Explicit polynomial witness length bound for `LIACardMultiSat`. -/
private noncomputable def liaCardWitnessPoly : Polynomial ℕ :=
  let L := Polynomial.X
  let E := 8 * L ^ 2 + 8 * L + 2
  let Q := 2 * (2 * L + 1) * (8 * L ^ 2 + 10 * L + 7)
  let N := 2 * L * (Q + 1) + 1
  let M := L * (L + 2) + 1
  -- Bit bound `Bbits` on every coordinate of `val` and every multiplicity / generator coordinate.
  let abits := Q + E + L + 4
  let Mbits := N + (2 * M + 1) * (M + abits + 1) + 2
  let Ybits := Q + Mbits + E + 4
  -- Certificate size: `val` + `certs` (framed pairs of framed lists).
  let valLen := L * (2 * Ybits + 1)
  let oneVecLen := L * (2 * Ybits + 1)
  let onePairLen := 2 * Ybits + 1 + oneVecLen
  let oneCertLen := (2 * Q) * (2 * onePairLen + 1)
  let certsLen := L * (2 * oneCertLen + 1)
  2 * valLen + 1 + certsLen

private lemma liaCard_size_amax_le (L Q E : ℕ) :
    ((Q + 1) * 2 ^ E + 2 ^ L + 1).size ≤ Q + E + L + 4 := by
  have h1 : (Q + 1) * 2 ^ E ≤ 2 ^ (Q + E + L + 1) := by
    refine (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ L + 1 ≤ 2 ^ (Q + E + L + 1) := by
    have hL : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
      rw [pow_succ, mul_two]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    exact hL.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : 2 ^ (Q + E + L + 1) + 2 ^ (Q + E + L + 1) < 2 ^ (Q + E + L + 4) := by
    calc 2 ^ (Q + E + L + 1) + 2 ^ (Q + E + L + 1) = 2 ^ (Q + E + L + 1) * 2 := by ring
      _ < 2 ^ (Q + E + L + 1) * 2 ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos _)
      _ = 2 ^ (Q + E + L + 4) := by rw [← pow_add]
  exact Nat.size_le.mpr (by omega)

private lemma liaCard_size_prod_le {Q Msol Mbits E : ℕ} (hM : Msol.size ≤ Mbits) :
    ((Q + 1) * (Msol + 1) * 2 ^ E).size ≤ Q + Mbits + E + 4 := by
  have hQ : Q + 1 < 2 ^ (Q + 1) := Nat.lt_two_pow_self
  have hMs : Msol + 1 ≤ 2 ^ Mbits := Nat.size_le.mp hM
  have h1 : (Q + 1) * (Msol + 1) < 2 ^ (Q + 1) * 2 ^ Mbits :=
    (Nat.mul_le_mul_left (Q + 1) hMs).trans_lt
      (Nat.mul_lt_mul_of_pos_right hQ (Nat.two_pow_pos Mbits))
  have h2 : (Q + 1) * (Msol + 1) * 2 ^ E < 2 ^ (Q + Mbits + E + 1) := by
    refine (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos E)).trans_eq ?_
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact Nat.size_le.mpr (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma liaCard_papadimitriou_fintype {R C : Type} [Fintype R] [Fintype C]
    {a : ℕ} (A : Matrix R C ℤ) (b : R → ℤ)
    (hA : ∀ r c, -(a : ℤ) ≤ A r c ∧ A r c ≤ (a : ℤ))
    (hb : ∀ r, -(a : ℤ) ≤ b r ∧ b r ≤ (a : ℤ))
    (hsol : ∃ z : C → ℕ, A *ᵥ (fun c => (z c : ℤ)) = b) :
    ∃ z : C → ℕ, A *ᵥ (fun c => (z c : ℤ)) = b ∧
      ∀ c, z c ≤ Fintype.card C * (Fintype.card R * a) ^ (2 * Fintype.card R + 1) := by
  classical
  let eR := Fintype.equivFin R; let eC := Fintype.equivFin C
  obtain ⟨z₀, hz₀⟩ := hsol
  have hsolFin :
      (A.submatrix eR.symm eC.symm) *ᵥ (fun c => (z₀ (eC.symm c) : ℤ)) = b ∘ eR.symm := by
    ext i; change ∑ j, A (eR.symm i) (eC.symm j) * (z₀ (eC.symm j) : ℤ) = b (eR.symm i)
    rw [eC.symm.sum_comp (fun c => A (eR.symm i) c * (z₀ c : ℤ))]; exact congrFun hz₀ (eR.symm i)
  obtain ⟨zFin, hzFin_eq, hzFin_bd⟩ :=
    (papadimitriou_small_solution (A.submatrix eR.symm eC.symm) (b ∘ eR.symm)
      (fun i j => hA _ _) (fun i => hb _)).mp ⟨fun c => z₀ (eC.symm c), hsolFin⟩
  refine ⟨fun c => zFin (eC c), ?_, fun c => hzFin_bd (eC c)⟩
  ext r; have hi := congrFun hzFin_eq (eR r)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
    Equiv.symm_apply_apply] at hi
  change ∑ c, A r c * (zFin (eC c) : ℤ) = b r
  rw [← eC.symm.sum_comp (fun c => A r c * (zFin (eC c) : ℤ))]
  simp only [Equiv.apply_symm_apply]; exact hi

private structure ConstraintGenData (d : ℕ) where
  I₀ : List ((Fin d → ℕ) × List (Fin d → ℕ))
  I₁ : List (Fin d → ℕ)
  lam : ∀ i : Fin I₀.length, Fin (I₀[i.1]'i.2).2.length → ℕ
  μ : Fin I₁.length → ℕ

private lemma liaCard_constraint_generators {n L : ℕ} (c : SumCardConstraint)
    (w₀ : Fin n → ℕ) (hsc_le : c.uVars.length + (encQFLIA c.body).length ≤ 2 * L)
    (hsat : (fun k : Fin c.uVars.length => lookupFin w₀ c.uVars[k.1]) ∈
      sumPow {y : Fin c.uVars.length → ℕ | c.body.Holds y} (lookupFin w₀ c.cardVar)) :
    let d := c.uVars.length
    let E := semilinearExpPoly.eval (2 * L)
    let Q := polyGenBound.eval (2 * L)
    ∃ g : ConstraintGenData d,
      g.I₀.length ≤ Q ∧
      (g.I₀.map fun p => p.2.length).sum ≤ Q ∧
      g.I₁.length ≤ Q ∧
      (∀ (i : Fin g.I₀.length) (k : Fin d), (g.I₀[i.1]'i.2).1 k ≤ 2 ^ E) ∧
      (∀ (i : Fin g.I₀.length) (j : Fin (g.I₀[i.1]'i.2).2.length) (k : Fin d),
        ((g.I₀[i.1]'i.2).2[j.1]'j.2) k ≤ 2 ^ E) ∧
      (∀ (i : Fin g.I₁.length) (k : Fin d), (g.I₁[i.1]'i.2) k ≤ 2 ^ E) ∧
      (∀ (i : Fin g.I₀.length) (α : Fin (g.I₀[i.1]'i.2).2.length → ℕ),
        c.body.Holds fun k => (g.I₀[i.1]'i.2).1 k +
          ∑ j : Fin (g.I₀[i.1]'i.2).2.length, α j * ((g.I₀[i.1]'i.2).2[j.1]'j.2) k) ∧
      (∀ i : Fin g.I₁.length, c.body.Holds (g.I₁[i.1]'i.2)) ∧
      (∀ k : Fin d, lookupFin w₀ (c.uVars[k.1]'k.2) =
        (∑ i : Fin g.I₀.length, ((g.I₀[i.1]'i.2).1 k +
          ∑ j : Fin (g.I₀[i.1]'i.2).2.length, g.lam i j * ((g.I₀[i.1]'i.2).2[j.1]'j.2) k)) +
        ∑ i : Fin g.I₁.length, g.μ i * (g.I₁[i.1]'i.2) k) ∧
      lookupFin w₀ c.cardVar = g.I₀.length + ∑ i : Fin g.I₁.length, g.μ i := by
  classical
  intro d E Q
  obtain ⟨m, q, a, b, ha_bd, hb_bd, hNF⟩ := semilinear_normal_form d c.body
  obtain ⟨I₀, I₁, J, lam, μ, hI₀_le_J, hJ_le, hI₁_le, hJ_in_I₀, hu, hx⟩ :=
    (poly_generators_for_sums c.body ha_bd hb_bd hNF
      (fun k : Fin d => lookupFin w₀ c.uVars[k.1]) (lookupFin w₀ c.cardVar)).mp hsat
  have hE_mono : semilinearExpPoly.eval (d + (encQFLIA c.body).length) ≤ E := by
    simp only [E, semilinearExpPoly_eval]
    have hsq : (d + (encQFLIA c.body).length) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hsc_le 2
    nlinarith only [hsc_le, hsq]
  have hQ_mono : polyGenBound.eval (d + (encQFLIA c.body).length) ≤ Q := by
    simp only [Q, polyGenBound_eval]
    have hsq : (d + (encQFLIA c.body).length) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hsc_le 2
    have h1 : 2 * (d + (encQFLIA c.body).length + 1) ≤ 2 * (2 * L + 1) := by omega
    have h2 : 2 * (d + (encQFLIA c.body).length) ^ 2 + 5 * (d + (encQFLIA c.body).length) + 7 ≤
        2 * (2 * L) ^ 2 + 5 * (2 * L) + 7 := by nlinarith only [hsc_le, hsq]
    exact Nat.mul_le_mul h1 h2
  let I₀L : List (Fin m) := I₀.toList
  let I₁L : List (Fin m) := I₁.toList
  let perList (i : Fin m) : List (Σ idx : Fin m, Fin (q idx)) :=
    (J.filter fun p => p.1 = i).toList
  let I₀_vecs : List ((Fin d → ℕ) × List (Fin d → ℕ)) :=
    I₀L.map fun i => (a i, (perList i).map fun p => b p.1 p.2)
  let I₁_vecs : List (Fin d → ℕ) := I₁L.map a
  have hI₀_len : I₀_vecs.length = I₀.card := by simp [I₀_vecs, I₀L]
  have hI₁_len : I₁_vecs.length = I₁.card := by simp [I₁_vecs, I₁L]
  have hper_len : ∀ i : Fin I₀_vecs.length,
      (I₀_vecs[i.1]'i.2).2.length = (perList (I₀L[i.1]'(by simpa [I₀_vecs] using i.2))).length := by
    intro i; simp [I₀_vecs]
  let lam₀ : ∀ i : Fin I₀_vecs.length, Fin (I₀_vecs[i.1]'i.2).2.length → ℕ := fun i j =>
    lam ((perList (I₀L[i.1]'(by simpa [I₀_vecs] using i.2)))[j.1]'(by have := hper_len i; omega))
  let μ₀ : Fin I₁_vecs.length → ℕ := fun i => μ (I₁L[i.1]'(by simpa [I₁_vecs] using i.2))
  refine ⟨⟨I₀_vecs, I₁_vecs, lam₀, μ₀⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hI₀_len]; exact (hI₀_le_J.trans hJ_le).trans hQ_mono
  · have hsum_per : (I₀_vecs.map fun p => p.2.length).sum = J.card := by
      have h1 : (I₀_vecs.map fun p => p.2.length).sum =
          ∑ i ∈ I₀, (J.filter fun p => p.1 = i).card := by
        simp only [I₀_vecs, List.map_map, Function.comp_def, List.length_map, perList,
          Finset.length_toList]
        rw [← List.sum_toFinset _ I₀.nodup_toList, Finset.toList_toFinset]
      rw [h1]
      exact (Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) hJ_in_I₀).symm
    rw [hsum_per]; exact hJ_le.trans hQ_mono
  · rw [hI₁_len]; exact hI₁_le.trans hQ_mono
  · intro i k
    have hi : (I₀_vecs[i.1]).1 = a (I₀L[i.1]'(by simpa [I₀_vecs] using i.2)) := by simp [I₀_vecs]
    rw [hi]
    exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (ha_bd _)).trans (Nat.pow_le_pow_right (by omega) hE_mono)
  · intro i j k
    have hj_lt : j.1 < (perList (I₀L[i.1]'(by simpa [I₀_vecs] using i.2))).length :=
      (hper_len i) ▸ j.2
    have hj : ((I₀_vecs[i.1]'i.2).2[j.1]'j.2) =
        b ((perList (I₀L[i.1]'(by simpa [I₀_vecs] using i.2)))[j.1]'hj_lt).1
          ((perList (I₀L[i.1]'(by simpa [I₀_vecs] using i.2)))[j.1]'hj_lt).2 := by
      simp [I₀_vecs]
    change ((I₀_vecs[i.1]'i.2).2[j.1]'j.2) k ≤ 2 ^ E
    rw [hj]
    exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (hb_bd _ _)).trans (Nat.pow_le_pow_right (by omega) hE_mono)
  · intro i k
    have hi : I₁_vecs[i.1] = a (I₁L[i.1]'(by simpa [I₁_vecs] using i.2)) := by simp [I₁_vecs]
    rw [hi]
    exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (ha_bd _)).trans (Nat.pow_le_pow_right (by omega) hE_mono)
  · intro i α
    set idx := I₀L[i.1]'(by simpa [I₀_vecs] using i.2)
    have hplen : (I₀_vecs[i.1]'i.2).2.length = (perList idx).length := hper_len i
    rw [hNF]
    let α' : Fin (q idx) → ℕ := fun t =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (I₀_vecs[i.1]'i.2).2.length =>
        ((perList idx)[j.1]'(hplen ▸ j.2)) = ⟨idx, t⟩), α j
    refine ⟨idx, α', fun k => ?_⟩
    have h1 : (I₀_vecs[i.1]'i.2).1 k = a idx k := by simp [I₀_vecs, idx]
    rw [h1]; congr 1
    have hmaps : ∀ j : Fin (I₀_vecs[i.1]'i.2).2.length,
        ∃ t : Fin (q idx), ((perList idx)[j.1]'(hplen ▸ j.2)) = ⟨idx, t⟩ := by
      intro j
      have hmem : (perList idx)[j.1]'(hplen ▸ j.2) ∈ perList idx := List.getElem_mem _
      have hfilt := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
      cases hp : (perList idx)[j.1]'(hplen ▸ j.2) with
      | mk i1 j1 => simp only [hp] at hfilt; subst hfilt; exact ⟨j1, rfl⟩
    let projT (j : Fin (I₀_vecs[i.1]'i.2).2.length) : Fin (q idx) := (hmaps j).choose
    have hprojT : ∀ j : Fin (I₀_vecs[i.1]'i.2).2.length,
        ((perList idx)[j.1]'(hplen ▸ j.2)) = ⟨idx, projT j⟩ :=
      fun j => (hmaps j).choose_spec
    rw [← Finset.sum_fiberwise_of_maps_to (g := projT)
      (t := (Finset.univ : Finset (Fin (q idx)))) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro t _
    have hfilt_eq : Finset.univ.filter (fun j => projT j = t) =
        Finset.univ.filter (fun j : Fin (I₀_vecs[i.1]'i.2).2.length =>
          ((perList idx)[j.1]'(hplen ▸ j.2)) = ⟨idx, t⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprojT j, Sigma.mk.inj_iff,
        heq_eq_eq, true_and]
    rw [hfilt_eq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j hj
    have hpeq := (Finset.mem_filter.mp hj).2
    have hvec : (I₀_vecs[i.1]'i.2).2[j.1] k = b idx t k := by
      have h2 : (I₀_vecs[i.1]'i.2).2[j.1] =
          b ((perList idx)[j.1]'(hplen ▸ j.2)).1 ((perList idx)[j.1]'(hplen ▸ j.2)).2 := by
        simp [I₀_vecs, idx]
      rw [h2, hpeq]
    rw [hvec]
  · intro i
    have hi : I₁_vecs[i.1] = a (I₁L[i.1]'(by simpa [I₁_vecs] using i.2)) := by simp [I₁_vecs]
    rw [hi, hNF]
    exact ⟨I₁L[i.1]'(by simpa [I₁_vecs] using i.2), 0, fun _ => by simp⟩
  · intro k
    rw [hu k]; congr 1
    · rw [← Finset.toList_toFinset I₀, List.sum_toFinset _ I₀.nodup_toList]
      have hmap : (I₀L.map fun i => a i k +
          ∑ p ∈ J.filter (fun p => p.1 = i), lam p * b p.1 p.2 k).sum =
          ∑ i : Fin I₀_vecs.length, (a (I₀L[i.1]'(by simpa [I₀_vecs] using i.2)) k +
            ∑ p ∈ J.filter (fun p => p.1 = I₀L[i.1]'(by simpa [I₀_vecs] using i.2)),
              lam p * b p.1 p.2 k) := by
        have hlen' : I₀_vecs.length = I₀L.length := by simp [I₀_vecs]
        rw [Fin.sum_univ_def]; congr 1
        apply List.ext_getElem (by simp [hlen']); intro idx h1 h2; simp
      rw [hmap]
      apply Finset.sum_congr rfl; intro i _
      set idx := I₀L[i.1]'(by simpa [I₀_vecs] using i.2)
      have h1 : (I₀_vecs[i.1]'i.2).1 k = a idx k := by simp [I₀_vecs, idx]
      rw [h1]; congr 1
      rw [← Finset.toList_toFinset (J.filter fun p => p.1 = idx),
        List.sum_toFinset _ (Finset.nodup_toList _), ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp [I₀_vecs, idx, perList]); intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_ofFn, Fin.val_mk, lam₀]
      congr 1
      have hrow : ((I₀_vecs[i.1]'i.2).2[j]'(by simpa using hj2)) =
          b ((perList idx)[j]'(by simpa [perList] using hj1)).1
            ((perList idx)[j]'(by simpa [perList] using hj1)).2 := by
        simp [I₀_vecs, idx]
      exact (congrFun hrow k).symm
    · rw [← Finset.toList_toFinset I₁, List.sum_toFinset _ I₁.nodup_toList, Fin.sum_univ_def]
      congr 1; apply List.ext_getElem (by simp [I₁_vecs, I₁L]); intro j hj1 hj2
      simp [μ₀, I₁_vecs, I₁L]
  · rw [hx, hI₀_len]; congr 1
    rw [← Finset.toList_toFinset I₁, List.sum_toFinset _ I₁.nodup_toList, Fin.sum_univ_def]
    congr 1; apply List.ext_getElem (by simp [I₁_vecs, I₁L]); intro j hj1 hj2
    simp [μ₀, I₁_vecs, I₁L]

private lemma liaCard_msol_size_le {nCol nRow N M L Q E : ℕ}
    (hCol : nCol ≤ N) (hRow : nRow ≤ M) :
    (nCol * (nRow * ((Q + 1) * 2 ^ E + 2 ^ L + 1)) ^ (2 * nRow + 1)).size ≤
      N + (2 * M + 1) * (M + (Q + E + L + 4) + 1) + 2 := by
  have hamax : ((Q + 1) * 2 ^ E + 2 ^ L + 1).size ≤ Q + E + L + 4 := liaCard_size_amax_le L Q E
  set amax := (Q + 1) * 2 ^ E + 2 ^ L + 1
  nlinarith only [Nat.size_mul_le nCol ((nRow * amax) ^ (2 * nRow + 1)),
    Nat.size_pow_le (nRow * amax) (2 * nRow + 1), Nat.size_mul_le nRow amax,
    (Nat.size_le_self nCol).trans hCol, (Nat.size_le_self nRow).trans hRow, hRow, hamax]

private lemma liaCard_papadimitriou_shrink {P : LIACardMultiInstance}
    (C₀ : List LinearIneq) (w₀ : Fin P.numVars → ℕ)
    (I₀V : ∀ r : Fin P.constraints.length,
      List ((Fin (P.constraints[r.1]'r.2).uVars.length → ℕ) ×
        List (Fin (P.constraints[r.1]'r.2).uVars.length → ℕ)))
    (I₁V : ∀ r : Fin P.constraints.length,
      List (Fin (P.constraints[r.1]'r.2).uVars.length → ℕ))
    (lam₀ : ∀ r : Fin P.constraints.length, ∀ i : Fin (I₀V r).length,
      Fin ((I₀V r)[i.1]'i.2).2.length → ℕ)
    (μ₀ : ∀ r : Fin P.constraints.length, Fin (I₁V r).length → ℕ)
    (hC₀_mem : C₀ ∈ P.f0.dnfBranches)
    (hC₀_holds : ∀ ineq ∈ C₀, ineq.Holds w₀)
    (hI₀_len : ∀ r : Fin P.constraints.length,
      (I₀V r).length ≤ polyGenBound.eval (2 * (encLIACardMulti P).length))
    (hI₀_per : ∀ r : Fin P.constraints.length, ((I₀V r).map fun p => p.2.length).sum ≤
      polyGenBound.eval (2 * (encLIACardMulti P).length))
    (hI₁_len : ∀ r : Fin P.constraints.length,
      (I₁V r).length ≤ polyGenBound.eval (2 * (encLIACardMulti P).length))
    (hI₀_a : ∀ (r : Fin P.constraints.length) (i : Fin (I₀V r).length)
      (k : Fin (P.constraints[r.1]'r.2).uVars.length),
      ((I₀V r)[i.1]'i.2).1 k ≤ 2 ^ semilinearExpPoly.eval (2 * (encLIACardMulti P).length))
    (hI₀_b : ∀ (r : Fin P.constraints.length) (i : Fin (I₀V r).length)
      (j : Fin ((I₀V r)[i.1]'i.2).2.length) (k : Fin (P.constraints[r.1]'r.2).uVars.length),
      (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k ≤
        2 ^ semilinearExpPoly.eval (2 * (encLIACardMulti P).length))
    (hI₁_a : ∀ (r : Fin P.constraints.length) (i : Fin (I₁V r).length)
      (k : Fin (P.constraints[r.1]'r.2).uVars.length),
      ((I₁V r)[i.1]'i.2) k ≤ 2 ^ semilinearExpPoly.eval (2 * (encLIACardMulti P).length))
    (hu₀ : ∀ (r : Fin P.constraints.length) (k : Fin (P.constraints[r.1]'r.2).uVars.length),
      lookupFin w₀ ((P.constraints[r.1]'r.2).uVars[k.1]'k.2) =
      (∑ i : Fin (I₀V r).length, (((I₀V r)[i.1]'i.2).1 k +
        ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length, lam₀ r i j * (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k)) +
      ∑ i : Fin (I₁V r).length, μ₀ r i * ((I₁V r)[i.1]'i.2) k)
    (hx₀ : ∀ r : Fin P.constraints.length, lookupFin w₀ (P.constraints[r.1]'r.2).cardVar =
      (I₀V r).length + ∑ i : Fin (I₁V r).length, μ₀ r i) :
    let L := (encLIACardMulti P).length
    let E := semilinearExpPoly.eval (2 * L)
    let Q := polyGenBound.eval (2 * L)
    let N := 2 * L * (Q + 1) + 1
    let M := L * (L + 2) + 1
    let Mbits := N + (2 * M + 1) * (M + (Q + E + L + 4) + 1) + 2
    ∃ (wStar : Fin P.numVars → ℕ)
      (lamStar : ∀ r : Fin P.constraints.length, ∀ i : Fin (I₀V r).length,
        Fin ((I₀V r)[i.1]'i.2).2.length → ℕ)
      (μStar : ∀ r : Fin P.constraints.length, Fin (I₁V r).length → ℕ)
      (Msol : ℕ),
      Msol.size ≤ Mbits ∧
      (∀ j : Fin P.numVars, wStar j ≤ Msol) ∧
      (∀ (r : Fin P.constraints.length) (i : Fin (I₀V r).length)
        (j : Fin ((I₀V r)[i.1]'i.2).2.length), lamStar r i j ≤ Msol) ∧
      (∀ (r : Fin P.constraints.length) (i : Fin (I₁V r).length), μStar r i ≤ Msol) ∧
      (∀ ineq ∈ C₀, ineq.Holds wStar) ∧
      (∀ (r : Fin P.constraints.length) (k : Fin (P.constraints[r.1]'r.2).uVars.length),
        lookupFin wStar ((P.constraints[r.1]'r.2).uVars[k.1]'k.2) =
        (∑ i : Fin (I₀V r).length, (((I₀V r)[i.1]'i.2).1 k +
          ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
            lamStar r i j * (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k)) +
        ∑ i : Fin (I₁V r).length, μStar r i * ((I₁V r)[i.1]'i.2) k) ∧
      (∀ r : Fin P.constraints.length, lookupFin wStar (P.constraints[r.1]'r.2).cardVar =
        (I₀V r).length + ∑ i : Fin (I₁V r).length, μStar r i) := by
  classical
  intro L E Q N M Mbits
  obtain ⟨hnumVars_le, hf0_le, hcons_le, hc_bds⟩ := encLIACardMulti_bounds P
  have hC₀_len : C₀.length ≤ L := (P.f0.dnfBranches_length_le C₀ hC₀_mem).trans hf0_le
  let Col :=
    (Fin P.numVars ⊕ Fin C₀.length) ⊕
    ((Σ r : Fin P.constraints.length, Σ i : Fin (I₀V r).length, Fin ((I₀V r)[i.1]'i.2).2.length) ⊕
     (Σ r : Fin P.constraints.length, Fin (I₁V r).length))
  let Row :=
    Fin C₀.length ⊕
    (Σ r : Fin P.constraints.length, Fin (P.constraints[r.1]'r.2).uVars.length) ⊕
    Fin P.constraints.length
  let A : Matrix Row Col ℤ := fun row col =>
    match row with
    | .inl s => match col with
      | .inl (.inl j) => (C₀[s.1]'s.2).coeffs.getD j.1 0
      | .inl (.inr s') => if s = s' then 1 else 0
      | _ => 0
    | .inr (.inl ⟨r, k⟩) => match col with
      | .inl (.inl j) => if (P.constraints[r.1]'r.2).uVars[k.1]'k.2 = j.1 then -1 else 0
      | .inr (.inl ⟨r', i, j⟩) =>
          if hr : r = r' then ((((I₀V r')[i.1]'i.2).2[j.1]'j.2) (hr ▸ k) : ℤ) else 0
      | .inr (.inr ⟨r', i⟩) => if hr : r = r' then (((I₁V r')[i.1]'i.2) (hr ▸ k) : ℤ) else 0
      | _ => 0
    | .inr (.inr r) => match col with
      | .inl (.inl j) => if (P.constraints[r.1]'r.2).cardVar = j.1 then -1 else 0
      | .inr (.inr ⟨r', _⟩) => if r = r' then 1 else 0
      | _ => 0
  let rhs : Row → ℤ := fun row =>
    match row with
    | .inl s => (C₀[s.1]'s.2).rhs
    | .inr (.inl ⟨r, k⟩) => -((∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).1 k : ℕ) : ℤ)
    | .inr (.inr r) => -((I₀V r).length : ℤ)
  let z₀ : Col → ℕ := fun col =>
    match col with
    | .inl (.inl j) => w₀ j
    | .inl (.inr s) =>
        ((C₀[s.1]'s.2).rhs -
          ∑ j : Fin P.numVars, (C₀[s.1]'s.2).coeffs.getD j.1 0 * (w₀ j : ℤ)).toNat
    | .inr (.inl ⟨r, i, j⟩) => lam₀ r i j
    | .inr (.inr ⟨r, i⟩) => μ₀ r i
  have hsum_col : ∀ f : Col → ℤ, ∑ c : Col, f c =
      (∑ j, f (.inl (.inl j))) + (∑ s, f (.inl (.inr s))) +
      ((∑ p, f (.inr (.inl p))) + (∑ p, f (.inr (.inr p)))) := fun f => by
    simp only [Col, Fintype.sum_sum_type]
  have hlookup_sum : ∀ (w : Fin P.numVars → ℕ) (v : ℕ),
      (∑ j : Fin P.numVars, (if v = j.1 then (-1 : ℤ) else 0) * (w j : ℤ)) =
        -(lookupFin w v : ℤ) := fun w v => by
    unfold lookupFin; split_ifs with hlt
    · rw [Finset.sum_eq_single (⟨v, hlt⟩ : Fin P.numVars)]
      · simp only [↓reduceIte, neg_one_mul]
      · intro j _ hne
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hne
        · exact zero_mul _
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero; intro j _
      split_ifs with h
      · exact absurd (h ▸ j.2) hlt
      · exact zero_mul _
  have hA_c0 : ∀ (z : Col → ℕ) (s : Fin C₀.length),
      (A *ᵥ fun c => (z c : ℤ)) (.inl s) =
        (∑ j : Fin P.numVars, (C₀[s.1]'s.2).coeffs.getD j.1 0 * (z (.inl (.inl j)) : ℤ)) +
        (z (.inl (.inr s)) : ℤ) := fun z s => by
    rw [Matrix.mulVec, dotProduct, hsum_col]; dsimp only [A]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    congr 1; rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, one_mul]
    · intro s' _ hne
      split_ifs with h
      · exact absurd h.symm hne
      · exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ s) h
  have hA_u : ∀ (z : Col → ℕ) (r : Fin P.constraints.length)
      (k : Fin (P.constraints[r.1]'r.2).uVars.length),
      (A *ᵥ fun c => (z c : ℤ)) (.inr (.inl ⟨r, k⟩)) =
        -(lookupFin (fun j => z (.inl (.inl j))) ((P.constraints[r.1]'r.2).uVars[k.1]'k.2) : ℤ) +
        ((∑ i : Fin (I₀V r).length, ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
          (z (.inr (.inl ⟨r, i, j⟩)) : ℤ) * ((((I₀V r)[i.1]'i.2).2[j.1]'j.2) k : ℤ)) +
         (∑ i : Fin (I₁V r).length,
           (z (.inr (.inr ⟨r, i⟩)) : ℤ) * (((I₁V r)[i.1]'i.2) k : ℤ))) := by
    intro z r k; rw [Matrix.mulVec, dotProduct, hsum_col]; dsimp only [A]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [hlookup_sum (fun j => z (.inl (.inl j))) ((P.constraints[r.1]'r.2).uVars[k.1]'k.2)]
    congr 1; congr 1
    · rw [Fintype.sum_sigma, Finset.sum_eq_single r]
      · rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        simp only [↓reduceDIte]; exact mul_comm _ _
      · intro r' _ hne; apply Finset.sum_eq_zero; intro p _
        split_ifs with h
        · exact absurd h.symm hne
        · exact zero_mul _
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [Fintype.sum_sigma, Finset.sum_eq_single r]
      · apply Finset.sum_congr rfl; intro i _
        simp only [↓reduceDIte]; exact mul_comm _ _
      · intro r' _ hne; apply Finset.sum_eq_zero; intro i _
        split_ifs with h
        · exact absurd h.symm hne
        · exact zero_mul _
      · intro h; exact absurd (Finset.mem_univ r) h
  have hA_card : ∀ (z : Col → ℕ) (r : Fin P.constraints.length),
      (A *ᵥ fun c => (z c : ℤ)) (.inr (.inr r)) =
        -(lookupFin (fun j => z (.inl (.inl j))) (P.constraints[r.1]'r.2).cardVar : ℤ) +
        (∑ i : Fin (I₁V r).length, (z (.inr (.inr ⟨r, i⟩)) : ℤ)) := by
    intro z r; rw [Matrix.mulVec, dotProduct, hsum_col]; dsimp only [A]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [hlookup_sum (fun j => z (.inl (.inl j))) (P.constraints[r.1]'r.2).cardVar]
    congr 1; rw [Fintype.sum_sigma, Finset.sum_eq_single r]
    · apply Finset.sum_congr rfl; intro i _
      simp only [↓reduceIte, one_mul]
    · intro r' _ hne; apply Finset.sum_eq_zero; intro i _
      split_ifs with h
      · exact absurd h.symm hne
      · exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ r) h
  have hAz₀ : A *ᵥ (fun c => (z₀ c : ℤ)) = rhs := by
    ext row; rcases row with s | ⟨r, k⟩ | r
    · rw [hA_c0]
      have hsl :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (hC₀_holds (C₀[s.1]'s.2) (List.getElem_mem s.2)))
      dsimp only [z₀, rhs] at hsl ⊢; linarith only [hsl]
    · rw [hA_u]
      have huZ : (lookupFin w₀ ((P.constraints[r.1]'r.2).uVars[k.1]'k.2) : ℤ) =
          ((∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).1 k : ℕ) : ℤ) +
          (∑ i : Fin (I₀V r).length, ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
            (lam₀ r i j : ℤ) * ((((I₀V r)[i.1]'i.2).2[j.1]'j.2) k : ℤ)) +
          (∑ i : Fin (I₁V r).length, (μ₀ r i : ℤ) * (((I₁V r)[i.1]'i.2) k : ℤ)) := by
        have h1 : lookupFin w₀ ((P.constraints[r.1]'r.2).uVars[k.1]'k.2) =
            (∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).1 k) +
            (∑ i : Fin (I₀V r).length, ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
              lam₀ r i j * (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k) +
            (∑ i : Fin (I₁V r).length, μ₀ r i * ((I₁V r)[i.1]'i.2) k) := by
          rw [hu₀ r k, Finset.sum_add_distrib]
        exact_mod_cast h1
      dsimp only [z₀, rhs]; linarith only [huZ]
    · rw [hA_card]
      have hxZ : (lookupFin w₀ (P.constraints[r.1]'r.2).cardVar : ℤ) =
          ((I₀V r).length : ℤ) + ∑ i : Fin (I₁V r).length, (μ₀ r i : ℤ) := by
        exact_mod_cast hx₀ r
      dsimp only [z₀, rhs]; linarith only [hxZ]
  set amax : ℕ := (Q + 1) * 2 ^ E + 2 ^ L + 1
  have h0_abs : |(0 : ℤ)| ≤ (amax : ℤ) := by rw [abs_zero]; exact Nat.cast_nonneg _
  have h1_le_amaxZ : (1 : ℤ) ≤ (amax : ℤ) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le _))
  have h2E_le : (2 ^ E : ℕ) ≤ amax :=
    (Nat.le_mul_of_pos_left (2 ^ E) (Nat.succ_pos Q)).trans
      (Nat.le_succ_of_le (Nat.le_add_right _ (2 ^ L)))
  have hA_bd : ∀ row col, -(amax : ℤ) ≤ A row col ∧ A row col ≤ (amax : ℤ) := by
    intro row col; apply abs_le.mp
    rcases row with s | ⟨r, k⟩ | r
    · rcases col with (j | s') | _
      · dsimp only [A]
        by_cases hlt : j.1 < (C₀[s.1]'s.2).coeffs.length
        · rw [List.getD_eq_getElem _ _ hlt]
          have h1 := (P.f0.dnfBranches_entry_bound C₀ hC₀_mem (C₀[s.1]'s.2)
            (List.getElem_mem s.2)).1 _ (List.getElem_mem hlt)
          have hpow : (2 ^ (encQFLIA P.f0).length : ℕ) ≤ 2 ^ L :=
            Nat.pow_le_pow_right (by decide) hf0_le
          exact h1.trans (Int.ofNat_le.mpr (by dsimp only [amax]; omega))
        · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlt)]; exact h0_abs
      · dsimp only [A]; split_ifs <;> simp [h1_le_amaxZ]
      · exact h0_abs
    · rcases col with (j | _) | (⟨r', i, j'⟩ | ⟨r', i⟩)
      · dsimp only [A]; split_ifs <;> simp [h1_le_amaxZ]
      · exact h0_abs
      · dsimp only [A]; split_ifs with hr
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact Int.ofNat_le.mpr ((hI₀_b r' i j' (hr ▸ k)).trans h2E_le)
        · exact h0_abs
      · dsimp only [A]; split_ifs with hr
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact Int.ofNat_le.mpr ((hI₁_a r' i (hr ▸ k)).trans h2E_le)
        · exact h0_abs
    · rcases col with (j | _) | (_ | ⟨r', _⟩)
      · dsimp only [A]; split_ifs <;> simp [h1_le_amaxZ]
      · exact h0_abs
      · exact h0_abs
      · dsimp only [A]; split_ifs <;> simp [h1_le_amaxZ]
  have hrhs_bd : ∀ row, -(amax : ℤ) ≤ rhs row ∧ rhs row ≤ (amax : ℤ) := by
    intro row; apply abs_le.mp
    rcases row with s | ⟨r, k⟩ | r
    · dsimp only [rhs]
      have hbd := (P.f0.dnfBranches_entry_bound C₀ hC₀_mem (C₀[s.1]'s.2) (List.getElem_mem s.2)).2
      have hpow : (2 ^ (encQFLIA P.f0).length : ℕ) ≤ 2 ^ L :=
        Nat.pow_le_pow_right (by decide) hf0_le
      exact hbd.trans (Int.ofNat_le.mpr (by dsimp only [amax]; omega))
    · dsimp only [rhs]; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : ∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).1 k ≤ (I₀V r).length * 2 ^ E :=
        (Finset.sum_le_sum (g := fun _ => 2 ^ E) fun i _ => hI₀_a r i k).trans
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
      have h3 : (I₀V r).length * 2 ^ E ≤ amax :=
        (Nat.mul_le_mul_right (2 ^ E) ((hI₀_len r).trans (Nat.le_succ Q))).trans
          (Nat.le_succ_of_le (Nat.le_add_right _ (2 ^ L)))
      exact Int.ofNat_le.mpr (h1.trans h3)
    · dsimp only [rhs]; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have h2 : Q ≤ amax :=
        ((Nat.le_succ Q).trans (Nat.le_mul_of_pos_right (Q + 1) (Nat.two_pow_pos E))).trans
          (Nat.le_succ_of_le (Nat.le_add_right _ (2 ^ L)))
      exact Int.ofNat_le.mpr ((hI₀_len r).trans h2)
  obtain ⟨zStar, hAzStar, hzStar_bd⟩ :=
    liaCard_papadimitriou_fintype A rhs hA_bd hrhs_bd ⟨z₀, hAz₀⟩
  set Msol : ℕ := Fintype.card Col * (Fintype.card Row * amax) ^ (2 * Fintype.card Row + 1)
  have hcardCol : Fintype.card Col ≤ N := by
    have h1 : Fintype.card Col =
        P.numVars + C₀.length +
          (∑ r : Fin P.constraints.length,
            ∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).2.length) +
          (∑ r : Fin P.constraints.length, (I₁V r).length) := by
      simp only [Col, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]; ring
    have h2 : ∑ r : Fin P.constraints.length,
          ∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).2.length ≤
        P.constraints.length * Q :=
      (Finset.sum_le_sum (g := fun _ => Q) fun r _ => by
        rw [show (∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).2.length) =
            ((I₀V r).map fun p => p.2.length).sum by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp); intro i hi1 hi2
          simp only [List.getElem_ofFn, List.getElem_map]]
        exact hI₀_per r).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    have h3 : ∑ r : Fin P.constraints.length, (I₁V r).length ≤ P.constraints.length * Q :=
      (Finset.sum_le_sum (g := fun _ => Q) fun r _ => hI₁_len r).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    have h4 : P.constraints.length * Q ≤ L * Q := Nat.mul_le_mul_right Q hcons_le
    dsimp only [N]; nlinarith only [h1, h2, h3, h4, hnumVars_le, hC₀_len]
  have hcardRow : Fintype.card Row ≤ M := by
    have h1 : Fintype.card Row =
        C₀.length + (∑ r : Fin P.constraints.length, (P.constraints[r.1]'r.2).uVars.length) +
          P.constraints.length := by
      simp only [Row, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]; ring
    have h2 : ∑ r : Fin P.constraints.length, (P.constraints[r.1]'r.2).uVars.length ≤ L * L :=
      ((Finset.sum_le_sum (g := fun _ => L) fun r _ =>
          (hc_bds _ (List.getElem_mem r.2)).1).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])).trans
        (Nat.mul_le_mul_right L hcons_le)
    dsimp only [M]; nlinarith only [h1, h2, hC₀_len, hcons_le]
  have hMsol_size : Msol.size ≤ Mbits := by
    dsimp only [Msol, Mbits, amax]; exact liaCard_msol_size_le hcardCol hcardRow
  refine ⟨fun j => zStar (.inl (.inl j)), fun r i j => zStar (.inr (.inl ⟨r, i, j⟩)),
    fun r i => zStar (.inr (.inr ⟨r, i⟩)), Msol, hMsol_size,
    fun j => hzStar_bd _, fun r i j => hzStar_bd _, fun r i => hzStar_bd _, ?_, ?_, ?_⟩
  · intro ineq hineq
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hineq
    have hrow := congrFun hAzStar (.inl ⟨s, hs⟩); rw [hA_c0] at hrow
    have hsl : (0 : ℤ) ≤ (zStar (.inl (.inr ⟨s, hs⟩)) : ℤ) := Nat.cast_nonneg _
    change (∑ j : Fin P.numVars, (C₀[s]'hs).coeffs.getD j.1 0 * (zStar (.inl (.inl j)) : ℤ)) ≤
      (C₀[s]'hs).rhs
    dsimp only [rhs] at hrow; linarith only [hrow, hsl]
  · intro r k
    have hrow := congrFun hAzStar (.inr (.inl ⟨r, k⟩)); rw [hA_u] at hrow
    have hZ : (lookupFin (fun j => zStar (.inl (.inl j)))
          ((P.constraints[r.1]'r.2).uVars[k.1]'k.2) : ℤ) =
        ((∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).1 k : ℕ) : ℤ) +
        (∑ i : Fin (I₀V r).length, ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
          (zStar (.inr (.inl ⟨r, i, j⟩)) : ℤ) * ((((I₀V r)[i.1]'i.2).2[j.1]'j.2) k : ℤ)) +
        (∑ i : Fin (I₁V r).length,
          (zStar (.inr (.inr ⟨r, i⟩)) : ℤ) * (((I₁V r)[i.1]'i.2) k : ℤ)) := by
      dsimp only [rhs] at hrow; linarith only [hrow]
    have hN0 : lookupFin (fun j => zStar (.inl (.inl j)))
          ((P.constraints[r.1]'r.2).uVars[k.1]'k.2) =
        (∑ i : Fin (I₀V r).length, ((I₀V r)[i.1]'i.2).1 k) +
        (∑ i : Fin (I₀V r).length, ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
          zStar (.inr (.inl ⟨r, i, j⟩)) * (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k) +
        (∑ i : Fin (I₁V r).length, zStar (.inr (.inr ⟨r, i⟩)) * ((I₁V r)[i.1]'i.2) k) := by
      exact_mod_cast hZ
    rw [hN0, Finset.sum_add_distrib]
  · intro r
    have hrow := congrFun hAzStar (.inr (.inr r)); rw [hA_card] at hrow
    have hZ : (lookupFin (fun j => zStar (.inl (.inl j)))
          (P.constraints[r.1]'r.2).cardVar : ℤ) =
        ((I₀V r).length : ℤ) + ∑ i : Fin (I₁V r).length, (zStar (.inr (.inr ⟨r, i⟩)) : ℤ) := by
      dsimp only [rhs] at hrow; linarith only [hrow]
    exact_mod_cast hZ

private theorem exists_checkLIACardMulti {P : LIACardMultiInstance} (hP : P ∈ LIACardMultiSat) :
    ∃ cert : LIACardWitness, checkLIACardMulti (P, cert) = true ∧
      (encLIACardWitness cert).length ≤ liaCardWitnessPoly.eval (encLIACardMulti P).length := by
  classical
  set L := (encLIACardMulti P).length
  obtain ⟨hnumVars_le, _, hcons_le, hc_bds⟩ := encLIACardMulti_bounds P
  obtain ⟨w₀, hw₀_f0, hw₀_cons⟩ := hP
  obtain ⟨C₀, hC₀_mem, hC₀_holds⟩ := (P.f0.holds_iff_exists_dnfBranch w₀).mp hw₀_f0
  set E := semilinearExpPoly.eval (2 * L)
  set Q := polyGenBound.eval (2 * L)
  have hE_eq : E = 8 * L ^ 2 + 8 * L + 2 := by simp [E, semilinearExpPoly_eval]; ring
  have hQ_eq : Q = 2 * (2 * L + 1) * (8 * L ^ 2 + 10 * L + 7) := by
    simp [Q, polyGenBound_eval]; ring
  have hcons_rep := fun r : Fin P.constraints.length =>
    liaCard_constraint_generators (L := L) (P.constraints[r.1]'r.2) w₀
      (by have ⟨h1, h2⟩ := hc_bds _ (List.getElem_mem r.2); omega)
      (hw₀_cons _ (List.getElem_mem r.2))
  let g (r : Fin P.constraints.length) :
      ConstraintGenData (P.constraints[r.1]'r.2).uVars.length := (hcons_rep r).choose
  have hrep (r : Fin P.constraints.length) := (hcons_rep r).choose_spec
  let I₀V (r : Fin P.constraints.length) := (g r).I₀
  let I₁V (r : Fin P.constraints.length) := (g r).I₁
  let lam₀ (r : Fin P.constraints.length) := (g r).lam
  let μ₀ (r : Fin P.constraints.length) := (g r).μ
  obtain ⟨wStar, lamStar, μStar, Msol, hMsol_size, hwStar_bd, hlamStar_bd, hμStar_bd,
    hC₀_star, huStar, hxStar⟩ :=
    liaCard_papadimitriou_shrink C₀ w₀ I₀V I₁V lam₀ μ₀ hC₀_mem hC₀_holds
      (fun r => (hrep r).1) (fun r => (hrep r).2.1) (fun r => (hrep r).2.2.1)
      (fun r => (hrep r).2.2.2.1) (fun r => (hrep r).2.2.2.2.1) (fun r => (hrep r).2.2.2.2.2.1)
      (fun r => (hrep r).2.2.2.2.2.2.2.2.1) (fun r => (hrep r).2.2.2.2.2.2.2.2.2)
  let valStar : List ℕ := List.ofFn wStar
  let pairI0 (r : Fin P.constraints.length) (i : Fin (I₀V r).length) : ℕ × List ℕ :=
    (1, List.ofFn fun k : Fin (P.constraints[r.1]'r.2).uVars.length =>
      ((I₀V r)[i.1]'i.2).1 k +
        ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length, lamStar r i j * (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k)
  let pairI1 (r : Fin P.constraints.length) (i : Fin (I₁V r).length) : ℕ × List ℕ :=
    (μStar r i, List.ofFn ((I₁V r)[i.1]'i.2))
  let certFor (r : Fin P.constraints.length) : List (ℕ × List ℕ) :=
    List.ofFn (pairI0 r) ++ List.ofFn (pairI1 r)
  let certsStar : List (List (ℕ × List ℕ)) := List.ofFn certFor
  refine ⟨(valStar, certsStar), ?_, ?_⟩
  · simp only [checkLIACardMulti, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by simp [valStar], ?_⟩, by simp [certsStar]⟩, ?_⟩
    · rw [P.f0.eval_ofFn_iff wStar, P.f0.holds_iff_exists_dnfBranch wStar]
      exact ⟨C₀, hC₀_mem, hC₀_star⟩
    · intro cp hcp
      obtain ⟨idx, hidx, hcp_eq⟩ := List.getElem_of_mem hcp
      have hidx' : idx < P.constraints.length := by
        simpa only [List.length_zip, certsStar, List.length_ofFn, min_self] using hidx
      let r : Fin P.constraints.length := ⟨idx, hidx'⟩
      have hcp1 : cp.1 = P.constraints[r.1]'r.2 := by rw [← hcp_eq]; simp [List.getElem_zip, r]
      have hcp2 : cp.2 = certFor r := by rw [← hcp_eq]; simp [List.getElem_zip, certsStar, r]
      rw [hcp1, hcp2]
      simp only [checkOneConstraint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro p hp
        simp only [certFor, List.mem_append, List.mem_ofFn] at hp
        rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · refine ⟨by simp [pairI0], ?_⟩
          simp only [pairI0]; rw [(P.constraints[r.1]'r.2).body.eval_ofFn_iff]
          exact (hrep r).2.2.2.2.2.2.1 i (lamStar r i)
        · refine ⟨by simp [pairI1], ?_⟩
          simp only [pairI1]; rw [(P.constraints[r.1]'r.2).body.eval_ofFn_iff]
          exact (hrep r).2.2.2.2.2.2.2.1 i
      · have hxN := hxStar r
        rw [← lookupFin_eq_getD_ofFn] at hxN
        simp only [certFor, List.map_append, List.sum_append, List.map_ofFn, Function.comp_def,
          pairI0, pairI1, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, valStar]
        exact hxN.symm
      · intro uk huk
        obtain ⟨kidx, hkidx, huk_eq⟩ := List.getElem_of_mem huk
        have hklt : kidx < (P.constraints[r.1]'r.2).uVars.length := by
          simp only [List.length_zipIdx] at hkidx; exact hkidx
        let k : Fin (P.constraints[r.1]'r.2).uVars.length := ⟨kidx, hklt⟩
        have huk1 : uk.1 = (P.constraints[r.1]'r.2).uVars[k.1]'k.2 := by
          rw [← huk_eq]; simp [List.getElem_zipIdx, k]
        have huk2 : uk.2 = k.1 := by rw [← huk_eq]; simp [List.getElem_zipIdx, k]
        rw [huk1, huk2]
        have huN := huStar r k
        rw [← lookupFin_eq_getD_ofFn] at huN
        have hget : ∀ (f : Fin (P.constraints[r.1]'r.2).uVars.length → ℕ),
            (List.ofFn f).getD k.1 0 = f k := fun f => by
          rw [List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
        simp only [certFor, List.map_append, List.sum_append, List.map_ofFn, Function.comp_def,
          pairI0, pairI1, hget, one_mul, List.sum_ofFn, valStar]
        exact huN.symm
  · set N := 2 * L * (Q + 1) + 1
    set M := L * (L + 2) + 1
    set abits := Q + E + L + 4
    set Mbits := N + (2 * M + 1) * (M + abits + 1) + 2
    set Ybits := Q + Mbits + E + 4
    have hlen_of_size : ∀ v : ℕ, v.size ≤ Ybits → (encNat v).length ≤ Ybits := fun v hv => by
      simpa [encNat_apply, Nat.size_eq_bits_len] using hv
    have hMsol_le_Y : Mbits ≤ Ybits := by dsimp only [Ybits]; omega
    have hval_entry : ∀ v ∈ valStar, (encNat v).length ≤ Ybits := by
      intro v hv; simp only [valStar, List.mem_ofFn] at hv; obtain ⟨j, rfl⟩ := hv
      exact hlen_of_size _ (((Nat.size_le_size (hwStar_bd j)).trans hMsol_size).trans hMsol_le_Y)
    have hval_len : (encList encNat valStar).length ≤ L * (2 * Ybits + 1) := by
      have h1 := length_encList_le encNat valStar hval_entry
      simp only [valStar, List.length_ofFn] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hnumVars_le)
    have hpair_len : ∀ r : Fin P.constraints.length, ∀ p ∈ certFor r,
        (encPair encNat (encList encNat) p).length ≤ 2 * Ybits + 1 + L * (2 * Ybits + 1) := by
      intro r p hp; rw [length_encPair]
      simp only [certFor, List.mem_append, List.mem_ofFn] at hp
      rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have h1 : (encNat 1).length ≤ Ybits := hlen_of_size 1 (by simp [Ybits])
        have hvec_entry : ∀ v ∈ (pairI0 r i).2, (encNat v).length ≤ Ybits := by
          intro v hv; simp only [pairI0, List.mem_ofFn] at hv; obtain ⟨k, rfl⟩ := hv
          apply hlen_of_size
          have hsum_le : ((I₀V r)[i.1]'i.2).1 k +
              ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
                lamStar r i j * (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k ≤
              (Q + 1) * (Msol + 1) * 2 ^ E := by
            have ha : ((I₀V r)[i.1]'i.2).1 k ≤ 2 ^ E := (hrep r).2.2.2.1 i k
            have hb : ∑ j : Fin ((I₀V r)[i.1]'i.2).2.length,
                lamStar r i j * (((I₀V r)[i.1]'i.2).2[j.1]'j.2) k ≤
                ((I₀V r)[i.1]'i.2).2.length * (Msol * 2 ^ E) :=
              (Finset.sum_le_sum (g := fun _ => Msol * 2 ^ E) fun j _ =>
                Nat.mul_le_mul (hlamStar_bd r i j) ((hrep r).2.2.2.2.1 i j k)).trans
                (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
            have hqlen : ((I₀V r)[i.1]'i.2).2.length ≤ Q :=
              (List.single_le_sum (fun _ _ => Nat.zero_le _) _
                (List.mem_map_of_mem (List.getElem_mem i.2))).trans (hrep r).2.1
            have hprod : ((I₀V r)[i.1]'i.2).2.length * (Msol * 2 ^ E) ≤ Q * (Msol * 2 ^ E) :=
              Nat.mul_le_mul_right _ hqlen
            nlinarith only [ha, hb, hprod, Nat.one_le_pow E 2 (by decide)]
          exact (Nat.size_le_size hsum_le).trans (liaCard_size_prod_le hMsol_size)
        have h2 := length_encList_le encNat (pairI0 r i).2 hvec_entry
        simp only [pairI0, List.length_ofFn] at h2
        have h2' : (encList encNat (pairI0 r i).2).length ≤ L * (2 * Ybits + 1) :=
          h2.trans (Nat.mul_le_mul_right _ (hc_bds _ (List.getElem_mem r.2)).1)
        dsimp only [pairI0] at h1 h2' ⊢; omega
      · have h1 : (encNat (μStar r i)).length ≤ Ybits :=
          hlen_of_size _ (((Nat.size_le_size (hμStar_bd r i)).trans hMsol_size).trans hMsol_le_Y)
        have hvec_entry : ∀ v ∈ (pairI1 r i).2, (encNat v).length ≤ Ybits := by
          intro v hv; simp only [pairI1, List.mem_ofFn] at hv; obtain ⟨k, rfl⟩ := hv
          exact hlen_of_size _ ((Nat.size_le_size ((hrep r).2.2.2.2.2.1 i k)).trans
            (Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by dsimp only [Ybits]; omega))))
        have h2 := length_encList_le encNat (pairI1 r i).2 hvec_entry
        simp only [pairI1, List.length_ofFn] at h2
        have h2' : (encList encNat (pairI1 r i).2).length ≤ L * (2 * Ybits + 1) :=
          h2.trans (Nat.mul_le_mul_right _ (hc_bds _ (List.getElem_mem r.2)).1)
        dsimp only [pairI1] at h1 h2' ⊢; omega
    have hcert_len : ∀ c ∈ certsStar,
        (encList (encPair encNat (encList encNat)) c).length ≤
          (2 * Q) * (2 * (2 * Ybits + 1 + L * (2 * Ybits + 1)) + 1) := by
      intro c hc; simp only [certsStar, List.mem_ofFn] at hc; obtain ⟨r, rfl⟩ := hc
      have h1 := length_encList_le (encPair encNat (encList encNat)) (certFor r) (hpair_len r)
      have hlen_cf : (certFor r).length ≤ 2 * Q := by
        simp only [certFor, List.length_append, List.length_ofFn]
        have h1' : (I₀V r).length ≤ Q := (hrep r).1
        have h2' : (I₁V r).length ≤ Q := (hrep r).2.2.1
        omega
      exact h1.trans (Nat.mul_le_mul_right _ hlen_cf)
    have hcerts_len :
        (encList (encList (encPair encNat (encList encNat))) certsStar).length ≤
          L * (2 * ((2 * Q) * (2 * (2 * Ybits + 1 + L * (2 * Ybits + 1)) + 1)) + 1) := by
      have h1 := length_encList_le (encList (encPair encNat (encList encNat))) certsStar hcert_len
      simp only [certsStar, List.length_ofFn] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hcons_le)
    have htotal : (encLIACardWitness (valStar, certsStar)).length =
        2 * (encList encNat valStar).length + 1 +
          (encList (encList (encPair encNat (encList encNat))) certsStar).length :=
      length_encPair (valStar, certsStar)
    have heval_poly : liaCardWitnessPoly.eval L =
        2 * (L * (2 * Ybits + 1)) + 1 +
          L * (2 * ((2 * Q) * (2 * (2 * Ybits + 1 + L * (2 * Ybits + 1)) + 1)) + 1) := by
      simp only [liaCardWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      simp only [Ybits, Mbits, abits, M, N, hE_eq, hQ_eq]
    change (encLIACardWitness (valStar, certsStar)).length ≤ liaCardWitnessPoly.eval L
    rw [htotal, heval_poly]; omega

/-- Multi-target `LIA^{card}` is in `NP`. -/
theorem liaCardMulti_mem_NP : LIACardMultiSat ∈ NP encLIACardMulti :=
  mem_NP_of_check decLIACardWitness computableInPolyTime_checkLIACardMulti
    (fun _ _ h => checkLIACardMulti_sound h) (fun _ h => exists_checkLIACardMulti h)

/-! ### 5. Exact `LIA^{card}` (`main.tex:249-255`) and Proposition `prop:minimal` -/

/-- **Definition (`main.tex:249-251`)**: `LIA^{card}` (LIA with sum cardinalities) consists of
formulas `F₀ ∧ ⋀_{i=1}^n u ∈ {x | F_i(x)}^{x_i}` where `F₀` and `F_i` are quantifier-free
Presburger arithmetic formulas. Variables `0, …, dim - 1` form `u`, variables
`dim, …, dim + terms.length - 1` form `x_1, …, x_n`, and `dim + terms.length, …` are the
remaining auxiliary variables of `F₀`. -/
@[ext]
structure LIACardInstance where
  /-- Dimension `d` of the vector `u` (encoded in unary). -/
  dim : ℕ
  /-- Number of auxiliary variables in `F₀` beyond `u` and `x_1, …, x_n` (encoded in unary). -/
  extraVars : ℕ
  /-- Quantifier-free Presburger arithmetic formula `F₀`. -/
  f0 : QFLIAFormula
  /-- Quantifier-free Presburger arithmetic formulas `F_1, …, F_n` over `ℕ^dim`. -/
  terms : List QFLIAFormula
  deriving DecidableEq, Repr

/-- Canonical binary encoding of a `LIACardInstance`. -/
@[expose] def encLIACard : LIACardInstance ↪ List Bool :=
  ⟨fun P =>
      encPair (encPair encUnary encUnary) (encPair encQFLIA (encList encQFLIA))
        ((P.dim, P.extraVars), (P.f0, P.terms)),
    fun a b h => by
      have hp := (encPair (encPair encUnary encUnary)
        (encPair encQFLIA (encList encQFLIA))).injective h
      have hp1 := congrArg Prod.fst hp
      have hp2 := congrArg Prod.snd hp
      exact LIACardInstance.ext (congrArg Prod.fst hp1) (congrArg Prod.snd hp1)
        (congrArg Prod.fst hp2) (congrArg Prod.snd hp2)⟩

/-- Satisfiability of `LIA^{card}` (`main.tex:249-251`). -/
@[expose] def LIACardSat : Set LIACardInstance :=
  {P | ∃ w : Fin (P.dim + P.terms.length + P.extraVars) → ℕ,
    P.f0.Holds w ∧
    ∀ i : Fin P.terms.length,
      (fun k : Fin P.dim => w ⟨k.1, by omega⟩) ∈
        sumPow {y : Fin P.dim → ℕ | (P.terms[i.1]).Holds y}
          (w ⟨P.dim + i.1, by omega⟩)}

/-- Polynomial-time translation from `LIACardInstance` to `LIACardMultiInstance`. -/
@[expose] def LIACardInstance.toMulti (P : LIACardInstance) : LIACardMultiInstance :=
  { numVars := P.dim + P.terms.length + P.extraVars
    f0 := P.f0
    constraints := P.terms.zipIdx.map fun ti =>
      { uVars := List.range P.dim
        cardVar := P.dim + ti.2
        body := ti.1 } }

theorem LIACardInstance.toMulti_mem_iff (P : LIACardInstance) :
    P.toMulti ∈ LIACardMultiSat ↔ P ∈ LIACardSat := by
  simp only [LIACardMultiSat, LIACardSat, Set.mem_ofPred_eq, LIACardInstance.toMulti]
  constructor
  · rintro ⟨w, hf0, hcons⟩
    refine ⟨w, hf0, fun i => ?_⟩
    have hmem : { uVars := List.range P.dim, cardVar := P.dim + i.1, body := P.terms[i.1] } ∈
        P.terms.zipIdx.map fun ti =>
          ({ uVars := List.range P.dim, cardVar := P.dim + ti.2, body := ti.1 } :
            SumCardConstraint) := by
      refine List.mem_map.mpr ⟨(P.terms[i.1], i.1), ?_, rfl⟩
      have hget : P.terms.zipIdx[i.1]'(by simp [i.2]) = (P.terms[i.1], i.1) := by
        simp [List.getElem_zipIdx]
      rw [← hget]
      exact List.getElem_mem (by simp [i.2])
    have hi := hcons _ hmem
    have hlen : (List.range P.dim).length = P.dim := List.length_range
    have hcard : lookupFin w (P.dim + i.1) = w ⟨P.dim + i.1, by omega⟩ := by
      simp [lookupFin, show P.dim + i.1 < P.dim + P.terms.length + P.extraVars by omega]
    rw [hcard] at hi
    obtain ⟨f, hfS, hfu⟩ := hi
    refine ⟨fun r k => f r ⟨k.1, by simp [k.2]⟩, fun r => ?_, fun k => ?_⟩
    · have hr : (P.terms[i.1]'i.2).Holds (f r) := hfS r
      have heq_f : List.ofFn (fun k : Fin P.dim => f r ⟨k.1, by simp [k.2]⟩) = List.ofFn (f r) := by
        apply List.ext_getElem (by simp); intro j _ _; simp
      change (P.terms[i.1]'i.2).Holds (fun k : Fin P.dim => f r ⟨k.1, by simp [k.2]⟩)
      rw [← QFLIAFormula.eval_ofFn_iff, heq_f, QFLIAFormula.eval_ofFn_iff]
      exact hr
    · have hk := hfu ⟨k.1, by simp [k.2]⟩
      have hl : lookupFin w ((List.range P.dim)[k.1]'(by simp [k.2])) = w ⟨k.1, by omega⟩ := by
        simp [lookupFin, List.getElem_range, show k.1 < P.dim + P.terms.length +
          P.extraVars by omega]
      dsimp only
      rw [← hl]
      exact hk
  · rintro ⟨w, hf0, hterms⟩
    refine ⟨w, hf0, fun c hc => ?_⟩
    obtain ⟨⟨F, idx⟩, hmem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hi' : i < P.terms.length := by simpa only [List.length_zipIdx] using hi
    have hF : F = P.terms[i] := by
      have := congrArg Prod.fst heq; simpa [List.getElem_zipIdx] using this.symm
    have hidx : idx = i := by
      have := congrArg Prod.snd heq; simpa [List.getElem_zipIdx] using this.symm
    subst hF; subst hidx
    obtain ⟨f, hfS, hfu⟩ := hterms ⟨idx, hi'⟩
    have hcard : lookupFin w (P.dim + idx) = w ⟨P.dim + idx, by omega⟩ := by
      simp [lookupFin, show P.dim + idx < P.dim + P.terms.length + P.extraVars by omega]
    rw [hcard]
    refine ⟨fun r k => f r ⟨k.1, by simpa using k.2⟩, fun r => ?_, fun k => ?_⟩
    · have hr : (P.terms[idx]'hi').Holds (f r) := hfS r
      have heq_f : List.ofFn (fun k : Fin (List.range P.dim).length =>
          f r ⟨k.1, by simpa using k.2⟩) = List.ofFn (f r) := by
        apply List.ext_getElem (by simp); intro j _ _; simp
      change (P.terms[idx]'hi').Holds (fun k : Fin (List.range P.dim).length =>
        f r ⟨k.1, by simpa using k.2⟩)
      rw [← QFLIAFormula.eval_ofFn_iff, heq_f, QFLIAFormula.eval_ofFn_iff]
      exact hr
    · have hk_lt : k.1 < P.dim := by simpa using k.2
      have hk := hfu ⟨k.1, hk_lt⟩
      have hl : lookupFin w ((List.range P.dim)[k.1]) = w ⟨k.1, by omega⟩ := by
        simp [lookupFin, List.getElem_range,
          show k.1 < P.dim + P.terms.length + P.extraVars by omega]
      dsimp only
      rw [hl]
      exact hk

theorem computableInPolyTime_liaCard_toMulti :
    ComputableInPolyTime LIACardInstance.toMulti encLIACard encLIACardMulti := by
  have hP : ComputableInPolyTime (fun P : LIACardInstance =>
      ((P.dim, P.extraVars), (P.f0, P.terms)))
      encLIACard (encPair (encPair encUnary encUnary) (encPair encQFLIA (encList encQFLIA))) :=
    of_eq fun _ => rfl
  have hdim : ComputableInPolyTime LIACardInstance.dim encLIACard encUnary :=
    (fst _ _).comp ((fst _ _).comp hP)
  have hextra : ComputableInPolyTime LIACardInstance.extraVars encLIACard encUnary :=
    (snd _ _).comp ((fst _ _).comp hP)
  have hf0 : ComputableInPolyTime LIACardInstance.f0 encLIACard encQFLIA :=
    (fst _ _).comp ((snd _ _).comp hP)
  have hterms : ComputableInPolyTime LIACardInstance.terms encLIACard (encList encQFLIA) :=
    (snd _ _).comp ((snd _ _).comp hP)
  have hnumVars : ComputableInPolyTime
      (fun P : LIACardInstance => P.dim + P.terms.length + P.extraVars) encLIACard encUnary :=
    unary_add' (unary_add' hdim ((length_list encQFLIA).comp hterms)) hextra
  have hzip : ComputableInPolyTime
      (fun P : LIACardInstance => P.terms.zipIdx) encLIACard (encList (encPair encQFLIA encUnary))
        :=
    (zipIdx encQFLIA).comp hterms
  have hcons : ComputableInPolyTime
      (fun P : LIACardInstance => P.terms.zipIdx.map fun ti =>
        ({ uVars := List.range P.dim, cardVar := P.dim + ti.2, body := ti.1 } : SumCardConstraint))
      encLIACard (encList encSumCardConstraint) := by
    apply mapWithInput hzip
    have hu : ComputableInPolyTime
        (fun x : LIACardInstance × (QFLIAFormula × ℕ) => List.range x.1.dim)
        (encPair encLIACard (encPair encQFLIA encUnary)) (encList encUnary) :=
      range.comp (hdim.comp (fst _ _))
    have hc : ComputableInPolyTime
        (fun x : LIACardInstance × (QFLIAFormula × ℕ) => x.1.dim + x.2.2)
        (encPair encLIACard (encPair encQFLIA encUnary)) encUnary :=
      unary_add' (hdim.comp (fst _ _)) ((snd _ _).comp (snd _ _))
    have hb : ComputableInPolyTime
        (fun x : LIACardInstance × (QFLIAFormula × ℕ) => x.2.1)
        (encPair encLIACard (encPair encQFLIA encUnary)) encQFLIA :=
      (fst _ _).comp (snd _ _)
    exact ((hu.prod hc).prod hb).of_enc_eq fun _ => rfl
  exact ((hnumVars.prod hf0).prod hcons).of_enc_eq fun _ => rfl

/-- **Proposition `prop:minimal`** (`main.tex:253-255`): `LIA^{card}` is in `NP`. -/
theorem liaCard_mem_NP : LIACardSat ∈ NP encLIACard :=
  PolyTimeReducible.mem_NP
    ⟨LIACardInstance.toMulti, computableInPolyTime_liaCard_toMulti,
      fun P => (P.toMulti_mem_iff).symm⟩
    liaCardMulti_mem_NP

/-! ### 6. Counterexample to single-DNF-disjunct assumption (`main.tex:525, 674`) & witness -/

/-- The formula `(x = 2) ∨ (x = 3)` in 1 variable `x : Fin 1 → ℕ`. -/
@[expose] def fig1CounterexampleFormula : QFLIAFormula :=
  .or (.and (.atom ⟨[1], 2⟩) (.atom ⟨[-1], -2⟩))
      (.and (.atom ⟨[1], 3⟩) (.atom ⟨[-1], -3⟩))

/-- Counterexample to the single-system claim in Figure 1 / `main.tex:674` ("since all the
generators chosen for `F_i` lie in the same linear subset they satisfy `A_i a_l ≤ b_i` and
`A_i b_s ≤ 0` for some system `A_i x ≤ b_i` in the DNF of `F_i`"):
for `F₁(x) := (x = 2) ∨ (x = 3)`, `5 ∈ {y | F₁(y)}^2` holds (`5 = 2 + 3`), yet no single
DNF disjunct `C ∈ F₁.dnfBranches` has `5 ∈ {y | ∀ a ∈ C, a.Holds y}^2`. -/
theorem fig1_single_dnf_disjunct_counterexample :
    (fun _ : Fin 1 => (5 : ℕ)) ∈
      sumPow {y : Fin 1 → ℕ | fig1CounterexampleFormula.Holds y} 2 ∧
    ∀ C ∈ fig1CounterexampleFormula.dnfBranches,
      (fun _ : Fin 1 => (5 : ℕ)) ∉ sumPow {y : Fin 1 → ℕ | ∀ a ∈ C, a.Holds y} 2 := by
  constructor
  · refine ⟨fun r _ => if r.1 = 0 then 2 else 3, fun r => ?_, fun k => ?_⟩
    · fin_cases r <;> simp [fig1CounterexampleFormula, QFLIAFormula.holds_or,
        QFLIAFormula.holds_and, LinearIneq.holds_iff_sum_le]
    · fin_cases k; simp [Fin.sum_univ_two]
  · intro C hC hmem
    have hbr : fig1CounterexampleFormula.dnfBranches =
        [[⟨[1], 2⟩, ⟨[-1], -2⟩], [⟨[1], 3⟩, ⟨[-1], -3⟩]] := rfl
    rw [hbr] at hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    obtain ⟨f, hfC, hfu⟩ := hmem
    have hsum : 5 = f 0 0 + f 1 0 := by simpa [Fin.sum_univ_two] using hfu 0
    rcases hC with rfl | rfl
    · have h0 : f 0 0 = 2 := by
        have ha := hfC 0 ⟨[1], 2⟩ (by simp)
        have hb := hfC 0 ⟨[-1], -2⟩ (by simp)
        simp only [LinearIneq.holds_iff_sum_le, Fin.sum_univ_one, Fin.val_zero,
          List.getD_cons_zero] at ha hb
        omega
      have h1 : f 1 0 = 2 := by
        have ha := hfC 1 ⟨[1], 2⟩ (by simp)
        have hb := hfC 1 ⟨[-1], -2⟩ (by simp)
        simp only [LinearIneq.holds_iff_sum_le, Fin.sum_univ_one, Fin.val_zero,
          List.getD_cons_zero] at ha hb
        omega
      omega
    · have h0 : f 0 0 = 3 := by
        have ha := hfC 0 ⟨[1], 3⟩ (by simp)
        have hb := hfC 0 ⟨[-1], -3⟩ (by simp)
        simp only [LinearIneq.holds_iff_sum_le, Fin.sum_univ_one, Fin.val_zero,
          List.getD_cons_zero] at ha hb
        omega
      have h1 : f 1 0 = 3 := by
        have ha := hfC 1 ⟨[1], 3⟩ (by simp)
        have hb := hfC 1 ⟨[-1], -3⟩ (by simp)
        simp only [LinearIneq.holds_iff_sum_le, Fin.sum_univ_one, Fin.val_zero,
          List.getD_cons_zero] at ha hb
        omega
      omega

/-- Joint non-vacuity witness for `LIACardSat` showing a concrete non-degenerate satisfiable
`LIA^{card}` instance (`u = 5`, `x₁ = 2`, `F₁(y) ≡ (y = 2) ∨ (y = 3)`). -/
theorem liaCardSat_nondegenerate_witness :
    ({ dim := 1
       extraVars := 0
       f0 := .and (.atom ⟨[1, 0], 5⟩)
         (.and (.atom ⟨[-1, 0], -5⟩) (.and (.atom ⟨[0, 1], 2⟩) (.atom ⟨[0, -1], -2⟩)))
       terms := [fig1CounterexampleFormula] } : LIACardInstance) ∈ LIACardSat := by
  refine ⟨fun j => if j.1 = 0 then 5 else 2, ?_, fun i => ?_⟩
  · simp [QFLIAFormula.holds_and, LinearIneq.holds_iff_sum_le, Fin.sum_univ_two]
  · fin_cases i
    simpa using fig1_single_dnf_disjunct_counterexample.1

end Papers.arxiv_2311_06582
