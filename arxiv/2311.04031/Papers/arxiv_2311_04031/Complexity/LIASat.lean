module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.EncodingsOps
public import Papers.arxiv_2311_04031.LIRA.DecompositionPolyTime
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Existential Presburger Arithmetic Satisfiability

This module formalizes **Proposition `prop:sat-presburger`** (`main.tex:727-729`): satisfiability
of existential Presburger (LIA) formulas is `NP`-complete.

It also exports the polynomial-time reduction `cnfToExLin` from `Cslib.Complexity.SAT`, whose
correctness holds uniformly over any strictly ordered commutative ring `R` (so it yields `NP`-
hardness for LIA over `ℤ`, LRA over `ℝ`, and rational LRA over `ℚ`), as well as the small-solution
lemma `exists_small_lia_sol`.

## Main definitions

* `Papers.arxiv_2311_04031.ExistentialLIASat`: satisfiability language for `ExLinFormula` over
  `ℤ`.
* `Papers.arxiv_2311_04031.cnfToExLin`: polynomial-time reduction from `SAT` to existential
  linear arithmetic satisfiability.

## Main results

* `Papers.arxiv_2311_04031.cnfToExLin_sat_iff`: uniform reduction correctness over `ℤ`, `ℝ`, `ℚ`.
* `Papers.arxiv_2311_04031.computableInPolyTime_cnfToExLin`: polynomial-time computability.
* `Papers.arxiv_2311_04031.exists_small_lia_sol`: Borosh–Treybig / Papadimitriou small integer
  solution bound for `ExLinFormula`.
* `Papers.arxiv_2311_04031.existentialLIASat_npComplete`: **Proposition `prop:sat-presburger`**.
-/

public section

namespace Papers.arxiv_2311_04031

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Matrix

/-! ### Shared SAT Reduction for LIA, LRA, and Rational LRA -/

/-- Index of the first occurrence of `v` in `vs` (or `0` if absent), implemented via `zipIdx` and
`filter` so polynomial-time computability follows directly from list combinators. -/
def idxOfList (vs : List ℕ) (v : ℕ) : ℕ :=
  ((vs.zipIdx.filter fun p => decide (p.1 = v)).headD (0, 0)).2

theorem idxOfList_spec {vs : List ℕ} {v : ℕ} (hv : v ∈ vs) :
    ∃ h : idxOfList vs v < vs.length, vs[idxOfList vs v]'h = v := by
  have hex : ∃ p, p ∈ vs.zipIdx.filter (fun p => decide (p.1 = v)) := by
    rw [List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨(vs[i], i), List.mem_filter.mpr ⟨?_, by simp⟩⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  cases hf : vs.zipIdx.filter (fun p => decide (p.1 = v)) with
  | nil =>
    obtain ⟨p, hp⟩ := hex
    rw [hf] at hp
    cases hp
  | cons p rest =>
    have hmem : p ∈ vs.zipIdx.filter (fun p => decide (p.1 = v)) := by rw [hf]; simp
    obtain ⟨hzip, heq⟩ := List.mem_filter.mp hmem
    rw [decide_eq_true_eq] at heq
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨i, hi, hpair⟩ := hzip
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, zero_add] at hpair
    have hp2 : p.2 = i := by rw [← hpair]
    have hp1 : p.1 = vs[i]'hi := by rw [← hpair]
    have hidx : idxOfList vs v = i := by simp [idxOfList, hf, hp2]
    refine ⟨by rw [hidx]; exact hi, ?_⟩
    simp only [hidx, ← hp1, heq]

/-- Polynomial-time reduction mapping a `CNF ℕ` instance to an existential linear formula whose
body encodes each positive literal `(v, true)` as `0 < x_idx` (i.e., `-x_idx < 0`) and each
negative literal `(v, false)` as `¬(0 < x_idx)`. -/
def cnfToExLin (φ : CNF ℕ) : ExLinFormula :=
  let vs := φ.vars
  { numFree := 0
    numBound := vs.length
    body := BoolFormula.conjList (φ.map fun c =>
      BoolFormula.disjList (c.map fun lit =>
        let idx := idxOfList vs lit.1
        let atom := BoolFormula.atom (.lt (.single (-1) idx))
        if lit.2 then atom else .not atom)) }

/-- Correctness of `cnfToExLin` uniformly over any strictly ordered commutative ring `R`
(covering `ℤ`, `ℝ`, and `ℚ`). -/
theorem cnfToExLin_sat_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (φ : CNF ℕ) :
    (cnfToExLin φ).IsSat R ↔ φ ∈ SAT := by
  classical
  constructor
  · rintro ⟨z, w, hbody⟩
    simp only [cnfToExLin, BoolFormula.eval_conjList, List.mem_map] at hbody
    let σ : ℕ → Bool := fun v => decide (0 < extend2 z w (idxOfList φ.vars v))
    refine ⟨σ, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rw [Clause.eval_eq_true_iff]
    have hc' := hbody _ ⟨c, hc, rfl⟩
    rw [BoolFormula.eval_disjList] at hc'
    obtain ⟨ψ, hψ, hψ_eval⟩ := hc'
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hψ
    refine ⟨lit, hlit, ?_⟩
    cases hpol : lit.2
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom, BoolFormula.eval_not,
      LinAtom.eval_lt,         LinExpr.eval_single, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_lt_zero] at hψ_eval
      simp only [σ, decide_eq_false_iff_not]
      exact hψ_eval
    · simp only [hpol, ↓reduceIte, BoolFormula.eval_atom, LinAtom.eval_lt, LinExpr.eval_single,
        Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_zero] at hψ_eval
      simp only [σ, decide_eq_true_eq]
      exact hψ_eval
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    let w : Fin φ.vars.length → R := fun k => if σ (φ.vars[k.val]) then 1 else 0
    refine ⟨Fin.elim0, w, ?_⟩
    simp only [cnfToExLin, BoolFormula.eval_conjList, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    rw [BoolFormula.eval_disjList]
    have hc' := hσ c hc
    rw [Clause.eval_eq_true_iff] at hc'
    obtain ⟨lit, hlit, hsat⟩ := hc'
    refine ⟨_, List.mem_map.mpr ⟨lit, hlit, rfl⟩, ?_⟩
    have hvmem : lit.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, lit.2, by simpa using hlit⟩
    obtain ⟨hidx, hget⟩ := idxOfList_spec hvmem
    have hext : extend2 (Fin.elim0 : Fin 0 → R) w (idxOfList φ.vars lit.1) =
        if σ lit.1 then 1 else 0 := by
      have h0 : 0 + idxOfList φ.vars lit.1 = idxOfList φ.vars lit.1 := zero_add _
      conv_lhs => rw [← h0]
      rw [extend2_right _ _ hidx]
      simp [w, hget]
    cases hpol : lit.2
    · rw [hpol] at hsat
      simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom, BoolFormula.eval_not,
        LinAtom.eval_lt,         LinExpr.eval_single, Int.cast_neg, Int.cast_one, neg_one_mul,
          neg_lt_zero, hext, hsat,
        lt_irrefl, not_false_eq_true]
    · rw [hpol] at hsat
      simp only [↓reduceIte, BoolFormula.eval_atom, LinAtom.eval_lt, LinExpr.eval_single,
        Int.cast_neg,
        Int.cast_one, neg_one_mul, neg_lt_zero, hext, hsat, zero_lt_one]

/-- `idxOfList` is computable in polynomial time. -/
theorem computableInPolyTime_idxOfList :
    ComputableInPolyTime (fun p : List ℕ × ℕ => idxOfList p.1 p.2)
      (encPair (encList encNat) encNat) encNat := by
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp' (ComputableInPolyTime.fst (encList encNat) encNat)
  have htest : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => decide (q.2.1 = q.1))
      (encPair encNat (encPair encNat encUnary)) encBool := by
    have ha : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.2.1)
        (encPair encNat (encPair encNat encUnary)) encNat :=
      (ComputableInPolyTime.fst encNat encUnary).comp'
        (ComputableInPolyTime.snd encNat (encPair encNat encUnary))
    have hb : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.1)
        (encPair encNat (encPair encNat encUnary)) encNat :=
      ComputableInPolyTime.fst encNat (encPair encNat encUnary)
    have hlt1 := ComputableInPolyTime.binary_lt' ha hb
    have hlt2 := ComputableInPolyTime.binary_lt' hb ha
    have heq := ComputableInPolyTime.bool_and.comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.bool_not.comp' hlt1)
        (ComputableInPolyTime.bool_not.comp' hlt2))
    refine heq.of_enc_eq fun q => ?_
    have hbool : (!decide (q.2.1 < q.1) && !decide (q.1 < q.2.1)) = decide (q.2.1 = q.1) := by
      by_cases h : q.2.1 = q.1
      · simp [h]
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · simp [hlt, lt_asymm hlt, h]
        · simp [hgt, lt_asymm hgt, h]
    rw [hbool]
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.filter fun q => decide (q.1 = p.2))
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.filterWith htest (ComputableInPolyTime.snd (encList encNat) encNat) hzip
  have hhd := (ComputableInPolyTime.headD (encA := encPair encNat encUnary)
    (encL := encList (encPair encNat encUnary)) (0, 0)).comp' hfilt
  exact computableInPolyTime_unaryToNat.comp'
    ((ComputableInPolyTime.snd encNat encUnary).comp' hhd)

/-- `cnfToExLin` is computable in polynomial time. -/
theorem computableInPolyTime_cnfToExLin :
    ComputableInPolyTime cnfToExLin encCNF encExLinFormula := by
  have hvars : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_vars
  have hnumBound := (ComputableInPolyTime.length_list encNat).comp' hvars
  have hlit : ComputableInPolyTime
      (fun p : List ℕ × Literal ℕ =>
        let idx := idxOfList p.1 p.2.1
        let atom := BoolFormula.atom (.lt (.single (-1) idx))
        if p.2.2 then atom else .not atom)
      (encPair (encList encNat) (encPair encNat encBool)) (encBoolFormula encLinAtom) := by
    let enc := encPair (encList encNat) (encPair encNat encBool)
    have hidx : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => idxOfList p.1 p.2.1)
        enc encNat :=
      computableInPolyTime_idxOfList.comp'
        (ComputableInPolyTime.prod (ComputableInPolyTime.fst (encList encNat) _)
          ((ComputableInPolyTime.fst encNat encBool).comp'
            (ComputableInPolyTime.snd (encList encNat) (encPair encNat encBool))))
    have hpair :
        ComputableInPolyTime (fun p : List ℕ × Literal ℕ => ((-1 : ℤ), idxOfList p.1 p.2.1))
          enc (encPair encIntBin encNat) :=
      ComputableInPolyTime.prod (ComputableInPolyTime.const (-1 : ℤ)) hidx
    have hnil : ComputableInPolyTime (fun _ : List ℕ × Literal ℕ => ([] : List (ℤ × ℕ)))
        enc (encList (encPair encIntBin encNat)) :=
      ComputableInPolyTime.const []
    have hterms := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
      (ComputableInPolyTime.prod hpair hnil)
    have hexpr := computableInPolyTime_linExpr_mk (ComputableInPolyTime.const (0 : ℤ)) hterms
    have hatom := computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_lt.comp' hexpr)
    have hneg := computableInPolyTime_boolFormula_not hatom
    have hpol : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => p.2.2) enc encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp'
        (ComputableInPolyTime.snd (encList encNat) (encPair encNat encBool))
    exact ComputableInPolyTime.ite hpol hatom hneg
  have hclause : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ =>
        BoolFormula.disjList (p.2.map fun lit =>
          let idx := idxOfList p.1 lit.1
          let atom := BoolFormula.atom (.lt (.single (-1) idx))
          if lit.2 then atom else .not atom))
      (encPair (encList encNat) (encList (encPair encNat encBool)))
      (encBoolFormula encLinAtom) := by
    have hmapped := ComputableInPolyTime.mapWith hlit
      (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encBool)))
      (ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encBool)))
    exact (computableInPolyTime_boolFormula_disjList encLinAtom).comp' hmapped
  have hclauses := ComputableInPolyTime.mapWith hclause hvars
    (ComputableInPolyTime.of_eq (f := fun φ : CNF ℕ => φ) fun _ => rfl)
  have hbody := (computableInPolyTime_boolFormula_conjList encLinAtom).comp' hclauses
  have htuple := ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 0)
    (ComputableInPolyTime.prod hnumBound hbody)
  exact htuple.of_enc_eq fun _ => rfl

/-- `SAT` polynomial-time reduces to existential satisfiability over any strictly ordered
commutative ring `R` (`ℤ`, `ℝ`, or `ℚ`). -/
theorem sat_polyTimeReducible_exLin {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    PolyTimeReducible encCNF encExLinFormula SAT {φ : ExLinFormula | φ.IsSat R} :=
  ⟨cnfToExLin, computableInPolyTime_cnfToExLin, fun φ => (cnfToExLin_sat_iff φ).symm⟩

/-! ### Existential LIA Satisfiability (`prop:sat-presburger`) -/

/-- Satisfiability language of existential Presburger arithmetic formulas. -/
@[expose] def ExistentialLIASat : Set ExLinFormula :=
  {φ | φ.IsSat ℤ}

/-- Polynomial-time verifier for `ExistentialLIASat`: truncates the integer witness to
`numFree + numBound` coordinates and evaluates `φ.body` directly via integer arithmetic. -/
@[expose] def checkLIASat (p : ExLinFormula × List ℤ) : Bool :=
  let vals := p.2.take (p.1.numFree + p.1.numBound)
  p.1.body.evalBool (LinAtom.evalIntBool vals)

/-- `LinAtom.evalIntBool` agrees with `LinAtom.eval` on `fun v => w.getD v 0`. -/
theorem LinAtom.evalIntBool_eq_true_iff (w : List ℤ) (a : LinAtom) :
    a.evalIntBool w = true ↔ a.eval (fun v => w.getD v 0) := by
  cases a <;> simp [LinExpr.evalInt_eq_eval]

theorem mem_existentialLIASat_of_check {φ : ExLinFormula} {w : List ℤ}
    (h : checkLIASat (φ, w) = true) : φ ∈ ExistentialLIASat := by
  let z : Fin φ.numFree → ℤ := fun i => w.getD i.val 0
  let u : Fin φ.numBound → ℤ := fun j => w.getD (φ.numFree + j.val) 0
  have heq : ∀ v : ℕ, (w.take (φ.numFree + φ.numBound)).getD v 0 = extend2 z u v := by
    intro v
    by_cases h1 : v < φ.numFree
    · rw [extend2_left z u h1]
      simp only [z, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : v < φ.numFree + φ.numBound)]
    · by_cases h2 : v - φ.numFree < φ.numBound
      · have hv : φ.numFree + (v - φ.numFree) = v := by omega
        have hlt : v < φ.numFree + φ.numBound := by omega
        conv_rhs => rw [← hv]
        rw [extend2_right z u h2]
        simp only [u, hv, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
      · rw [extend2_ge z u (by omega)]
        have hlen : (w.take (φ.numFree + φ.numBound)).length ≤ v := by
          simp only [List.length_take]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
  refine ⟨z, u, ?_⟩
  simp only [checkLIASat, BoolFormula.evalBool_eq_true_iff] at h
  refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mp h
  rw [LinAtom.evalIntBool_eq_true_iff]
  have hfun : (fun v => (w.take (φ.numFree + φ.numBound)).getD v 0) = extend2 z u :=
    funext heq
  rw [hfun]

/-- Small integer solution bound for a list of linear atoms whose encodings have length at most
`L`: any integer assignment `x₀ : Fin N → ℤ` can be replaced by a bounded integer assignment `x`
inducing the exact same truth values on every atom in `atoms`. -/
theorem exists_small_lia_atoms {N L : ℕ} (hL_pos : 1 ≤ L) (atoms : List LinAtom)
    (hlen_atom : ∀ a ∈ atoms, (encLinAtom a).length ≤ L) (x₀ : Fin N → ℤ) :
    ∃ x : Fin N → ℤ,
      (∀ a ∈ atoms, a.eval (extendFin x) ↔ a.eval (extendFin x₀)) ∧
      ∀ j, |x j| ≤
        (nonnegIntSolutionBound (2 * atoms.length) (2 * N + 2 * atoms.length)
          (2 ^ (2 * L) + 1) : ℕ) := by
  classical
  set K := atoms.length
  let rowExpr : Fin (2 * K) → (ℤ × LinExpr) := fun i =>
    let a := atoms[i.val / 2]'(by omega)
    match a with
    | .lt e =>
      if e.eval (extendFin x₀) < 0 then (-1, e) else (0, e.neg)
    | .eq e =>
      if e.eval (extendFin x₀) = 0 then
        if i.val % 2 = 0 then (0, e) else (0, e.neg)
      else if e.eval (extendFin x₀) < 0 then (-1, e) else (-1, e.neg)
  let A : Matrix (Fin (2 * K)) (Fin N) ℤ := fun i j => (rowExpr i).2.coeff j.val
  let b : Fin (2 * K) → ℤ := fun i => (rowExpr i).1 - (rowExpr i).2.const
  have heval_lin : ∀ (e : LinExpr) (x : Fin N → ℤ),
      e.eval (extendFin x) = e.const + ∑ j : Fin N, e.coeff j.val * x j := by
    intro e x
    simp only [LinExpr.eval_eq_const_add_sum, Int.cast_id]
    congr 1
    have hsplit := LinExpr.eval_eq_const_add_filter (extendFin x) e (fun p => decide (p.2 < N))
    have hzero : ((e.terms.filter fun p => !decide (p.2 < N)).map
        fun q => q.1 * extendFin x q.2).sum = 0 := by
      have h0 : ∀ l : List (ℤ × ℕ), (∀ p ∈ l, N ≤ p.2) →
          (l.map fun q => q.1 * extendFin x q.2).sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons,
            extendFin_of_ge x (hl p (by simp)), mul_zero, zero_add]
          exact ih fun q hq => hl q (by simp [hq])
      apply h0
      intro p hp
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
      exact hp.2
    have hfilt_eq : LinExpr.eval (extendFin x) ⟨0, e.terms.filter fun p => decide (p.2 < N)⟩ =
        ∑ j : Fin N, e.coeff j.val * x j := by
      have hsub := LinExpr.eval_eq_const_add_sum_fin (extendFin x)
        ⟨0, e.terms.filter fun p => decide (p.2 < N)⟩
        (fun p hp => (decide_eq_true_eq.mp (List.mem_filter.mp hp).2))
      simp only [Int.cast_id, zero_add, extendFin_of_lt _ (Fin.isLt _)] at hsub
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [LinExpr.coeff_eq_sum_filter]
      have hff : (e.terms.filter fun p => decide (p.2 < N)).filter (fun p => p.2 == j.val) =
          e.terms.filter (fun p => p.2 == j.val) := by
        rw [List.filter_filter]
        refine List.filter_congr fun p _ => ?_
        by_cases hp : p.2 = j.val
        · simp [hp, j.isLt]
        · simp [hp]
      rw [hff]
    simp only [LinExpr.eval_eq_const_add_sum, Int.cast_id] at hsplit hfilt_eq
    linarith
  have hAx₀ : A *ᵥ x₀ ≤ b := by
    intro i
    simp only [mulVec, dotProduct, A, b]
    dsimp only [rowExpr]
    cases hget : atoms[i.val / 2]'(by omega) with
    | lt e =>
      dsimp only
      split_ifs with hlt
      · have h := heval_lin e x₀; linarith
      · have h := heval_lin e.neg x₀; rw [LinExpr.eval_neg] at h; linarith
    | eq e =>
      dsimp only
      split_ifs with heq hpar hlt
      · have h := heval_lin e x₀; linarith
      · have h := heval_lin e.neg x₀; rw [LinExpr.eval_neg] at h; linarith
      · have h := heval_lin e x₀; linarith
      · have h := heval_lin e.neg x₀; rw [LinExpr.eval_neg] at h
        have hgt : 1 ≤ e.eval (extendFin x₀) := by omega
        linarith
  have hcoeff_neg : ∀ (e : LinExpr) (v : ℕ), e.neg.coeff v = -e.coeff v := fun e v => by
    simp only [LinExpr.neg_terms, LinExpr.coeff_eq_sum_filter]
    induction e.terms with
    | nil => simp
    | cons p rest ih =>
      by_cases hp : (p.2 == v) = true
      · simp only [List.map_cons, List.filter_cons, hp, ↓reduceIte, List.sum_cons, ih]; ring
      · have hpf : (p.2 == v) = false := Bool.eq_false_iff.mpr hp
        simp only [List.map_cons, List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, ih]
  have hlen_expr : ∀ (e : LinExpr), (.lt e ∈ atoms ∨ .eq e ∈ atoms) →
      (encLinExpr e).length ≤ L := by
    intro e he
    rcases he with h | h
    · have h1 := hlen_atom (.lt e) h
      have h2 : (encLinExpr e).length ≤ (encLinAtom (.lt e)).length := by
        change _ ≤ (encSum encLinExpr encLinExpr (.inl e)).length; simp
      exact h2.trans h1
    · have h1 := hlen_atom (.eq e) h
      have h2 : (encLinExpr e).length ≤ (encLinAtom (.eq e)).length := by
        change _ ≤ (encSum encLinExpr encLinExpr (.inr e)).length; simp
      exact h2.trans h1
  have hB_aux : ∀ m : ℕ, m ≤ L → m * 2 ^ m ≤ 2 ^ (2 * L) := fun m hm => by
    have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    calc m * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, two_mul]
      _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : ∀ i j, |A i j| ≤ (2 ^ (2 * L) : ℕ) := by
    intro i j
    have ha_mem : atoms[i.val / 2]'(by omega) ∈ atoms := List.getElem_mem _
    have hcoeff_e : ∀ e : LinExpr, (encLinExpr e).length ≤ L →
        |e.coeff j.val| ≤ (2 ^ (2 * L) : ℕ) ∧ |e.neg.coeff j.val| ≤ (2 ^ (2 * L) : ℕ) := by
      intro e he
      have hc := abs_coeff_le_of_encLinExpr e j.val
      have hb := hB_aux _ he
      have h1 : |e.coeff j.val| ≤ (2 ^ (2 * L) : ℕ) := hc.trans (by exact_mod_cast hb)
      exact ⟨h1, by rw [hcoeff_neg, abs_neg]; exact h1⟩
    simp only [A, rowExpr]
    cases hget : atoms[i.val / 2]'(by omega) with
    | lt e =>
      have he := hlen_expr e (Or.inl (hget ▸ ha_mem))
      dsimp only
      split_ifs <;> [exact (hcoeff_e e he).1; exact (hcoeff_e e he).2]
    | eq e =>
      have he := hlen_expr e (Or.inr (hget ▸ ha_mem))
      dsimp only
      split_ifs <;> [exact (hcoeff_e e he).1; exact (hcoeff_e e he).2;
        exact (hcoeff_e e he).1; exact (hcoeff_e e he).2]
  have hb : ∀ i, |b i| ≤ (2 ^ (2 * L) : ℕ) := by
    intro i
    have ha_mem : atoms[i.val / 2]'(by omega) ∈ atoms := List.getElem_mem _
    have hconst_e : ∀ (e : LinExpr) (c : ℤ), (encLinExpr e).length ≤ L → (c = 0 ∨ c = -1) →
        |c - e.const| ≤ (2 ^ (2 * L) : ℕ) ∧ |c - e.neg.const| ≤ (2 ^ (2 * L) : ℕ) := by
      intro e c he hc
      have h1 := abs_const_le_two_pow_encLinExpr e
      have hpow : (2 ^ (encLinExpr e).length : ℕ) + 1 ≤ 2 ^ (2 * L) := by
        have hp1 : 2 ^ (encLinExpr e).length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) he
        have hp2 : 2 ^ L + 1 ≤ 2 ^ (2 * L) := by
          have : 2 ^ L + 2 ^ L ≤ 2 ^ (2 * L) := by
            calc 2 ^ L + 2 ^ L = 2 * 2 ^ L := by ring
              _ = 2 ^ (L + 1) := by rw [pow_succ']
              _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
          have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by omega)
          omega
        omega
      have hpowZ : (|e.const| : ℤ) + 1 ≤ (2 ^ (2 * L) : ℕ) := by
        have h1' : |e.const| ≤ (2 ^ (encLinExpr e).length : ℕ) := h1
        have hpowZ' : ((2 ^ (encLinExpr e).length : ℕ) : ℤ) + 1 ≤ ((2 ^ (2 * L) : ℕ) : ℤ) := by
          exact_mod_cast hpow
        linarith
      have hnegc : e.neg.const = -e.const := rfl
      rcases hc with rfl | rfl
      · constructor
        · rw [zero_sub, abs_neg]; linarith
        · rw [hnegc, zero_sub, neg_neg]; linarith
      · constructor
        · have htr := abs_sub (-1 : ℤ) e.const
          have h1abs : |(-1 : ℤ)| = 1 := by decide
          linarith
        · rw [hnegc]
          have htr := abs_sub (-1 : ℤ) (-e.const)
          rw [abs_neg, abs_one, abs_neg] at htr
          linarith
    simp only [b, rowExpr]
    cases hget : atoms[i.val / 2]'(by omega) with
    | lt e =>
      have he := hlen_expr e (Or.inl (hget ▸ ha_mem))
      dsimp only
      split_ifs
      · exact (hconst_e e (-1) he (Or.inr rfl)).1
      · exact (hconst_e e 0 he (Or.inl rfl)).2
    | eq e =>
      have he := hlen_expr e (Or.inr (hget ▸ ha_mem))
      dsimp only
      split_ifs
      · exact (hconst_e e 0 he (Or.inl rfl)).1
      · exact (hconst_e e 0 he (Or.inl rfl)).2
      · exact (hconst_e e (-1) he (Or.inr rfl)).1
      · exact (hconst_e e (-1) he (Or.inr rfl)).2
  obtain ⟨x, hx, hxB⟩ := exists_int_mulVec_le_abs_le hA hb hAx₀
  refine ⟨x, ?_, ?_⟩
  · intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨idx, hidx, rfl⟩ := ha
    have hrow0 := hx ⟨2 * idx, by omega⟩
    have hrow1 := hx ⟨2 * idx + 1, by omega⟩
    simp only [mulVec, dotProduct, A, b, rowExpr] at hrow0 hrow1
    have hdiv0 : 2 * idx / 2 = idx := by omega
    have hdiv1 : (2 * idx + 1) / 2 = idx := by omega
    have hmod0 : 2 * idx % 2 = 0 := by omega
    have hmod1 : (2 * idx + 1) % 2 = 1 := by omega
    simp only [hdiv0, hdiv1, hmod0, hmod1] at hrow0 hrow1
    cases hget : atoms[idx] with
    | lt e =>
      rw [hget] at hrow0
      have he := heval_lin e x
      have hen := heval_lin e.neg x
      rw [LinExpr.eval_neg] at hen
      simp only [LinAtom.eval_lt]
      by_cases hlt : e.eval (extendFin x₀) < 0
      · simp only [hlt, ↓reduceIte] at hrow0
        exact ⟨fun _ => hlt, fun _ => by linarith⟩
      · simp only [hlt, ↓reduceIte] at hrow0
        exact ⟨fun h => False.elim (by linarith), fun h => False.elim (hlt h)⟩
    | eq e =>
      rw [hget] at hrow0 hrow1
      have he := heval_lin e x
      have hen := heval_lin e.neg x
      rw [LinExpr.eval_neg] at hen
      simp only [LinAtom.eval_eq]
      by_cases heq0 : e.eval (extendFin x₀) = 0
      · simp only [heq0, ↓reduceIte, one_ne_zero] at hrow0 hrow1
        exact ⟨fun _ => heq0, fun _ => by linarith⟩
      · simp only [heq0, ↓reduceIte] at hrow0
        by_cases hlt : e.eval (extendFin x₀) < 0
        · simp only [hlt, ↓reduceIte] at hrow0
          exact ⟨fun h => False.elim (by linarith), fun h => False.elim (heq0 h)⟩
        · simp only [hlt, ↓reduceIte] at hrow0
          exact ⟨fun h => False.elim (by linarith), fun h => False.elim (heq0 h)⟩
  · intro j
    have hj := hxB j
    simpa [Fintype.card_fin] using hj

/-- Small integer solution bound for existential Presburger formulas: every satisfiable
`ExLinFormula` admits a bounded integer assignment `x : Fin (φ.numFree + φ.numBound) → ℤ`. -/
theorem exists_small_lia_sol {φ : ExLinFormula} (hφ : φ.IsSat ℤ) :
    ∃ x : Fin (φ.numFree + φ.numBound) → ℤ,
      φ.body.eval (LinAtom.eval (extendFin x)) ∧
      ∀ j, |x j| ≤
        (nonnegIntSolutionBound (2 * φ.body.atoms.length)
          (2 * (φ.numFree + φ.numBound) + 2 * φ.body.atoms.length)
          (2 ^ (2 * (encExLinFormula φ).length) + 1) : ℕ) := by
  obtain ⟨z₀, w₀, hsat⟩ := hφ
  let x₀ : Fin (φ.numFree + φ.numBound) → ℤ := fun j => extend2 z₀ w₀ j.val
  have hext₀ : extendFin x₀ = extend2 z₀ w₀ := by
    funext i
    by_cases hi : i < φ.numFree + φ.numBound
    · simp [hi, x₀]
    · rw [extendFin_of_ge _ (by omega), extend2_ge _ _ (by omega)]
  have hL_pos : 1 ≤ (encExLinFormula φ).length := by
    change 1 ≤ (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))
      (φ.numFree, φ.numBound, φ.body)).length
    simp only [length_encPair]; omega
  obtain ⟨x, hagree, hbound⟩ := exists_small_lia_atoms hL_pos φ.body.atoms
    (fun a ha => (length_encAtom_le_of_mem_atoms encLinAtom ha).trans
      (length_body_le_encExLinFormula φ)) x₀
  exact ⟨x, (BoolFormula.eval_congr_atoms hagree).mpr (hext₀ ▸ hsat), hbound⟩

private noncomputable def witnessPolyLIA : Polynomial ℕ :=
  let k := (6 * Polynomial.X) ^ 2 + 2 +
    6 * Polynomial.X * (2 * Polynomial.X + 2 * (6 * Polynomial.X + (2 * Polynomial.X + 2) + 1) + 3)
  let e := k + (6 * Polynomial.X) ^ 2 + 2 +
    6 * Polynomial.X * (2 * Polynomial.X +
      2 * (2 * (2 * Polynomial.X + 2) + 6 * Polynomial.X + k + 1) + 3)
  2 * Polynomial.X * (2 * e + 3)

private theorem exists_check_lia {φ : ExLinFormula} (hφ : φ ∈ ExistentialLIASat) :
    ∃ w : List ℤ, checkLIASat (φ, w) = true ∧
      (encList encIntBin w).length ≤ witnessPolyLIA.eval (encExLinFormula φ).length := by
  set L := (encExLinFormula φ).length
  set N := φ.numFree + φ.numBound
  set K := φ.body.atoms.length
  obtain ⟨x, hx, hxB⟩ := exists_small_lia_sol hφ
  let D := nonnegIntSolutionBound (2 * K) (2 * N + 2 * K) (2 ^ (2 * L) + 1)
  let E := nonnegIntSolutionBits (2 * L) (6 * L) (2 * L + 2)
  have hN : N ≤ 2 * L := by
    have h1 := numFree_le_length_encExLinFormula φ
    have h2 := numBound_le_length_encExLinFormula φ
    omega
  have hK : K ≤ L :=
    (length_atoms_le_encBoolFormula encLinAtom φ.body).trans (length_body_le_encExLinFormula φ)
  have hbits : D.size ≤ E := (size_nonnegIntSolutionBound_le (2 * K) (2 * N + 2 * K)
      (2 ^ (2 * L) + 1)).trans <| by
    dsimp only [nonnegIntSolutionBits, E]
    gcongr <;> first | omega | simpa [Nat.size_pow] using Nat.size_add_le_max (2 ^ (2 * L)) 1
  refine ⟨List.ofFn x, ?_, ?_⟩
  · simp only [checkLIASat, BoolFormula.evalBool_eq_true_iff]
    refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mpr hx
    rw [LinAtom.evalIntBool_eq_true_iff]
    have hfun : (fun v => ((List.ofFn x).take N).getD v 0) = extendFin x := by
      funext v
      have htake : (List.ofFn x).take N = List.ofFn x :=
        List.take_of_length_le (by simp [N])
      rw [htake]
      by_cases hv : v < φ.numFree + φ.numBound
      · simp [hv]
      · simp [hv, extendFin_of_ge x (Nat.not_lt.mp hv)]
    rw [hfun]
  · have hlen : ∀ z ∈ List.ofFn x, (encIntBin z).length ≤ E + 1 := fun z hz => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hz
      have habs : (x j).natAbs ≤ D := by
        have h := hxB j
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      rw [length_encIntBin]
      exact Nat.add_le_add_right ((Nat.size_le_size habs).trans hbits) 1
    have hlen' := length_encList_le encIntBin (List.ofFn x) hlen
    rw [List.length_ofFn] at hlen'
    have heval : witnessPolyLIA.eval L = 2 * L * (2 * E + 3) := by
      simp [witnessPolyLIA, E, nonnegIntSolutionBits, pow_two]
    rw [heval]
    calc _ ≤ N * (2 * (E + 1) + 1) := hlen'
      _ ≤ 2 * L * (2 * (E + 1) + 1) := Nat.mul_le_mul_right _ hN
      _ = 2 * L * (2 * E + 3) := by ring

private theorem computableInPolyTime_checkLIASat :
    ComputableInPolyTime checkLIASat (encPair encExLinFormula (encList encIntBin)) encBool := by
  let encIn := encPair encExLinFormula (encList encIntBin)
  have htupleIn : ComputableInPolyTime
      (fun φ : ExLinFormula => (φ.numFree, φ.numBound, φ.body))
      encExLinFormula (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hphi := ComputableInPolyTime.fst encExLinFormula (encList encIntBin)
  have htup := htupleIn.comp' hphi
  have hnf := (ComputableInPolyTime.fst encUnary _).comp' htup
  have hnb := (ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)
  have hbody := (ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)
  have hN := ComputableInPolyTime.unary_add' hnf hnb
  have hvals := ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.snd encExLinFormula (encList encIntBin)) hN
  have hAtom : ComputableInPolyTime
      (fun q : (ExLinFormula × List ℤ) × LinAtom =>
        LinAtom.evalIntBool (q.1.2.take (q.1.1.numFree + q.1.1.numBound)) q.2)
      (encPair encIn encLinAtom) encBool :=
    computableInPolyTime_linAtom_evalIntBool.comp'
      (ComputableInPolyTime.prod (hvals.comp' (ComputableInPolyTime.fst encIn encLinAtom))
        (ComputableInPolyTime.snd encIn encLinAtom))
  exact computableInPolyTime_boolFormula_evalBool hbody hAtom

/-- Existential Presburger arithmetic satisfiability is in `NP`. -/
theorem existentialLIASat_mem_NP : ExistentialLIASat ∈ NP encExLinFormula :=
  mem_NP_of_check (.list .intBin) computableInPolyTime_checkLIASat
    (fun _ _ h => mem_existentialLIASat_of_check h)
    (fun _ h => exists_check_lia h)

/-- **Proposition `prop:sat-presburger`** (`main.tex:727-729`):
Satisfiability of existential formulas in Presburger arithmetic is `NP`-complete. -/
theorem existentialLIASat_npComplete : NPComplete encExLinFormula ExistentialLIASat :=
  ⟨existentialLIASat_mem_NP,
    CookLevin.SAT_npHard.trans (sat_polyTimeReducible_exLin (R := ℤ))⟩

end Papers.arxiv_2311_04031
