module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
public import Papers.arxiv_2304_02524.MonotoneSAT
public import Papers.arxiv_2304_02524.PermanentCycleCover

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi

/-!
# Appendix D (Part 2): Polynomial-Time Reduction `#MON-2SAT → IntPermanent`

Completes Appendix D (, `qpl_paper.tex:827–875`) of Laakkonen, Meichanetzidis,
and van de Wetering (`arXiv:2304.02524`) by formalizing the polynomial-time compiler
`monTwoSATToPermTable`, its exact permanent identity `IntPermanent_monTwoSATToPermTable`, and the
`#P`-hardness of `IntPermanent` via `#MON-2SAT` (`intPermanent_sharpPHard_via_monTwoSAT`) without
passing through `#3SAT`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Compiler `monTwoSATToPermTable` and Polynomial-Time Certificate -/

private lemma exists_of_all_ne_true {α : Type*} {l : List α} {p : α → Bool}
    (h : ¬(l.all p = true)) : ∃ x ∈ l, p x = false := by
  have hnot : ¬∀ x ∈ l, p x = true := mt List.all_eq_true.mpr h
  push Not at hnot
  obtain ⟨x, hx, hnx⟩ := hnot
  exact ⟨x, hx, Bool.eq_false_iff.mpr hnx⟩

private lemma computableInPolyTime_allList {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → List β} {p : β → Bool}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hp : ComputableInPolyTime p encB encBool) :
    ComputableInPolyTime (fun a ↦ (f a).all p) encA encBool := by
  have hnotp : ComputableInPolyTime (fun b ↦ !p b) encB encBool :=
    (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp hp
  have hbad := ComputableInPolyTime.filterWithInput (test := fun (_ : α) (b : β) ↦ !p b) hf
    ((hnotp.comp (ComputableInPolyTime.snd encA encB)).of_enc_eq fun _ ↦ rfl)
  have hlenB := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encB).comp hbad)
  have heq0 : ComputableInPolyTime (fun n : ℕ ↦ n == 0) encNat encBool :=
    (ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1)).of_enc_eq fun n ↦ by rcases n with _ | _ <;> rfl
  refine (heq0.comp hlenB).of_enc_eq fun a ↦ ?_
  congr 1
  by_cases h : ((f a).all p) = true
  · have hemp : ((f a).filter fun b ↦ !p b) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [List.all_eq_true.mp h b hb]
    simp [h, hemp]
  · obtain ⟨b, hb, hnb⟩ := exists_of_all_ne_true h
    have hpos : 0 < ((f a).filter fun b ↦ !p b).length :=
      List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hb, by simp [hnb]⟩))
    simp [Bool.eq_false_iff.mpr h, Nat.ne_of_gt hpos]

/-- Normalized positive CNF clauses extracted from a monotone `2-SAT` instance `φ`. -/
def monTwoSATNormalizedClauses (φ : DeclaredCNF) : CNF ℕ :=
  let ψ : CNF ℕ :=
    if φ.formula.all fun c ↦ c.all fun l ↦ l.2 then φ.formula
    else φ.formula.map fun c ↦ c.map fun l ↦ (l.1, !l.2)
  normCNF φ.numVars ψ

/-- Clause-variable pair list encoding `monTwoSATNormalizedClauses φ` plus `z_0` pinning edges. -/
def monTwoSATPairNatList (φ : DeclaredCNF) : List (ℕ × ℕ) :=
  let Cs := monTwoSATNormalizedClauses φ
  let n := φ.numVars
  (Cs.map fun c ↦ ((c.getD 0 (0, true)).1, (c.getD (if c.length == 2 then 1 else 0) (0, true)).1))
    ++ [(n, n)] ++ (List.range n).map fun v ↦ (v, n)

private def monTwoSATPermEntryNat (n : ℕ) (pairs : List (ℕ × ℕ)) (u w : ℕ) : ℤ :=
  let N := n + 1
  let m := pairs.length
  let slotsOf (v : ℕ) : List (ℕ × Bool) :=
    ((List.range m).flatMap fun j ↦ [(j, false), (j, true)]).filter fun p ↦
      (if p.2 then (pairs.getD p.1 (0, 0)).2 else (pairs.getD p.1 (0, 0)).1) == v
  let slotIdx (p : ℕ × Bool) : ℕ := N + 4 * p.1 + (if p.2 then 1 else 0)
  if u < N then
    if u == w then 1
    else
      let L := slotsOf u
      if L.isEmpty then 0 else if w == slotIdx (L.getD 0 (0, false)) then 1 else 0
  else
    let j₁ := (u - N) / 4
    let k₁ := (u - N) % 4
    if k₁ < 2 then
      let p : ℕ × Bool := (j₁, k₁ == 1)
      let v := if p.2 then (pairs.getD j₁ (0, 0)).2 else (pairs.getD j₁ (0, 0)).1
      let L := slotsOf v
      let r := L.idxOf p
      let nextW := if r + 1 < L.length then slotIdx (L.getD (r + 1) (0, false)) else v
      if w == nextW then 1
      else if w < N then 0
      else
        let j₂ := (w - N) / 4
        let k₂ := (w - N) % 4
        if j₁ == j₂ then
          permClauseGadgetMatrix ⟨k₁, Nat.mod_lt _ (by decide)⟩ ⟨k₂, Nat.mod_lt _ (by decide)⟩
        else 0
    else
      if w < N then 0
      else
        let j₂ := (w - N) / 4
        let k₂ := (w - N) % 4
        if j₁ == j₂ then
          permClauseGadgetMatrix ⟨k₁, Nat.mod_lt _ (by decide)⟩ ⟨k₂, Nat.mod_lt _ (by decide)⟩
        else 0

/-- Polynomial-time compiler `monTwoSATToPermTable` mapping a monotone `2-SAT` instance `φ` to the
dense integer adjacency matrix of `G_φ` (`qpl_paper.tex:827–866`). -/
def monTwoSATToPermTable (φ : DeclaredCNF) : List (List ℤ) :=
  if φ.wellFormed && (φ.formula.all fun c ↦ decide (c.length ≤ 2)) &&
      ((φ.formula.all fun c ↦ c.all fun l ↦ l.2) ||
       (φ.formula.all fun c ↦ c.all fun l ↦ !l.2)) then
    let Cs := monTwoSATNormalizedClauses φ
    if Cs.any fun c ↦ c.isEmpty then
      [[0]]
    else
      let pairs := monTwoSATPairNatList φ
      let V := (φ.numVars + 1) + 4 * pairs.length
      (List.range V).map fun u ↦
        (List.range V).map fun w ↦ monTwoSATPermEntryNat φ.numVars pairs u w
  else
    [[0]]

theorem computableInPolyTime_monTwoSATToPermTable :
    ComputableInPolyTime monTwoSATToPermTable encUnaryDeclaredCNF encIntTable := by
  have hn : ComputableInPolyTime DeclaredCNF.numVars encUnaryDeclaredCNF encUnary :=
    computableInPolyTime_declaredNumVars
  have hnB : ComputableInPolyTime DeclaredCNF.numVars encUnaryDeclaredCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hform : ComputableInPolyTime DeclaredCNF.formula encUnaryDeclaredCNF encCNF :=
    computableInPolyTime_declaredFormula
  have hclLen : ComputableInPolyTime (fun c : Clause ℕ ↦ c.length) (encClause encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_list (encPair encNat encBool))
  have heq0 : ComputableInPolyTime (fun n : ℕ ↦ n == 0) encNat encBool :=
    (ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1)).of_enc_eq fun n ↦ by rcases n with _ | k <;> rfl
  have heq2 : ComputableInPolyTime (fun n : ℕ ↦ n == 2) encNat encBool := by
    have hlt3 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 3)
    have hlt2 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2)
    exact ((ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && !q.2)).comp
      (hlt3.prod hlt2)).of_enc_eq fun n ↦ by rcases n with _ | _ | _ | k <;> rfl
  have hall2 : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.formula.all fun c ↦ decide (c.length ≤ 2))
      encUnaryDeclaredCNF encBool := by
    refine computableInPolyTime_allList hform ?_
    have hl := ComputableInPolyTime.length_list (encPair encNat encBool)
    fun_prop
  have hallPosCl : ComputableInPolyTime (fun c : Clause ℕ ↦ c.all fun l ↦ l.2)
      (encClause encNat) encBool :=
    computableInPolyTime_allList (ComputableInPolyTime.id' (encIn := encClause encNat))
      (ComputableInPolyTime.snd encNat encBool)
  have hallNegCl : ComputableInPolyTime (fun c : Clause ℕ ↦ c.all fun l ↦ !l.2)
      (encClause encNat) encBool :=
    computableInPolyTime_allList (ComputableInPolyTime.id' (encIn := encClause encNat))
      ((ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
        (ComputableInPolyTime.snd encNat encBool))
  have hallPos : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.formula.all fun c ↦ c.all fun l ↦ l.2)
      encUnaryDeclaredCNF encBool :=
    computableInPolyTime_allList hform hallPosCl
  have hallNeg : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.formula.all fun c ↦ c.all fun l ↦ !l.2)
      encUnaryDeclaredCNF encBool :=
    computableInPolyTime_allList hform hallNegCl
  have hvalid : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        φ.wellFormed && (φ.formula.all fun c ↦ decide (c.length ≤ 2)) &&
          ((φ.formula.all fun c ↦ c.all fun l ↦ l.2) ||
           (φ.formula.all fun c ↦ c.all fun l ↦ !l.2)))
      encUnaryDeclaredCNF encBool := by
    have hp1 := (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun q : Bool × Bool ↦ q.1 && q.2)).comp
      (computableInPolyTime_declaredWellFormed.prod hall2)
    have hp2 := (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun q : Bool × Bool ↦ q.1 || q.2)).comp
      (hallPos.prod hallNeg)
    exact (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun q : Bool × Bool ↦ q.1 && q.2)).comp (hp1.prod hp2)
  have hflip : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.formula.map fun c ↦ c.map fun l ↦ ((l.1, !l.2) : Literal ℕ))
      encUnaryDeclaredCNF encCNF := by
    refine ComputableInPolyTime.mapWithInput hform ?_
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _) ?_
    have hl := ComputableInPolyTime.snd
      (encPair encUnaryDeclaredCNF (encClause encNat)) (encPair encNat encBool)
    fun_prop
  have hCs : ComputableInPolyTime monTwoSATNormalizedClauses encUnaryDeclaredCNF encCNF := by
    have hψ := hallPos.ite hform hflip
    exact computableInPolyTime_normCNF.comp (computableInPolyTime_declaredCNFMk hn hψ)
  have hanyEmp : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ (monTwoSATNormalizedClauses φ).any fun c ↦ c.isEmpty)
      encUnaryDeclaredCNF encBool := by
    have hise : ComputableInPolyTime (List.isEmpty : Clause ℕ → Bool)
        (encClause encNat) encBool :=
      (heq0.comp hclLen).of_enc_eq fun c ↦ by cases c <;> rfl
    have hfiltE := ComputableInPolyTime.filterWithInput
      (test := fun (_ : DeclaredCNF) (c : Clause ℕ) ↦ c.isEmpty) hCs
      ((hise.comp (ComputableInPolyTime.snd encUnaryDeclaredCNF (encClause encNat))).of_enc_eq
        fun _ ↦ rfl)
    have hlenE := ComputableInPolyTime.unary_to_binary.comp (CNF.computableInPolyTime_length hfiltE)
    refine ((ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
      (heq0.comp hlenE)).of_enc_eq fun φ ↦ ?_
    congr 1
    by_cases h : ((monTwoSATNormalizedClauses φ).any fun c ↦ c.isEmpty) = true
    · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
      have hpos : 0 < ((monTwoSATNormalizedClauses φ).filter fun c ↦ c.isEmpty).length :=
        List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, he⟩))
      simp [h, Nat.ne_of_gt hpos]
    · have hemp : ((monTwoSATNormalizedClauses φ).filter fun c ↦ c.isEmpty) = [] :=
        List.filter_eq_nil_iff.mpr fun c hc he ↦ h (List.any_eq_true.mpr ⟨c, hc, he⟩)
      simp [Bool.eq_false_iff.mpr h, hemp]
  have hpairs : ComputableInPolyTime monTwoSATPairNatList
      encUnaryDeclaredCNF (encList (encPair encNat encNat)) := by
    have hp1 : ComputableInPolyTime
        (fun φ : DeclaredCNF ↦
          (monTwoSATNormalizedClauses φ).map fun c ↦
            ((c.getD 0 (0, true)).1,
             (c.getD (if c.length == 2 then 1 else 0) (0, true)).1))
        encUnaryDeclaredCNF (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput hCs ?_
      have hc := ComputableInPolyTime.snd encUnaryDeclaredCNF (encClause encNat)
      have hl0 := ComputableInPolyTime.listGetDWithInput hc
        (ComputableInPolyTime.const (encOut := encUnary) 0) ((0, true) : Literal ℕ)
      have his2 := heq2.comp (hclLen.comp hc)
      have hidx1 := his2.ite (ComputableInPolyTime.const (encOut := encUnary) 1)
        (ComputableInPolyTime.const (encOut := encUnary) 0)
      have hl1 := ComputableInPolyTime.listGetDWithInput hc hidx1 ((0, true) : Literal ℕ)
      exact ((ComputableInPolyTime.fst encNat encBool).comp hl0).prod
        ((ComputableInPolyTime.fst encNat encBool).comp hl1)
    have hp2 : ComputableInPolyTime (fun φ : DeclaredCNF ↦ [(φ.numVars, φ.numVars)])
        encUnaryDeclaredCNF (encList (encPair encNat encNat)) := by fun_prop
    have hp3 : ComputableInPolyTime
        (fun φ : DeclaredCNF ↦ (List.range φ.numVars).map fun v ↦ (v, φ.numVars))
        encUnaryDeclaredCNF (encList (encPair encNat encNat)) := by
      have hrng : ComputableInPolyTime (fun φ : DeclaredCNF ↦ List.range φ.numVars)
          encUnaryDeclaredCNF (encList encUnary) := by fun_prop
      refine ComputableInPolyTime.mapWithInput hrng ?_
      have hvB := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encUnaryDeclaredCNF encUnary)
      have hnB' := hnB.comp (ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary)
      exact hvB.prod hnB'
    have hc12 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hp1.prod hp2)
    exact (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hc12.prod hp3)
  have hmU : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (monTwoSATPairNatList φ).length)
      encUnaryDeclaredCNF encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hpairs
  have hNU : ComputableInPolyTime (fun φ : DeclaredCNF ↦ φ.numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hVU : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ (φ.numVars + 1) + 4 * (monTwoSATPairNatList φ).length)
      encUnaryDeclaredCNF encUnary := by
    have h2m := ComputableInPolyTime.unary_add' hmU hmU
    have h4m := (ComputableInPolyTime.unary_add' h2m h2m).of_enc_eq fun φ ↦ by
      have : ((monTwoSATPairNatList φ).length + (monTwoSATPairNatList φ).length) +
          ((monTwoSATPairNatList φ).length + (monTwoSATPairNatList φ).length) =
          4 * (monTwoSATPairNatList φ).length := by omega
      rw [this]
    exact ComputableInPolyTime.unary_add' hNU h4m
  have hentry : ComputableInPolyTime
      (fun t : (DeclaredCNF × ℕ) × ℕ ↦
        monTwoSATPermEntryNat t.1.1.numVars (monTwoSATPairNatList t.1.1) t.1.2 t.2)
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encIntBin := by
    let encIn := encPair (encPair encUnaryDeclaredCNF encUnary) encUnary
    have hqu := ComputableInPolyTime.fst (encPair encUnaryDeclaredCNF encUnary) encUnary
    have hwU := ComputableInPolyTime.snd (encPair encUnaryDeclaredCNF encUnary) encUnary
    have hphi := (ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary).comp hqu
    have huU := (ComputableInPolyTime.snd encUnaryDeclaredCNF encUnary).comp hqu
    have huB : ComputableInPolyTime (fun t : (DeclaredCNF × ℕ) × ℕ ↦ t.1.2) encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp huU
    have hwB : ComputableInPolyTime (fun t : (DeclaredCNF × ℕ) × ℕ ↦ t.2) encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp hwU
    have hNU' := hNU.comp hphi
    have hNB : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ t.1.1.numVars + 1) encIn encNat :=
      (ComputableInPolyTime.unary_to_binary.comp hNU').of_enc_eq fun _ ↦ rfl
    have hmU' : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ (monTwoSATPairNatList t.1.1).length) encIn encUnary :=
      (hmU.comp hphi).of_enc_eq fun _ ↦ rfl
    have hpairs' : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ monTwoSATPairNatList t.1.1)
        encIn (encList (encPair encNat encNat)) :=
      (hpairs.comp hphi).of_enc_eq fun _ ↦ rfl
    have hnatEq {α : Type} {encA : α ↪ List Bool} {f g : α → ℕ}
        (hf : ComputableInPolyTime f encA encNat) (hg : ComputableInPolyTime g encA encNat) :
        ComputableInPolyTime (fun a ↦ f a == g a) encA encBool := by
      have h1 := ComputableInPolyTime.binary_lt' hf hg
      have h2 := ComputableInPolyTime.binary_lt' hg hf
      refine ((ComputableInPolyTime.of_finite (encOut := encBool)
        (fun q : Bool × Bool ↦ !q.1 && !q.2)).comp
        (h1.prod h2)).of_enc_eq fun a ↦ ?_
      congr 1
      dsimp only [Function.comp_apply]
      rcases lt_trichotomy (f a) (g a) with h | h | h
      · simp [h, Nat.ne_of_lt h, not_lt.mpr h.le]
      · simp [h]
      · simp [h, Nat.ne_of_gt h, not_lt.mpr h.le]
    let allSlots (t : (DeclaredCNF × ℕ) × ℕ) : List (ℕ × Bool) :=
      (List.range (monTwoSATPairNatList t.1.1).length).flatMap fun j ↦ [(j, false), (j, true)]
    have hallSlots : ComputableInPolyTime allSlots encIn (encList (encPair encNat encBool)) := by
      have hrngM : ComputableInPolyTime
          (fun t : (DeclaredCNF × ℕ) × ℕ ↦ List.range (monTwoSATPairNatList t.1.1).length) encIn
          (encList encUnary) :=
        ComputableInPolyTime.range.comp hmU'
      refine ComputableInPolyTime.flatMapWithInput
        (f := fun (_ : (DeclaredCNF × ℕ) × ℕ) (j : ℕ) ↦ [(j, false), (j, true)]) hrngM ?_
      have hjB : ComputableInPolyTime (fun q : ((DeclaredCNF × ℕ) × ℕ) × ℕ ↦ q.2)
          (encPair encIn encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary)
      fun_prop
    have hslotsOf (vFn : (DeclaredCNF × ℕ) × ℕ → ℕ)
        (hv : ComputableInPolyTime vFn encIn encNat) :
        ComputableInPolyTime
          (fun t : (DeclaredCNF × ℕ) × ℕ ↦ (allSlots t).filter fun p ↦
            (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
             else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == vFn t)
          encIn (encList (encPair encNat encBool)) := by
      refine ComputableInPolyTime.filterWithInput
        (test := fun (t : (DeclaredCNF × ℕ) × ℕ) (p : ℕ × Bool) ↦
          (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
           else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == vFn t) hallSlots ?_
      have hs1 := ComputableInPolyTime.fst encIn (encPair encNat encBool)
      have hp := ComputableInPolyTime.snd encIn (encPair encNat encBool)
      have hp1B : ComputableInPolyTime
          (fun s : ((DeclaredCNF × ℕ) × ℕ) × (ℕ × Bool) ↦ s.2.1)
          (encPair encIn (encPair encNat encBool)) encNat :=
        ((ComputableInPolyTime.fst encNat encBool).comp hp).of_enc_eq fun _ ↦ rfl
      have hp2 : ComputableInPolyTime
          (fun s : ((DeclaredCNF × ℕ) × ℕ) × (ℕ × Bool) ↦ s.2.2)
          (encPair encIn (encPair encNat encBool)) encBool :=
        ((ComputableInPolyTime.snd encNat encBool).comp hp).of_enc_eq fun _ ↦ rfl
      have hmS : ComputableInPolyTime
          (fun s : ((DeclaredCNF × ℕ) × ℕ) × (ℕ × Bool) ↦ (monTwoSATPairNatList s.1.1.1).length)
          (encPair encIn (encPair encNat encBool)) encUnary :=
        (hmU'.comp hs1).of_enc_eq fun _ ↦ rfl
      have hpairsS : ComputableInPolyTime
          (fun s : ((DeclaredCNF × ℕ) × ℕ) × (ℕ × Bool) ↦ monTwoSATPairNatList s.1.1.1)
          (encPair encIn (encPair encNat encBool)) (encList (encPair encNat encNat)) :=
        (hpairs'.comp hs1).of_enc_eq fun _ ↦ rfl
      have hminP := ComputableInPolyTime.binary_min_unary' hmS hp1B
      have hpairGet : ComputableInPolyTime
          (fun s : ((DeclaredCNF × ℕ) × ℕ) × (ℕ × Bool) ↦
            (monTwoSATPairNatList s.1.1.1).getD s.2.1 (0, 0))
          (encPair encIn (encPair encNat encBool)) (encPair encNat encNat) := by
        refine (ComputableInPolyTime.listGetDWithInput hpairsS hminP (0, 0)).of_enc_eq
          fun ⟨t, p⟩ ↦ ?_
        congr 1
        dsimp only
        rcases le_total p.1 (monTwoSATPairNatList t.1.1).length with hle | hle
        · rw [min_eq_right hle]
        · rw [min_eq_left hle, List.getD_eq_default _ (0, 0) le_rfl,
            List.getD_eq_default _ (0, 0) hle]
      have hvarP : ComputableInPolyTime
          (fun s : ((DeclaredCNF × ℕ) × ℕ) × (ℕ × Bool) ↦
            if s.2.2 then ((monTwoSATPairNatList s.1.1.1).getD s.2.1 (0, 0)).2
            else ((monTwoSATPairNatList s.1.1.1).getD s.2.1 (0, 0)).1)
          (encPair encIn (encPair encNat encBool)) encNat :=
        (hp2.ite ((ComputableInPolyTime.snd encNat encNat).comp hpairGet)
          ((ComputableInPolyTime.fst encNat encNat).comp hpairGet)).of_enc_eq fun _ ↦ rfl
      exact hnatEq hvarP ((hv.comp hs1).of_enc_eq fun _ ↦ rfl)
    have hslotIdx (pFn : (DeclaredCNF × ℕ) × ℕ → ℕ × Bool)
        (hp : ComputableInPolyTime pFn encIn (encPair encNat encBool)) :
        ComputableInPolyTime
          (fun t : (DeclaredCNF × ℕ) × ℕ ↦
            (t.1.1.numVars + 1) + 4 * (pFn t).1 + (if (pFn t).2 then 1 else 0))
          encIn encNat := by
      have hp1 : ComputableInPolyTime (fun t : (DeclaredCNF × ℕ) × ℕ ↦ (pFn t).1) encIn encNat :=
        ((ComputableInPolyTime.fst encNat encBool).comp hp).of_enc_eq fun _ ↦ rfl
      have hp2 : ComputableInPolyTime (fun t : (DeclaredCNF × ℕ) × ℕ ↦ (pFn t).2) encIn encBool :=
        ((ComputableInPolyTime.snd encNat encBool).comp hp).of_enc_eq fun _ ↦ rfl
      have h2p := ComputableInPolyTime.binary_add' hp1 hp1
      have h4p : ComputableInPolyTime
          (fun t : (DeclaredCNF × ℕ) × ℕ ↦ 4 * (pFn t).1) encIn encNat :=
        (ComputableInPolyTime.binary_add' h2p h2p).of_enc_eq fun t ↦ by
          congr 1; omega
      have hbit := hp2.ite (ComputableInPolyTime.const (encOut := encNat) 1)
        (ComputableInPolyTime.const (encOut := encNat) 0)
      exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hNB h4p) hbit
    have huLtN := ComputableInPolyTime.binary_lt' huB hNB
    have hwLtN := ComputableInPolyTime.binary_lt' hwB hNB
    have hLu := hslotsOf (fun t ↦ t.1.2) huB
    have hLuLen : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦
          ((allSlots t).filter fun p ↦
            (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
             else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == t.1.2).length)
        encIn encNat :=
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encPair encNat encBool)).comp hLu)).of_enc_eq
        fun _ ↦ rfl
    have hLuEmp : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦
          ((allSlots t).filter fun p ↦
            (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
             else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == t.1.2).isEmpty)
        encIn encBool := by
      refine (heq0.comp hLuLen).of_enc_eq fun t ↦ ?_
      congr 1
      dsimp only [Function.comp_apply]
      set L := (allSlots t).filter fun p ↦
        (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
         else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == t.1.2
      cases L <;> rfl
    have hLu0 := ComputableInPolyTime.listGetDWithInput hLu
      (ComputableInPolyTime.const (encOut := encUnary) 0) ((0, false) : ℕ × Bool)
    have hbr_uN : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦
          if t.1.2 == t.2 then (1 : ℤ)
          else if ((allSlots t).filter fun p ↦
              (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
               else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == t.1.2).isEmpty then 0
          else if t.2 == ((t.1.1.numVars + 1) + 4 * ((((allSlots t).filter fun p ↦
              (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
               else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == t.1.2).getD 0
               (0, false)).1) +
              (if (((allSlots t).filter fun p ↦
              (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
               else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) == t.1.2).getD 0
               (0, false)).2 then 1 else 0)) then 1 else 0)
        encIn encIntBin :=
      (hnatEq huB hwB).ite (ComputableInPolyTime.const (encOut := encIntBin) 1)
        (hLuEmp.ite (ComputableInPolyTime.const (encOut := encIntBin) 0)
          ((hnatEq hwB (hslotIdx _ hLu0)).ite
            (ComputableInPolyTime.const (encOut := encIntBin) 1)
            (ComputableInPolyTime.const (encOut := encIntBin) 0)))
    have hgadLookup (k1B k2B : (DeclaredCNF × ℕ) × ℕ → ℕ)
        (hk1 : ComputableInPolyTime k1B encIn encNat)
        (hk2 : ComputableInPolyTime k2B encIn encNat) :
        ComputableInPolyTime
          (fun t : (DeclaredCNF × ℕ) × ℕ ↦
            if hk : k1B t < 4 ∧ k2B t < 4 then
              permClauseGadgetMatrix ⟨k1B t, hk.1⟩ ⟨k2B t, hk.2⟩
            else 0)
          encIn encIntBin := by
      have hcell (a b : ℕ) (z : ℤ) {rest : (DeclaredCNF × ℕ) × ℕ → ℤ}
          (hrest : ComputableInPolyTime rest encIn encIntBin) :
          ComputableInPolyTime (fun t ↦ if (k1B t == a && k2B t == b) then z else rest t)
            encIn encIntBin := by
        have hcondAB := (ComputableInPolyTime.of_finite (encOut := encBool)
          (fun q : Bool × Bool ↦ q.1 && q.2)).comp
          ((hnatEq hk1 (ComputableInPolyTime.const a)).prod
            (hnatEq hk2 (ComputableInPolyTime.const b)))
        exact hcondAB.ite (ComputableInPolyTime.const (encOut := encIntBin) z) hrest
      have htab :=
        hcell 0 2 1 (hcell 0 3 1 (hcell 1 2 1 (hcell 2 0 1 (hcell 2 1 1 (hcell 3 0 1
          (hcell 1 3 (-1) (hcell 3 1 (-1) (hcell 2 2 2 (hcell 3 3 2
            (ComputableInPolyTime.const (encOut := encIntBin) 0))))))))))
      refine htab.of_enc_eq fun t ↦ ?_
      rcases k1 : k1B t with _ | _ | _ | _ | k1' <;>
        rcases k2 : k2B t with _ | _ | _ | _ | k2' <;>
        simp [permClauseGadgetMatrix_entry]
    have huSubU : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ t.1.2 - (t.1.1.numVars + 1)) encIn encUnary :=
      (ComputableInPolyTime.unary_sub' huU hNU').of_enc_eq fun _ ↦ rfl
    have hwSubU : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ t.2 - (t.1.1.numVars + 1)) encIn encUnary :=
      (ComputableInPolyTime.unary_sub' hwU hNU').of_enc_eq fun _ ↦ rfl
    have huSubB : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ t.1.2 - (t.1.1.numVars + 1)) encIn encNat :=
      (ComputableInPolyTime.unary_to_binary.comp huSubU).of_enc_eq fun _ ↦ rfl
    have hwSubB : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ t.2 - (t.1.1.numVars + 1)) encIn encNat :=
      (ComputableInPolyTime.unary_to_binary.comp hwSubU).of_enc_eq fun _ ↦ rfl
    have hj1U : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ (t.1.2 - (t.1.1.numVars + 1)) / 4) encIn encUnary := by
      have hj1B := ComputableInPolyTime.binary_div' huSubB (ComputableInPolyTime.const 4)
      refine (ComputableInPolyTime.binary_min_unary' huSubU hj1B).of_enc_eq fun t ↦ ?_
      congr 1
      exact (min_eq_right (Nat.div_le_self _ 4)).symm
    have hj1B : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦ (t.1.2 - (t.1.1.numVars + 1)) / 4) encIn encNat :=
      (ComputableInPolyTime.unary_to_binary.comp hj1U).of_enc_eq fun _ ↦ rfl
    have hj2B := ComputableInPolyTime.binary_div' hwSubB (ComputableInPolyTime.const 4)
    have hk1B := ComputableInPolyTime.binary_mod' huSubB (ComputableInPolyTime.const 4)
    have hk2B := ComputableInPolyTime.binary_mod' hwSubB (ComputableInPolyTime.const 4)
    have hgadBr : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦
          if t.2 < t.1.1.numVars + 1 then (0 : ℤ)
          else
            let j₁ := (t.1.2 - (t.1.1.numVars + 1)) / 4
            let k₁ := (t.1.2 - (t.1.1.numVars + 1)) % 4
            let j₂ := (t.2 - (t.1.1.numVars + 1)) / 4
            let k₂ := (t.2 - (t.1.1.numVars + 1)) % 4
            if hk : j₁ == j₂ ∧ k₁ < 4 ∧ k₂ < 4 then
              permClauseGadgetMatrix ⟨k₁, hk.2.1⟩ ⟨k₂, hk.2.2⟩
            else 0)
        encIn encIntBin := by
      have hjeq := hnatEq hj1B hj2B
      have hg := hjeq.ite (hgadLookup _ _ hk1B hk2B)
        (ComputableInPolyTime.const (encOut := encIntBin) 0)
      refine (hwLtN.ite (ComputableInPolyTime.const (encOut := encIntBin) 0) hg).of_enc_eq
        fun t ↦ ?_
      congr 1
      dsimp only
      by_cases hw_lt : t.2 < t.1.1.numVars + 1
      · rw [ite_eq_left hw_lt, ite_eq_left (decide_eq_true hw_lt)]
      · rw [ite_eq_right hw_lt, ite_eq_right (by simp [hw_lt])]
        by_cases hj : ((t.1.2 - (t.1.1.numVars + 1)) / 4 ==
            (t.2 - (t.1.1.numVars + 1)) / 4) = true
        · rw [ite_eq_left hj]; simp only [hj, true_and]
        · rw [ite_eq_right hj]; simp [hj]
    have hk1Eq1 := hnatEq hk1B (ComputableInPolyTime.const 1)
    have hpCur := hj1B.prod hk1Eq1
    have hpairCur := ComputableInPolyTime.listGetDWithInput hpairs' hj1U (0, 0)
    have hvCur : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦
          if (t.1.2 - (t.1.1.numVars + 1)) % 4 == 1 then
            ((monTwoSATPairNatList t.1.1).getD ((t.1.2 - (t.1.1.numVars + 1)) / 4) (0, 0)).2
          else
            ((monTwoSATPairNatList t.1.1).getD ((t.1.2 - (t.1.1.numVars + 1)) / 4) (0, 0)).1)
        encIn encNat :=
      (hk1Eq1.ite ((ComputableInPolyTime.snd encNat encNat).comp hpairCur)
        ((ComputableInPolyTime.fst encNat encNat).comp hpairCur)).of_enc_eq fun _ ↦ rfl
    have hLv := hslotsOf _ hvCur
    have hrIdxU : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦
          ((allSlots t).filter fun p ↦
            (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
             else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) ==
              (if (t.1.2 - (t.1.1.numVars + 1)) % 4 == 1 then
                ((monTwoSATPairNatList t.1.1).getD ((t.1.2 - (t.1.1.numVars + 1)) / 4) (0, 0)).2
               else
                ((monTwoSATPairNatList t.1.1).getD ((t.1.2 - (t.1.1.numVars + 1)) / 4) (0, 0)).1))
            |>.idxOf ((t.1.2 - (t.1.1.numVars + 1)) / 4,
              (t.1.2 - (t.1.1.numVars + 1)) % 4 == 1))
        encIn encUnary :=
      ComputableInPolyTime.idxOfWithInput hLv hpCur
    have hr1U := ComputableInPolyTime.unary_add' hrIdxU (ComputableInPolyTime.const 1)
    have hLvLenB : ComputableInPolyTime
        (fun t : (DeclaredCNF × ℕ) × ℕ ↦
          ((allSlots t).filter fun p ↦
            (if p.2 then ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).2
             else ((monTwoSATPairNatList t.1.1).getD p.1 (0, 0)).1) ==
              (if (t.1.2 - (t.1.1.numVars + 1)) % 4 == 1 then
                ((monTwoSATPairNatList t.1.1).getD ((t.1.2 - (t.1.1.numVars + 1)) / 4) (0, 0)).2
               else
                ((monTwoSATPairNatList t.1.1).getD ((t.1.2 - (t.1.1.numVars + 1)) / 4) (0, 0)).1))
            |>.length)
        encIn encNat :=
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encPair encNat encBool)).comp hLv)).of_enc_eq
        fun _ ↦ rfl
    have hr1Lt := ComputableInPolyTime.binary_lt'
      ((ComputableInPolyTime.unary_to_binary.comp hr1U).of_enc_eq fun _ ↦ rfl) hLvLenB
    have hLvNext := ComputableInPolyTime.listGetDWithInput hLv hr1U ((0, false) : ℕ × Bool)
    have hnextW := hr1Lt.ite (hslotIdx _ hLvNext) hvCur
    have hbr_k1Lt2 := (hnatEq hwB hnextW).ite
      (ComputableInPolyTime.const (encOut := encIntBin) 1) hgadBr
    have hk1Lt2 := ComputableInPolyTime.binary_lt' hk1B (ComputableInPolyTime.const 2)
    have hbr_notN := hk1Lt2.ite hbr_k1Lt2 hgadBr
    refine (huLtN.ite hbr_uN hbr_notN).of_enc_eq fun ⟨⟨φ, u⟩, w⟩ ↦ ?_
    congr 1
    dsimp only [monTwoSATPermEntryNat, allSlots]
    simp only [decide_eq_true_eq]
    by_cases hu : u < φ.numVars + 1
    · rw [ite_eq_left hu, ite_eq_left hu]
    · rw [ite_eq_right hu, ite_eq_right hu]
      have hk1_lt4 : (u - (φ.numVars + 1)) % 4 < 4 := Nat.mod_lt _ (by decide)
      have hk2_lt4 : (w - (φ.numVars + 1)) % 4 < 4 := Nat.mod_lt _ (by decide)
      by_cases hk2 : (u - (φ.numVars + 1)) % 4 < 2
      · rw [ite_eq_left hk2, ite_eq_left hk2]
        refine if_congr Iff.rfl rfl ?_
        by_cases hwN : w < φ.numVars + 1
        · rw [ite_eq_left hwN, ite_eq_left hwN]
        · rw [ite_eq_right hwN, ite_eq_right hwN]
          by_cases hjj : ((u - (φ.numVars + 1)) / 4 == (w - (φ.numVars + 1)) / 4) = true
          · rw [dite_eq_left ⟨hjj, hk1_lt4, hk2_lt4⟩, ite_eq_left hjj]
          · rw [dite_eq_right (fun h ↦ hjj h.1), ite_eq_right hjj]
      · rw [ite_eq_right hk2, ite_eq_right hk2]
        by_cases hwN : w < φ.numVars + 1
        · rw [ite_eq_left hwN, ite_eq_left hwN]
        · rw [ite_eq_right hwN, ite_eq_right hwN]
          by_cases hjj : ((u - (φ.numVars + 1)) / 4 == (w - (φ.numVars + 1)) / 4) = true
          · rw [dite_eq_left ⟨hjj, hk1_lt4, hk2_lt4⟩, ite_eq_left hjj]
          · rw [dite_eq_right (fun h ↦ hjj h.1), ite_eq_right hjj]
  have htable : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        let pairs := monTwoSATPairNatList φ
        let V := (φ.numVars + 1) + 4 * pairs.length
        (List.range V).map fun u ↦
          (List.range V).map fun w ↦ monTwoSATPermEntryNat φ.numVars pairs u w)
      encUnaryDeclaredCNF encIntTable := by
    have hrngV : ComputableInPolyTime
        (fun φ : DeclaredCNF ↦
          List.range ((φ.numVars + 1) + 4 * (monTwoSATPairNatList φ).length))
        encUnaryDeclaredCNF (encList encUnary) := by fun_prop
    refine ComputableInPolyTime.mapWithInput hrngV ?_
    have hrngV2 : ComputableInPolyTime
        (fun q : DeclaredCNF × ℕ ↦
          List.range ((q.1.numVars + 1) + 4 * (monTwoSATPairNatList q.1).length))
        (encPair encUnaryDeclaredCNF encUnary) (encList encUnary) :=
      hrngV.comp (ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary)
    exact ComputableInPolyTime.mapWithInput hrngV2 hentry
  have hinner := hanyEmp.ite
    (ComputableInPolyTime.const (encOut := encIntTable) ([[0]] : List (List ℤ))) htable
  exact hvalid.ite hinner
    (ComputableInPolyTime.const (encOut := encIntTable) ([[0]] : List (List ℤ)))

/-! ### 2. Exact Permanent Identity and `#P`-Hardness of `IntPermanent` via `#MON-2SAT` -/

/-- Exact permanent identity for `monTwoSATToPermTable` on every `φ ∈ monotoneKSATSet 2`. -/
theorem IntPermanent_monTwoSATToPermTable {φ : DeclaredCNF} (hφ : φ ∈ monotoneKSATSet 2) :
    IntPermanent (monTwoSATToPermTable φ) =
      if (monTwoSATNormalizedClauses φ).any (fun c ↦ c.isEmpty) then 0
      else (4 : ℤ) ^ (monTwoSATPairNatList φ).length * (SharpDeclaredSAT φ : ℤ) := by
  have hwf := hφ.1.1
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  have hall2 : (φ.formula.all fun c ↦ decide (c.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun c hc ↦ decide_eq_true (hφ.2.2 c hc)
  have hmon_bool : ((φ.formula.all fun c ↦ c.all fun l ↦ l.2) ||
      (φ.formula.all fun c ↦ c.all fun l ↦ !l.2)) = true := by
    rcases hφ.1.2 with hpos | hneg
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.all_eq_true.mpr fun c hc ↦
        List.all_eq_true.mpr fun l hl ↦ hpos c hc l hl))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun c hc ↦
        List.all_eq_true.mpr fun l hl ↦ by simp [hneg c hc l hl]))
  have hcond : (φ.wellFormed && (φ.formula.all fun c ↦ decide (c.length ≤ 2)) &&
      ((φ.formula.all fun c ↦ c.all fun l ↦ l.2) ||
       (φ.formula.all fun c ↦ c.all fun l ↦ !l.2))) = true := by
    simp [hwft, hall2, hmon_bool]
  let n := φ.numVars
  let ψ : CNF ℕ :=
    if φ.formula.all fun c ↦ c.all fun l ↦ l.2 then φ.formula
    else φ.formula.map fun c ↦ c.map fun l ↦ (l.1, !l.2)
  have hψ_wf : (⟨n, ψ⟩ : DeclaredCNF).WellFormed := by
    intro v hv
    dsimp only [ψ] at hv
    split_ifs at hv
    · exact hwf v hv
    · obtain ⟨c', hc', b, hb⟩ := CNF.mem_vars.mp hv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨l, hl, heq⟩ := List.mem_map.mp hb
      rcases Prod.mk.inj heq with ⟨rfl, _⟩
      exact hwf l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
  have hψ_pos : ∀ c ∈ ψ, ∀ l ∈ c, l.2 = true := by
    intro c hc l hl
    dsimp only [ψ] at hc
    by_cases hp : (φ.formula.all fun c ↦ c.all fun l ↦ l.2) = true
    · rw [ite_eq_left hp] at hc
      exact List.all_eq_true.mp (List.all_eq_true.mp hp c hc) l hl
    · rw [ite_eq_right hp] at hc
      rcases hφ.1.2 with hpos | hneg
      · exfalso; apply hp
        exact List.all_eq_true.mpr fun c' hc' ↦
          List.all_eq_true.mpr fun l' hl' ↦ hpos c' hc' l' hl'
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        simp [hneg c₀ hc₀ l₀ hl₀]
  have hψ_ksat : IsKSAT 2 ⟨n, ψ⟩ := by
    refine ⟨hψ_wf, fun c hc ↦ ?_⟩
    dsimp only [ψ] at hc
    split_ifs at hc
    · exact hφ.2.2 c hc
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      simpa using hφ.2.2 c₀ hc₀
  have hψ_mc : (⟨n, ψ⟩ : DeclaredCNF).modelCount = φ.modelCount := by
    by_cases hp : (φ.formula.all fun c ↦ c.all fun l ↦ l.2) = true
    · have hψ_eq : (⟨n, ψ⟩ : DeclaredCNF) = φ := by
        cases φ; dsimp only [n, ψ] at hp ⊢; rw [ite_eq_left hp]
      rw [hψ_eq]
    · have hψ_eq : ψ = φ.formula.map fun c ↦ c.map fun l ↦ (l.1, !l.2) := ite_eq_right hp
      rw [hψ_eq, modelCount_eq_card_satisfying, modelCount_eq_card_satisfying]
      refine Finset.card_bij (fun (x : Fin n → Bool) _ ↦ fun i ↦ !(x i))
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ⟨fun i ↦ !(y i), ?_, by ext i; simp⟩)
      · rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hx2 : CNF.eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false)
            (φ.formula.map fun c ↦ c.map fun l : Literal ℕ ↦ (l.1, !l.2)) = true := hx.2
        change CNF.eval (fun v ↦ if h : v < n then !(x ⟨v, h⟩) else false) φ.formula = true
        rw [CNF.eval_eq_true_iff] at hx2 ⊢
        intro c hc
        have hc' := hx2 (c.map fun l ↦ (l.1, !l.2)) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        obtain ⟨l', hl', hev'⟩ := List.any_eq_true.mp hc'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        have hlv : l.1 < n := hwf l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
        refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
        simp only [Literal.eval, dite_eq_left hlv, beq_iff_eq] at hev' ⊢
        cases hxv : x ⟨l.1, hlv⟩ <;> cases hl2 : l.2 <;> simp [hxv, hl2] at hev' ⊢
      · ext i; have := congrFun h i; simpa using this
      · rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hy2 : CNF.eval (fun v ↦ if h : v < n then y ⟨v, h⟩ else false) φ.formula = true := hy.2
        change CNF.eval (fun v ↦ if h : v < n then !(y ⟨v, h⟩) else false)
            (φ.formula.map fun c ↦ c.map fun l : Literal ℕ ↦ (l.1, !l.2)) = true
        rw [CNF.eval_eq_true_iff] at hy2 ⊢
        intro c' hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨l, hl, hev⟩ := List.any_eq_true.mp (hy2 c hc)
        have hlv : l.1 < n := hwf l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
        refine List.any_eq_true.mpr ⟨(l.1, !l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
        simp only [Literal.eval, dite_eq_left hlv, beq_iff_eq] at hev ⊢
        cases hyv : y ⟨l.1, hlv⟩ <;> cases hl2 : l.2 <;> simp [hyv, hl2] at hev ⊢
  set Cs := monTwoSATNormalizedClauses φ with hCs_def
  have hCs_eq : Cs = normCNF n ψ := rfl
  by_cases hemp : (Cs.any fun c ↦ c.isEmpty) = true
  · dsimp only [monTwoSATToPermTable]
    rw [ite_eq_left hcond, ← hCs_def, ite_eq_left hemp, ite_eq_left hemp]
    simp [IntPermanent, Matrix.permanent, tableMatrix_apply]
  · have hempf : (Cs.any fun c ↦ c.isEmpty) = false := Bool.eq_false_iff.mpr hemp
    dsimp only [monTwoSATToPermTable]
    rw [ite_eq_left hcond, ← hCs_def, ite_eq_right hemp, ite_eq_right hemp]
    let pairsNat := monTwoSATPairNatList φ
    let N := n + 1
    let m := pairsNat.length
    have hCs_pos : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n ∧ l.2 = true := by
      intro c hc l hl
      obtain ⟨c₀, hc₀, htaut, hc_eq⟩ := mem_normCNF_iff.mp (hCs_eq ▸ hc)
      have hc₀_vars : ∀ l' ∈ c₀, l'.1 < n := fun l' hl' ↦
        hψ_wf l'.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l'.2, hl'⟩)
      have hl_orig : l ∈ c₀ := (mem_normClause_iff hc₀_vars htaut l).mp (hc_eq ▸ hl)
      exact ⟨hc₀_vars l hl_orig, hψ_pos c₀ hc₀ l hl_orig⟩
    have hCs_len : ∀ c ∈ Cs, c.length = 1 ∨ c.length = 2 := by
      intro c hc
      have hwf_b : (⟨n, ψ⟩ : DeclaredCNF).wellFormed = true :=
        (⟨n, ψ⟩ : DeclaredCNF).wellFormed_eq_true_iff.mpr hψ_wf
      have hle : c.length ≤ 2 := (cleanDeclaredCNF_isKSAT hψ_ksat).2 c
        (by simp [cleanDeclaredCNF_of_wellFormed hwf_b, ← hCs_eq, hc])
      have hne0 : c.length ≠ 0 := by
        intro h0
        exact hemp (List.any_eq_true.mpr ⟨c, hc,
          List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h0)⟩)
      omega
    have hpairs_lt : ∀ p ∈ pairsNat, p.1 < N ∧ p.2 < N := by
      intro p hp
      simp only [pairsNat, monTwoSATPairNatList, ← hCs_def, List.append_assoc,
        List.mem_append, List.mem_map, List.mem_singleton, List.mem_range] at hp
      rcases hp with ⟨c, hc, rfl⟩ | rfl | ⟨v, hv, rfl⟩
      · rcases hCs_len c hc with h1 | h2
        · have h0 : 0 < c.length := by omega
          have hv0 := (hCs_pos c hc _ (List.getElem_mem h0)).1
          have hne2 : ¬((c.length == 2) = true) := by simp [h1]
          rw [ite_eq_right hne2, List.getD_eq_getElem _ _ h0]
          exact ⟨by omega, by omega⟩
        · have h0 : 0 < c.length := by omega
          have h1 : 1 < c.length := by omega
          have hv0 := (hCs_pos c hc _ (List.getElem_mem h0)).1
          have hv1 := (hCs_pos c hc _ (List.getElem_mem h1)).1
          have heq2 : (c.length == 2) = true := by simp [h2]
          rw [ite_eq_left heq2, List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1]
          exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    have hm_eq : m = Cs.length + 1 + n := by
      simp [m, pairsNat, monTwoSATPairNatList, ← hCs_def, n]; omega
    have hpairsNat_cs : ∀ (j : ℕ) (hj : j < Cs.length),
        pairsNat[j]'(by omega) =
          ((Cs[j]).getD 0 (0, true) |>.1,
           (Cs[j]).getD (if (Cs[j]).length == 2 then 1 else 0) (0, true) |>.1) := by
      intro j hj
      have hget : pairsNat[j]? = some ((Cs[j]).getD 0 (0, true) |>.1,
          (Cs[j]).getD (if (Cs[j]).length == 2 then 1 else 0) (0, true) |>.1) := by
        dsimp only [pairsNat, monTwoSATPairNatList, n]
        rw [← hCs_def, List.append_assoc,
          List.getElem?_append_left (by simp [hj]),
          List.getElem?_eq_getElem (by simp [hj]), List.getElem_map]
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget)
    have hpairsNat_z : pairsNat[Cs.length]'(by omega) = (n, n) := by
      have hget : pairsNat[Cs.length]? = some (n, n) := by
        dsimp only [pairsNat, monTwoSATPairNatList, n]
        rw [← hCs_def, List.append_assoc,
          List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
        rfl
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget)
    have hpairsNat_var : ∀ (k : ℕ) (hk : k < n),
        pairsNat[Cs.length + 1 + k]'(by omega) = (k, n) := by
      intro k hk
      have hget : pairsNat[Cs.length + 1 + k]? = some (k, n) := by
        dsimp only [pairsNat, monTwoSATPairNatList, n]
        rw [← hCs_def, List.append_assoc,
          List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map,
          show Cs.length + 1 + k - Cs.length = 1 + k by omega,
          List.getElem?_append_right (by simp), List.length_singleton,
          show 1 + k - 1 = k by omega,
          List.getElem?_eq_getElem (by simpa using hk), List.getElem_map, List.getElem_range]
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget)
    let pairsFin : List (Fin N × Fin N) :=
      (List.finRange m).map fun j ↦
        have hp := hpairs_lt (pairsNat[j.1]'j.2) (List.getElem_mem j.2)
        (⟨(pairsNat[j.1]'j.2).1, hp.1⟩, ⟨(pairsNat[j.1]'j.2).2, hp.2⟩)
    have hpairsFin_len : pairsFin.length = m := by simp [pairsFin]
    have hocc : ∀ v : Fin N, 0 < (varSlots pairsFin v).length := by
      intro v
      apply List.length_pos_iff_exists_mem.mpr
      by_cases hv : v.1 < n
      · let jIdx := Cs.length + 1 + v.1
        have hj : jIdx < m := by dsimp only [jIdx]; omega
        refine ⟨(⟨jIdx, hpairsFin_len ▸ hj⟩, false), ?_⟩
        simp only [varSlots_eq_filter, List.mem_filter, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
        refine ⟨⟨⟨jIdx, hpairsFin_len ▸ hj⟩, Or.inl rfl⟩, Fin.ext ?_⟩
        have hpair_j : pairsNat[jIdx]'hj = (v.1, n) := hpairsNat_var v.1 hv
        simpa [pairsFin] using congrArg Prod.fst hpair_j
      · have hvn : v.1 = n := by omega
        let jIdx := Cs.length
        have hj : jIdx < m := by dsimp only [jIdx]; omega
        refine ⟨(⟨jIdx, hpairsFin_len ▸ hj⟩, false), ?_⟩
        simp only [varSlots_eq_filter, List.mem_filter, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
        refine ⟨⟨⟨jIdx, hpairsFin_len ▸ hj⟩, Or.inl rfl⟩, Fin.ext ?_⟩
        have hpair_j : pairsNat[jIdx]'hj = (n, n) := hpairsNat_z
        simpa [pairsFin, hvn] using congrArg Prod.fst hpair_j
    rw [intPermanent_range_map]
    let vertEquiv : PermGraphVert N pairsFin.length ≃ Fin (N + 4 * m) :=
      { toFun := fun u ↦ match u with
          | Sum.inl v => ⟨v.1, by omega⟩
          | Sum.inr (j, k) => ⟨N + 4 * j.1 + k.1, by have hj := j.2; omega⟩
        invFun := fun idx ↦
          if h : idx.1 < N then Sum.inl ⟨idx.1, h⟩
          else Sum.inr (⟨(idx.1 - N) / 4, by rw [hpairsFin_len]; omega⟩,
            ⟨(idx.1 - N) % 4, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun u ↦ by
          rcases u with v | ⟨j, k⟩
          · simp [v.2]
          · have hnot : ¬(N + 4 * j.1 + k.1 < N) := by omega
            dsimp only
            rw [dite_eq_right hnot]
            exact congrArg Sum.inr (Prod.ext
              (Fin.ext (by dsimp only; have := k.2; omega))
              (Fin.ext (by dsimp only; have := k.2; omega)))
        right_inv := fun idx ↦ by
          by_cases h : idx.1 < N
          · simp [h]
          · dsimp only
            rw [dite_eq_right h]
            exact Fin.ext (by dsimp only; omega) }
    have hmat_eq : (Matrix.of fun i j : Fin (N + 4 * m) ↦
          monTwoSATPermEntryNat n pairsNat i.1 j.1).submatrix vertEquiv vertEquiv =
        (monTwoSATPermGraph pairsFin).adjMatrix := by
      have slots_map_eq : ∀ v : Fin N,
          (((List.range m).flatMap fun j ↦ [(j, false), (j, true)]).filter fun p ↦
            (if p.2 then (pairsNat.getD p.1 (0, 0)).2 else (pairsNat.getD p.1 (0, 0)).1) == v.1) =
          (varSlots pairsFin v).map fun q ↦ (q.1.1, q.2) := by
        intro v
        have hrange_eq : List.range m = (List.finRange pairsFin.length).map Fin.val :=
          List.ext_getElem (by simp [hpairsFin_len]) fun i h1 h2 ↦ by simp
        rw [hrange_eq, List.flatMap_map]
        have hflat : ((List.finRange pairsFin.length).flatMap fun j : Fin pairsFin.length ↦
            [(j.1, false), (j.1, true)]) =
            (((List.finRange pairsFin.length).flatMap fun j ↦ [(j, false), (j, true)]).map
              fun q : Fin pairsFin.length × Bool ↦ (q.1.1, q.2)) := by
          rw [List.map_flatMap]; rfl
        rw [hflat, List.filter_map, varSlots_eq_filter]
        congr 2
        ext ⟨j, s⟩
        have hj_m : j.1 < m := hpairsFin_len ▸ j.2
        rw [Function.comp_apply, List.getD_eq_getElem _ _ hj_m]
        cases s <;> simp [pairsFin, Fin.ext_iff]
      ext u w
      simp only [Matrix.submatrix_apply, Matrix.of_apply, WeightedDigraph.adjMatrix_entry,
        monTwoSATPermGraph_weight]
      rcases u with v₁ | ⟨j₁, k₁⟩
      · have huN : (vertEquiv (Sum.inl v₁)).1 < N := v₁.2
        dsimp only [monTwoSATPermEntryNat]
        rw [ite_eq_left huN]
        have hLv_eq := slots_map_eq v₁
        have hpos_v₁ := hocc v₁
        have hnot_emp : ((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; intro hn
          have hlen := congrArg List.length hn
          rw [List.length_map, List.length_nil] at hlen
          omega
        rcases w with v₂ | ⟨j₂, k₂⟩
        · have hv_eq : ((vertEquiv (Sum.inl v₁)).1 == (vertEquiv (Sum.inl v₂)).1) =
              decide (v₁ = v₂) := by simp [vertEquiv, Fin.ext_iff, beq_eq_decide]
          rw [hv_eq]
          by_cases hvv : v₁ = v₂
          · subst hvv
            have hmem_loop : ((Sum.inl v₁ : PermGraphVert N pairsFin.length), Sum.inl v₁) ∈
                permExtEdges pairsFin :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v₁, Finset.mem_univ v₁, rfl⟩)
            simp [hmem_loop]
          · have hv1_val : (vertEquiv (Sum.inl v₁)).1 = v₁.1 := rfl
            have hv2_val : (vertEquiv (Sum.inl v₂)).1 = v₂.1 := rfl
            rw [ite_eq_right (by simp [hvv])]
            change (if (((List.range m).flatMap _).filter
              (fun p ↦ _ == (vertEquiv (Sum.inl v₁)).1)).isEmpty = true then 0 else _) = _
            rw [hv1_val, hv2_val, hLv_eq, ite_eq_right (by simp [hnot_emp])]
            have hne_slot : ¬(v₂.1 ==
                N + 4 * (((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).getD 0 (0, false)).1 +
                  if (((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).getD 0 (0, false)).2
                  then 1 else 0) = true := by
              rw [beq_iff_eq]; have := v₂.2; omega
            have hnot_ext : ((Sum.inl v₁ : PermGraphVert N pairsFin.length), Sum.inl v₂) ∉
                permExtEdges pairsFin := by
              simp only [permExtEdges_eq_union, Finset.mem_union, Finset.mem_image,
                Finset.mem_univ, true_and, Finset.mem_biUnion, not_or, not_exists]
              refine ⟨fun v h ↦ hvv ((Sum.inl.inj (Prod.mk.inj h).1).symm.trans
                (Sum.inl.inj (Prod.mk.inj h).2)), fun v r h ↦ ?_⟩
              rcases Prod.mk.inj h with ⟨h1, h2⟩
              have hvv1 : v = v₁ := varCycleVert_disjoint pairsFin r 0 (by simpa using h1)
              subst v
              have hr0 : r = 0 := varCycleVert_injective pairsFin v₁ (by simpa using h1)
              subst hr0
              have hc0 : cycleNext (0 : Fin ((varSlots pairsFin v₁).length + 1)) =
                  Fin.succ ⟨0, hocc v₁⟩ := by
                ext; simp [cycleNext_eq_dite, Nat.succ_lt_succ (hocc v₁)]
              rw [hc0] at h2
              simp only [varCycleVert_succ, permSlotVert_eq] at h2
              cases h2
            rw [ite_eq_right hne_slot, ite_eq_right hnot_ext]
        · have hv1_val : (vertEquiv (Sum.inl v₁)).1 = v₁.1 := rfl
          have hw_val : (vertEquiv (Sum.inr (j₂, k₂))).1 = N + 4 * j₂.1 + k₂.1 := rfl
          change (if ((vertEquiv (Sum.inl v₁)).1 == (vertEquiv (Sum.inr (j₂, k₂))).1) = true then 1
            else if (((List.range m).flatMap _).filter
              (fun p ↦ _ == (vertEquiv (Sum.inl v₁)).1)).isEmpty = true then 0 else _) = _
          rw [hv1_val, hw_val,
            show (v₁.1 == N + 4 * j₂.1 + k₂.1) = false by
              rw [beq_eq_false_iff_ne]; have := v₁.2; omega,
            ite_eq_right (by decide), hLv_eq, ite_eq_right (by simp [hnot_emp]),
            List.getD_eq_getElem _ _ (by simp [hpos_v₁] :
              0 < ((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).length),
            List.getElem_map]
          set p₀ := (varSlots pairsFin v₁)[0]'hpos_v₁
          change (if (N + 4 * j₂.1 + k₂.1 ==
              N + 4 * p₀.1.1 + if p₀.2 = true then 1 else 0) = true then (1 : ℤ) else 0) = _
          have hext_iff : ((Sum.inl v₁ : PermGraphVert N pairsFin.length), Sum.inr (j₂, k₂)) ∈
              permExtEdges pairsFin ↔
              N + 4 * j₂.1 + k₂.1 = N + 4 * p₀.1.1 + (if p₀.2 = true then 1 else 0) := by
            constructor
            · intro hmem
              simp only [permExtEdges_eq_union, Finset.mem_union, Finset.mem_image,
                Finset.mem_univ, true_and, Finset.mem_biUnion] at hmem
              rcases hmem with ⟨v, hv⟩ | ⟨v, r, hr⟩
              · simp at hv
              · rcases Prod.mk.inj hr with ⟨h1, h2⟩
                have hvv : v = v₁ := varCycleVert_disjoint pairsFin r 0 (by simpa using h1)
                subst v
                have hr0 : r = 0 := varCycleVert_injective pairsFin v₁ (by simpa using h1)
                subst hr0
                have hc0 : cycleNext (0 : Fin ((varSlots pairsFin v₁).length + 1)) =
                    Fin.succ ⟨0, hpos_v₁⟩ := by
                  ext; simp [cycleNext_eq_dite, Nat.succ_lt_succ hpos_v₁]
                rw [hc0] at h2
                simp only [varCycleVert_succ, permSlotVert_eq, Sum.inr.injEq,
                  Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, hk_eq⟩
                rw [← hk_eq]; cases p₀.2 <;> rfl
            · intro hnum
              have hk₂_lt := k₂.2
              have hj_eq : j₂ = p₀.1 := Fin.ext (by
                cases hp0 : p₀.2 <;> simp [hp0] at hnum <;> omega)
              have hj_val : j₂.1 = p₀.1.1 := congrArg Fin.val hj_eq
              have hk_eq : k₂ = (if p₀.2 then 1 else 0) := Fin.ext (by
                cases hp0 : p₀.2 <;> simp [hp0, hj_val] at hnum ⊢ <;> omega)
              subst hj_eq hk_eq
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v₁, Finset.mem_univ v₁,
                Finset.mem_image.mpr ⟨(0 : Fin ((varSlots pairsFin v₁).length + 1)),
                  Finset.mem_univ _, ?_⟩⟩)
              have hc0 : cycleNext (0 : Fin ((varSlots pairsFin v₁).length + 1)) =
                  Fin.succ ⟨0, hpos_v₁⟩ := by
                ext; simp [cycleNext_eq_dite, Nat.succ_lt_succ hpos_v₁]
              rw [varCycleEdge_eq_pair, hc0]
              simp only [varCycleVert_zero, varCycleVert_succ, permSlotVert_eq, p₀]
          by_cases hnum : N + 4 * j₂.1 + k₂.1 = N + 4 * p₀.1.1 + (if p₀.2 = true then 1 else 0)
          · rw [ite_eq_left (beq_iff_eq.mpr hnum), ite_eq_left (hext_iff.mpr hnum)]
          · have hnot_e : ((Sum.inl v₁ : PermGraphVert N pairsFin.length), Sum.inr (j₂, k₂)) ∉
                permExtEdges pairsFin := mt hext_iff.mp hnum
            rw [ite_eq_right (mt beq_iff_eq.mp hnum), ite_eq_right hnot_e]
      · have hu_val : (vertEquiv (Sum.inr (j₁, k₁))).1 = N + 4 * j₁.1 + k₁.1 := rfl
        have hnotN : ¬(N + 4 * j₁.1 + k₁.1 < N) := by omega
        have hj1_div : (N + 4 * j₁.1 + k₁.1 - N) / 4 = j₁.1 := by
          have := k₁.2; omega
        have hk1_mod : (N + 4 * j₁.1 + k₁.1 - N) % 4 = k₁.1 := by
          have := k₁.2; omega
        have hfin_k₁ : (⟨(N + 4 * j₁.1 + k₁.1 - N) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = k₁ :=
          Fin.ext hk1_mod
        dsimp only [monTwoSATPermEntryNat]
        change (let N_loc := N; _) = _
        dsimp only
        rw [hu_val, ite_eq_right hnotN, hfin_k₁]
        repeat rw [hj1_div]
        repeat rw [hk1_mod]
        by_cases hk1_lt2 : k₁.1 < 2
        · rw [ite_eq_left hk1_lt2]
          let s₁ : Bool := k₁.1 == 1
          have hk1_eq : k₁ = (if s₁ then 1 else 0) := by
            dsimp only [s₁]
            rcases k₁ with ⟨_ | _ | _, hk⟩
            · rfl
            · rfl
            · simp only at hk1_lt2; omega
          let p₁ : Fin pairsFin.length × Bool := (j₁, s₁)
          let v₁ : Fin N := slotVar pairsFin p₁
          have hj1_m : j₁.1 < m := hpairsFin_len ▸ j₁.2
          have hv1_val : (if s₁ then (pairsNat.getD j₁.1 (0, 0)).2
              else (pairsNat.getD j₁.1 (0, 0)).1) = v₁.1 := by
            rw [List.getD_eq_getElem _ _ hj1_m]
            dsimp only [v₁, p₁]
            cases s₁ <;> simp [pairsFin, Fin.getElem_fin]
          simp only [s₁, hv1_val]
          rw [slots_map_eq v₁]
          have hp1_mem : p₁ ∈ varSlots pairsFin v₁ := by
            simp only [varSlots_eq_filter, List.mem_filter, List.mem_flatMap, List.mem_finRange,
              true_and, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
            dsimp only [p₁, v₁]
            cases s₁
            · exact ⟨⟨j₁, Or.inl rfl⟩, rfl⟩
            · exact ⟨⟨j₁, Or.inr rfl⟩, rfl⟩
          set rIdx := (varSlots pairsFin v₁).idxOf p₁
          have hrIdx_lt : rIdx < (varSlots pairsFin v₁).length :=
            List.idxOf_lt_length_of_mem hp1_mem
          have hget_r : (varSlots pairsFin v₁)[rIdx]'hrIdx_lt = p₁ := List.getElem_idxOf hrIdx_lt
          have hidx_map : (((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).idxOf (j₁.1, s₁)) =
              rIdx := by
            have hinj_q : Function.Injective (fun q : Fin pairsFin.length × Bool ↦ (q.1.1, q.2)) :=
              fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
            have hgen : ∀ l : List (Fin pairsFin.length × Bool),
                (l.map fun q ↦ (q.1.1, q.2)).idxOf (j₁.1, s₁) = l.idxOf p₁ := fun l ↦ by
              induction l with
              | nil => rfl
              | cons hd tl ih =>
                by_cases h : hd = p₁
                · subst h; simp [p₁]
                · have h1 : (hd == p₁) = false := beq_eq_false_iff_ne.mpr h
                  have h2 : ((hd.1.1, hd.2) == (j₁.1, s₁)) = false :=
                    beq_eq_false_iff_ne.mpr fun e ↦ h (hinj_q e)
                  simp only [List.map_cons, List.idxOf_cons, h1, h2, ih]
            exact hgen (varSlots pairsFin v₁)
          rw [hidx_map, List.length_map (f := fun q : Fin pairsFin.length × Bool ↦ (q.1.1, q.2))]
          let rFin : Fin (varSlots pairsFin v₁).length := ⟨rIdx, hrIdx_lt⟩
          have hu_slot : (Sum.inr (j₁, k₁) : PermGraphVert N pairsFin.length) =
              varCycleVert pairsFin v₁ rFin.succ := by
            rw [varCycleVert_succ, permSlotVert_eq]
            dsimp only [rFin]
            rw [hget_r, hk1_eq]
          have hext_from_u : ∀ w' : PermGraphVert N pairsFin.length,
              (Sum.inr (j₁, k₁), w') ∈ permExtEdges pairsFin ↔
                w' = varCycleVert pairsFin v₁ (cycleNext rFin.succ) := by
            intro w'
            constructor
            · intro hmem
              simp only [permExtEdges_eq_union, Finset.mem_union, Finset.mem_image,
                Finset.mem_univ, true_and, Finset.mem_biUnion] at hmem
              rcases hmem with ⟨v, hv⟩ | ⟨v, q, hq⟩
              · simp at hv
              · rcases Prod.mk.inj hq with ⟨h1, h2⟩
                have hvv : v = v₁ := varCycleVert_disjoint pairsFin q rFin.succ
                  (h1.trans hu_slot)
                subst v
                have hqq : q = rFin.succ := varCycleVert_injective pairsFin v₁ (h1.trans hu_slot)
                rw [← h2, hqq]
            · rintro rfl
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v₁, Finset.mem_univ v₁,
                Finset.mem_image.mpr ⟨rFin.succ, Finset.mem_univ _, ?_⟩⟩)
              simp [varCycleEdge_eq_pair, hu_slot]
          have hnext_idx : (vertEquiv (varCycleVert pairsFin v₁ (cycleNext rFin.succ))).1 =
              if rIdx + 1 < (varSlots pairsFin v₁).length then
                N + 4 * (((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).getD (rIdx + 1)
                  (0, false)).1 +
                  (if (((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).getD (rIdx + 1)
                    (0, false)).2 then 1 else 0)
              else v₁.1 := by
            by_cases hlt1 : rIdx + 1 < (varSlots pairsFin v₁).length
            · have hcn : cycleNext rFin.succ = Fin.succ ⟨rIdx + 1, hlt1⟩ := by
                ext; simp [cycleNext_eq_dite, rFin, Nat.succ_lt_succ hlt1]
              rw [ite_eq_left hlt1, hcn,
                List.getD_eq_getElem _ _ (by simp [hlt1] :
                  rIdx + 1 < ((varSlots pairsFin v₁).map fun q ↦ (q.1.1, q.2)).length),
                List.getElem_map]
              simp only [varCycleVert_succ, permSlotVert_eq, vertEquiv]
              split_ifs <;> rfl
            · have hnot2 : ¬(rIdx + 1 + 1 < (varSlots pairsFin v₁).length + 1) := by omega
              have hcn : cycleNext rFin.succ = 0 := by
                ext; simp [cycleNext_eq_dite, rFin, hnot2]
              rw [ite_eq_right hlt1, hcn]
              rfl
          rw [← hnext_idx]
          have hbeq_w : ((vertEquiv w).1 ==
              (vertEquiv (varCycleVert pairsFin v₁ (cycleNext rFin.succ))).1) =
              decide (w = varCycleVert pairsFin v₁ (cycleNext rFin.succ)) := by
            rw [beq_eq_decide]
            exact decide_eq_decide.mpr (Fin.ext_iff.symm.trans vertEquiv.injective.eq_iff)
          rw [hbeq_w]
          by_cases hweq : w = varCycleVert pairsFin v₁ (cycleNext rFin.succ)
          · simp [hweq, (hext_from_u _).mpr rfl]
          · have hnot_e : (Sum.inr (j₁, k₁), w) ∉ permExtEdges pairsFin :=
              mt (hext_from_u w).mp hweq
            simp only [hweq, decide_false, Bool.false_eq_true, ↓reduceIte, hnot_e]
            rcases w with v₂ | ⟨j₂, k₂⟩
            · rw [show (vertEquiv (Sum.inl v₂)).1 = v₂.1 from rfl,
                ite_eq_left (v₂.2 : v₂.1 < n + 1)]
            · have hw_val : (vertEquiv (Sum.inr (j₂, k₂))).1 = N + 4 * j₂.1 + k₂.1 := rfl
              have hj2_div : (N + 4 * j₂.1 + k₂.1 - N) / 4 = j₂.1 := by
                have := k₂.2; dsimp only [N]; omega
              have hfin_k₂ : (⟨(N + 4 * j₂.1 + k₂.1 - N) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                  k₂ := Fin.ext (by have := k₂.2; dsimp only [N]; omega)
              rw [hw_val, ite_eq_right (by dsimp only [N]; omega), hfin_k₂, hj2_div]
              simp only [beq_iff_eq, Fin.ext_iff]
        · rw [ite_eq_right hk1_lt2]
          have hnot_e : (Sum.inr (j₁, k₁), w) ∉ permExtEdges pairsFin := by
            intro hmem
            simp only [permExtEdges_eq_union, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_biUnion] at hmem
            rcases hmem with ⟨v, hv⟩ | ⟨v, q, hq⟩
            · simp at hv
            · have hq1 := (Prod.mk.inj hq).1
              cases q using Fin.cases with
              | zero => simp at hq1
              | succ i =>
                simp only [varCycleVert_succ, permSlotVert_eq, Sum.inr.injEq,
                  Prod.mk.injEq] at hq1
                rcases hq1 with ⟨_, hk_eq⟩; rw [← hk_eq] at hk1_lt2; split_ifs at hk1_lt2 <;> omega
          rw [ite_eq_right hnot_e]
          rcases w with v₂ | ⟨j₂, k₂⟩
          · rw [show (vertEquiv (Sum.inl v₂)).1 = v₂.1 from rfl,
              ite_eq_left (v₂.2 : v₂.1 < n + 1)]
          · have hw_val : (vertEquiv (Sum.inr (j₂, k₂))).1 = N + 4 * j₂.1 + k₂.1 := rfl
            have hj2_div : (N + 4 * j₂.1 + k₂.1 - N) / 4 = j₂.1 := by
              have := k₂.2; dsimp only [N]; omega
            have hfin_k₂ : (⟨(N + 4 * j₂.1 + k₂.1 - N) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                k₂ := Fin.ext (by have := k₂.2; dsimp only [N]; omega)
            rw [hw_val, ite_eq_right (by dsimp only [N]; omega), hfin_k₂, hj2_div]
            simp only [beq_iff_eq, Fin.ext_iff]
    rw [← Matrix.permanent_submatrix_equiv vertEquiv, hmat_eq,
      permanent_monTwoSATPermGraph pairsFin hocc, hpairsFin_len,
      SharpDeclaredSAT_of_wellFormed hwf, ← hψ_mc, modelCount_eq_card_satisfying]
    congr 2
    refine Finset.card_bij
      (fun (x' : Fin N → Bool) _ ↦ fun i : Fin n ↦ x' ⟨i.1, by omega⟩)
      (fun x' hx' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
        have hev_Cs : Cs.eval (fun v ↦ if h : v < n then x' ⟨v, by omega⟩ else false) = true := by
          rw [CNF.eval_eq_true_iff]
          intro c hc
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          have hj_m : j < m := by omega
          have hp_sat := List.all_eq_true.mp hx' ⟨j, hpairsFin_len ▸ hj_m⟩ (List.mem_finRange _)
          have hpair_j : pairsNat[j]'hj_m =
              ((Cs[j]).getD 0 (0, true) |>.1,
               (Cs[j]).getD (if (Cs[j]).length == 2 then 1 else 0) (0, true) |>.1) :=
            hpairsNat_cs j hj
          rcases hCs_len Cs[j] (List.getElem_mem hj) with h1 | h2
          · rcases List.length_eq_one_iff.mp h1 with ⟨l₀, hl₀_eq⟩
            obtain ⟨hv₀, hp₀⟩ := hCs_pos Cs[j] (List.getElem_mem hj) l₀
              (hl₀_eq ▸ List.mem_singleton_self _)
            simp only [Fin.getElem_fin, pairsFin, List.getElem_map, List.getElem_finRange,
              Fin.val_cast] at hp_sat
            simp only [hpair_j, hl₀_eq, List.length_singleton, Nat.reduceBEq, Bool.false_eq_true,
              ↓reduceIte, List.getD_cons_zero, Bool.or_self] at hp_sat
            rw [hl₀_eq]
            simp [Clause.eval_cons, Clause.eval_nil, Literal.eval, hv₀, hp₀, hp_sat]
          · have h0 : 0 < (Cs[j]).length := by omega
            have h1 : 1 < (Cs[j]).length := by omega
            set l₀ := (Cs[j])[0]'h0
            set l₁ := (Cs[j])[1]'h1
            obtain ⟨hv₀, hp₀⟩ := hCs_pos Cs[j] (List.getElem_mem hj) l₀ (List.getElem_mem h0)
            obtain ⟨hv₁, hp₁⟩ := hCs_pos Cs[j] (List.getElem_mem hj) l₁ (List.getElem_mem h1)
            have hc_eq : Cs[j] = [l₀, l₁] := by
              rcases hcs : Cs[j] with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩ <;> simp [hcs] at h2
              simp [l₀, l₁, hcs]
            simp only [Fin.getElem_fin, pairsFin, List.getElem_map, List.getElem_finRange,
              Fin.val_cast] at hp_sat
            simp only [hpair_j, h2, beq_self_eq_true, ↓reduceIte, List.getD_eq_getElem _ _ h0,
              List.getD_eq_getElem _ _ h1] at hp_sat
            rw [hc_eq]
            simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval, hv₀, hv₁, hp₀, hp₁] using hp_sat
        exact (eval_normCNF_eq hψ_wf _).symm.trans hev_Cs)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have hzn : ∀ (x' : Fin N → Bool), evalMonTwoSATPairs pairsFin x' = true →
            x' ⟨n, by omega⟩ = true := by
          intro x' hx'
          have hj : Cs.length < m := by omega
          have hp_sat := List.all_eq_true.mp hx' ⟨Cs.length, hpairsFin_len ▸ hj⟩
            (List.mem_finRange _)
          have hpair_z : pairsNat[Cs.length]'hj = (n, n) := hpairsNat_z
          simpa [Fin.getElem_fin, pairsFin, Fin.val_cast, hpair_z] using hp_sat
        ext ⟨i, hi⟩
        by_cases hin : i < n
        · exact congrFun heq ⟨i, hin⟩
        · have hin_eq : i = n := by omega
          subst hin_eq
          exact (hzn x₁ hx₁).trans (hzn x₂ hx₂).symm)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        let x' : Fin N → Bool := fun i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else true
        refine ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext i; simp [x', i.2]⟩
        have hev_Cs : Cs.eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true :=
          (eval_normCNF_eq hψ_wf _).trans hx
        refine List.all_eq_true.mpr fun j _ ↦ ?_
        have hj_m : j.1 < m := hpairsFin_len ▸ j.2
        simp only [Fin.getElem_fin, pairsFin, List.getElem_map, List.getElem_finRange,
          Fin.val_cast]
        by_cases hj_cs : j.1 < Cs.length
        · have hpair_j : pairsNat[j.1]'hj_m =
              ((Cs[j.1]).getD 0 (0, true) |>.1,
               (Cs[j.1]).getD (if (Cs[j.1]).length == 2 then 1 else 0) (0, true) |>.1) :=
            hpairsNat_cs j.1 hj_cs
          have hsat_j := (CNF.eval_eq_true_iff _ _).mp hev_Cs Cs[j.1] (List.getElem_mem hj_cs)
          rcases hCs_len Cs[j.1] (List.getElem_mem hj_cs) with h1 | h2
          · rcases List.length_eq_one_iff.mp h1 with ⟨l₀, hl₀_eq⟩
            obtain ⟨hv₀, hp₀⟩ := hCs_pos Cs[j.1] (List.getElem_mem hj_cs) l₀
              (hl₀_eq ▸ List.mem_singleton_self _)
            rw [hl₀_eq] at hsat_j
            simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
              dite_eq_left hv₀, hp₀, beq_true] at hsat_j
            simp [hpair_j, hl₀_eq, x', hv₀, hsat_j]
          · have h0 : 0 < (Cs[j.1]).length := by omega
            have h1 : 1 < (Cs[j.1]).length := by omega
            set l₀ := (Cs[j.1])[0]'h0
            set l₁ := (Cs[j.1])[1]'h1
            obtain ⟨hv₀, hp₀⟩ := hCs_pos Cs[j.1] (List.getElem_mem hj_cs) l₀ (List.getElem_mem h0)
            obtain ⟨hv₁, hp₁⟩ := hCs_pos Cs[j.1] (List.getElem_mem hj_cs) l₁ (List.getElem_mem h1)
            have hc_eq : Cs[j.1] = [l₀, l₁] := by
              rcases hcs : Cs[j.1] with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩ <;> simp [hcs] at h2
              simp [l₀, l₁, hcs]
            rw [hc_eq] at hsat_j
            simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
              dite_eq_left hv₀, dite_eq_left hv₁, hp₀, hp₁, beq_true] at hsat_j
            have heq2 : ((Cs[j.1]).length == 2) = true := by simp [h2]
            simp only [hpair_j, heq2, ↓reduceIte, List.getD_eq_getElem _ _ h0,
              List.getD_eq_getElem _ _ h1]
            dsimp only [x']
            rw [dite_eq_left hv₀, dite_eq_left hv₁]
            exact hsat_j
        · by_cases hj_z : j.1 = Cs.length
          · have hpair_z : pairsNat[j.1]'hj_m = (n, n) := by
              simpa [hj_z] using hpairsNat_z
            simp [hpair_z, x']
          · have hv_lt : j.1 - (Cs.length + 1) < n := by omega
            have hidx_eq : j.1 = Cs.length + 1 + (j.1 - (Cs.length + 1)) := by omega
            have hpair_v : pairsNat[j.1]'hj_m = (j.1 - (Cs.length + 1), n) := by
              have h1 := hpairsNat_var (j.1 - (Cs.length + 1)) hv_lt
              simpa [← hidx_eq] using h1
            simp [hpair_v, x'])

/-- **`#P`-Hardness of `IntPermanent` via `#MON-2SAT` (`Appendix D`, `qpl_paper.tex:816–866`)**:
using Theorem 2/3 (`#MON-2SAT` `#P`-completeness) and Lemma 15 (`twoSAT_perm_lemma`), `#SAT` and
`#MON-2SAT` metric-reduce in polynomial time to `IntPermanent`, establishing
`SharpPMetricHard encIntTable encIntBin IntPermanent` without passing through `#3SAT`. -/
theorem intPermanent_sharpPHard_via_monTwoSAT :
    MetricReducible (encRestricted (monotoneKSATSet 2)) encIntTable encNat encIntBin
      (sharpRestricted (monotoneKSATSet 2)) IntPermanent ∧
    SharpPMetricHard encIntTable encIntBin IntPermanent := by
  let postMon (p : {φ : DeclaredCNF // φ ∈ monotoneKSATSet 2} × ℤ) : ℕ :=
    let L := (monTwoSATToPermTable p.1.1).length
    let m := (L - (p.1.1.numVars + 1)) / 4
    p.2.toNat / (2 ^ (2 * m))
  have hpostMon : ComputableInPolyTime postMon
      (encPair (encRestricted (monotoneKSATSet 2)) encIntBin) encNat := by
    have hval : ComputableInPolyTime
        (fun p : {φ : DeclaredCNF // φ ∈ monotoneKSATSet 2} × ℤ ↦ p.1.1)
        (encPair (encRestricted (monotoneKSATSet 2)) encIntBin) encUnaryDeclaredCNF :=
      (ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl).comp (ComputableInPolyTime.fst _ _)
    have htabLen : ComputableInPolyTime
        (fun p : {φ : DeclaredCNF // φ ∈ monotoneKSATSet 2} × ℤ ↦
          (monTwoSATToPermTable p.1.1).length)
        (encPair (encRestricted (monotoneKSATSet 2)) encIntBin) encUnary :=
      ((ComputableInPolyTime.length_list (encList encIntBin)).comp
        computableInPolyTime_monTwoSATToPermTable).comp hval
    have hN1 : ComputableInPolyTime
        (fun p : {φ : DeclaredCNF // φ ∈ monotoneKSATSet 2} × ℤ ↦ p.1.1.numVars + 1)
        (encPair (encRestricted (monotoneKSATSet 2)) encIntBin) encUnary :=
      (ComputableInPolyTime.unary_add' computableInPolyTime_declaredNumVars
        (ComputableInPolyTime.const 1)).comp hval
    have hsubU := ComputableInPolyTime.unary_sub' htabLen hN1
    have hm_pt : ComputableInPolyTime
        (fun p : {φ : DeclaredCNF // φ ∈ monotoneKSATSet 2} × ℤ ↦
          ((monTwoSATToPermTable p.1.1).length - (p.1.1.numVars + 1)) / 4)
        (encPair (encRestricted (monotoneKSATSet 2)) encIntBin) encUnary :=
      (ComputableInPolyTime.binary_min_unary' hsubU
        (ComputableInPolyTime.binary_div' (ComputableInPolyTime.unary_to_binary.comp hsubU)
          (ComputableInPolyTime.const 4))).of_enc_eq fun p ↦ by
            congr 1; exact (min_eq_right (Nat.div_le_self _ 4)).symm
    have h2mU : ComputableInPolyTime
        (fun p : {φ : DeclaredCNF // φ ∈ monotoneKSATSet 2} × ℤ ↦
          2 * (((monTwoSATToPermTable p.1.1).length - (p.1.1.numVars + 1)) / 4))
        (encPair (encRestricted (monotoneKSATSet 2)) encIntBin) encUnary :=
      (ComputableInPolyTime.unary_add' hm_pt hm_pt).of_enc_eq fun p ↦ by
        congr 1; omega
    have hpow := ComputableInPolyTime.binary_two_pow.comp h2mU
    have hnum := ComputableInPolyTime.intBin_toNat.comp
      (ComputableInPolyTime.snd (encRestricted (monotoneKSATSet 2)) encIntBin)
    exact ComputableInPolyTime.binary_div' hnum hpow
  have hmet_mon : MetricReducible (encRestricted (monotoneKSATSet 2)) encIntTable encNat encIntBin
      (sharpRestricted (monotoneKSATSet 2)) IntPermanent := by
    refine ⟨fun φ ↦ monTwoSATToPermTable φ.1, postMon,
      computableInPolyTime_monTwoSATToPermTable.comp
        (ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl),
      hpostMon, fun φ ↦ ?_⟩
    rw [sharpRestricted_eq]; dsimp only [postMon]
    rw [IntPermanent_monTwoSATToPermTable φ.2]
    by_cases hemp : ((monTwoSATNormalizedClauses φ.1).any fun c ↦ c.isEmpty) = true
    · simp only [hemp, ↓reduceIte, Int.toNat_zero, Nat.zero_div]
      obtain ⟨c, hc_mem, hc_emp⟩ := List.any_eq_true.mp hemp
      have hnil : c = [] := List.isEmpty_iff.mp hc_emp
      have hwf := φ.2.1.1
      rw [SharpDeclaredSAT_of_wellFormed hwf, modelCount_eq_card_satisfying]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      dsimp only [monTwoSATNormalizedClauses] at hc_mem
      by_cases hp : (φ.1.formula.all fun c ↦ c.all fun l ↦ l.2) = true
      · rw [ite_eq_left hp] at hc_mem
        have hev := (eval_normCNF_eq hwf _).trans hx
        have h0 := (CNF.eval_eq_true_iff _ _).mp hev [] (hnil ▸ hc_mem)
        simp at h0
      · rw [ite_eq_right hp] at hc_mem
        have hψ_wf : (⟨φ.1.numVars, φ.1.formula.map fun c ↦ c.map fun l ↦ (l.1, !l.2)⟩ :
            DeclaredCNF).WellFormed := fun v hv ↦ by
          obtain ⟨c', hc', b, hb⟩ := CNF.mem_vars.mp hv
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
          obtain ⟨l₀, hl₀, heq⟩ := List.mem_map.mp hb
          rcases Prod.mk.inj heq with ⟨rfl, _⟩
          exact hwf l₀.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l₀.2, hl₀⟩)
        have hsat_neg : evalDeclaredCNF
            ⟨φ.1.numVars, φ.1.formula.map fun c ↦ c.map fun l ↦ (l.1, !l.2)⟩
            (fun i ↦ !(x i)) = true := by
          rw [evalDeclaredCNF_eq_eval] at hx ⊢
          dsimp only at hx ⊢
          rw [CNF.eval_eq_true_iff] at hx ⊢
          intro c' hc'
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
          obtain ⟨l, hl, hev⟩ := List.any_eq_true.mp (hx c₀ hc₀)
          have hlv : l.1 < φ.1.numVars := hwf l.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l.2, hl⟩)
          refine List.any_eq_true.mpr ⟨(l.1, !l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
          simp only [Literal.eval, dite_eq_left hlv, beq_iff_eq] at hev ⊢
          cases hxv : x ⟨l.1, hlv⟩ <;> cases hl2 : l.2 <;> simp [hxv, hl2] at hev ⊢
        have hev := (eval_normCNF_eq hψ_wf _).trans hsat_neg
        have h0 := (CNF.eval_eq_true_iff _ _).mp hev [] (hnil ▸ hc_mem)
        simp at h0
    · have hempf : ((monTwoSATNormalizedClauses φ.1).any fun c ↦ c.isEmpty) = false :=
        Bool.eq_false_iff.mpr hemp
      have hwf := φ.2.1.1
      have hwft : φ.1.wellFormed = true := φ.1.wellFormed_eq_true_iff.mpr hwf
      have hall2 : (φ.1.formula.all fun c ↦ decide (c.length ≤ 2)) = true :=
        List.all_eq_true.mpr fun c hc ↦ decide_eq_true (φ.2.2.2 c hc)
      have hmon_bool : ((φ.1.formula.all fun c ↦ c.all fun l ↦ l.2) ||
          (φ.1.formula.all fun c ↦ c.all fun l ↦ !l.2)) = true := by
        rcases φ.2.1.2 with hpos | hneg
        · exact Bool.or_eq_true_iff.mpr (Or.inl (List.all_eq_true.mpr fun c hc ↦
            List.all_eq_true.mpr fun l hl ↦ hpos c hc l hl))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun c hc ↦
            List.all_eq_true.mpr fun l hl ↦ by simp [hneg c hc l hl]))
      have hlen_tab : (monTwoSATToPermTable φ.1).length =
          (φ.1.numVars + 1) + 4 * (monTwoSATPairNatList φ.1).length := by
        simp [monTwoSATToPermTable, hwft, hall2, hmon_bool, hempf]
      rw [ite_eq_right hemp, hlen_tab]
      have hm_eq : ((φ.1.numVars + 1 + 4 * (monTwoSATPairNatList φ.1).length) -
          (φ.1.numVars + 1)) / 4 = (monTwoSATPairNatList φ.1).length := by omega
      rw [hm_eq]
      set m := (monTwoSATPairNatList φ.1).length
      have hcast : ((4 : ℤ) ^ m * (SharpDeclaredSAT φ.1 : ℤ)).toNat =
          4 ^ m * SharpDeclaredSAT φ.1 := by
        have : (4 : ℤ) ^ m * (SharpDeclaredSAT φ.1 : ℤ) =
            ((4 ^ m * SharpDeclaredSAT φ.1 : ℕ) : ℤ) := by push_cast; rfl
        rw [this, Int.toNat_natCast]
      have hpow4 : 2 ^ (2 * m) = 4 ^ m := by
        rw [pow_mul]; norm_num
      rw [hcast, hpow4, Nat.mul_div_cancel_left _ (by positivity)]
  let rSatToMon2 (φ : CNF ℕ) : {ψ : DeclaredCNF // ψ ∈ monotoneKSATSet 2} :=
    let ψ₀ := declaredOfCNF φ
    ⟨toMonotoneExact (toTwoSATExact ψ₀),
     toMonotoneDeclaredCNF_isMonotone _ _,
     toMonotoneDeclaredCNF_isKSAT le_rfl _ (toTwoSATPowSucc_isKSAT le_rfl _ _)⟩
  have hrSatToMon2 : ComputableInPolyTime rSatToMon2 encCNF
      (encRestricted (monotoneKSATSet 2)) :=
    ((computableInPolyTime_toMonotoneExact.comp computableInPolyTime_toTwoSATExact).comp
      computableInPolyTime_declaredOfCNF).of_enc_eq fun _ ↦ rfl
  let postSatToMon2 (p : CNF ℕ × ℕ) : ℕ :=
    let ψ₀ := declaredOfCNF p.1
    (p.2 % (2 ^ ((toTwoSATExact ψ₀).numVars + 1))) % (2 ^ ψ₀.numVars + 1)
  have hpostSatToMon2 : ComputableInPolyTime postSatToMon2 (encPair encCNF encNat) encNat := by
    have hψ₀ := computableInPolyTime_declaredOfCNF.comp (ComputableInPolyTime.fst encCNF encNat)
    have hinter := computableInPolyTime_postModTwoPowSuccExp.comp
      ((computableInPolyTime_toTwoSATExact.comp hψ₀).prod (ComputableInPolyTime.snd _ _))
    exact computableInPolyTime_postModTwoPowSucc.comp (hψ₀.prod hinter)
  have hmet_sat : MetricReducible encCNF (encRestricted (monotoneKSATSet 2)) encNat encNat
      SharpThreeSAT (sharpRestricted (monotoneKSATSet 2)) := by
    have hall3 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3))
        encCNF encBool := by
      have hgt3 : ComputableInPolyTime (fun c : Clause ℕ ↦ !(decide (c.length ≤ 3)))
          (encClause encNat) encBool := by
        have hl := ComputableInPolyTime.length_list (encPair encNat encBool)
        fun_prop
      have hbad := ComputableInPolyTime.filterWithInput
        (test := fun (_ : CNF ℕ) (c : Clause ℕ) ↦ !decide (c.length ≤ 3))
        (ComputableInPolyTime.id' (encIn := encCNF))
        ((hgt3.comp (ComputableInPolyTime.snd encCNF (encClause encNat))).of_enc_eq fun _ ↦ rfl)
      have hlenB := ComputableInPolyTime.unary_to_binary.comp
        (CNF.computableInPolyTime_length hbad)
      have heq0 : ComputableInPolyTime (fun n : ℕ ↦ n == 0) encNat encBool :=
        (ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1)).of_enc_eq fun n ↦ by rcases n with _ | k <;> rfl
      refine (heq0.comp hlenB).of_enc_eq fun φ ↦ ?_
      congr 1
      by_cases h : (φ.all fun c ↦ decide (c.length ≤ 3)) = true
      · have hemp : (φ.filter fun c ↦ !decide (c.length ≤ 3)) = [] :=
          List.filter_eq_nil_iff.mpr fun c hc ↦ by simp [List.all_eq_true.mp h c hc]
        simp [h, hemp]
      · obtain ⟨c, hc, hnc⟩ := exists_of_all_ne_true h
        have hpos : 0 < (φ.filter fun c ↦ !decide (c.length ≤ 3)).length :=
          List.length_pos_of_ne_nil
            (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, by simp [hnc]⟩))
        simp [Bool.eq_false_iff.mpr h, Nat.ne_of_gt hpos]
    have hpost3 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          if p.1.all (fun c ↦ decide (c.length ≤ 3)) then postSatToMon2 p else 0)
        (encPair encCNF encNat) encNat :=
      (hall3.comp (ComputableInPolyTime.fst _ _)).ite hpostSatToMon2
        (ComputableInPolyTime.const 0)
    refine ⟨rSatToMon2, fun p ↦ if p.1.all (fun c ↦ decide (c.length ≤ 3)) then
        postSatToMon2 p else 0, hrSatToMon2, hpost3, fun φ ↦ ?_⟩
    rw [sharpRestricted_eq]
    dsimp only [SharpThreeSAT, rSatToMon2, postSatToMon2]
    split_ifs with h3
    · rw [SharpDeclaredSAT_eq_mod_toMonotoneExact, SharpDeclaredSAT_eq_mod_toTwoSATExact,
        SharpDeclaredSAT_declaredOfCNF]
    · rfl
  exact ⟨hmet_mon,
    SharpThreeSAT_sharpPComplete.2.sharpPMetricHard.trans (hmet_sat.trans hmet_mon)⟩

end Papers.arxiv_2304_02524

end
