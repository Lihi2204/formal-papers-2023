module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PCP.TwoProverGame.CommutingValue
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2303_02301.WeakStability

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Fintype.Basic
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.State.Spectrum

/-!
# Section 3 Foundations: Nonlocal Games, Ozawa's Product, and Hilbert-Space Values

This module formalizes the nonlocal-game and operator-algebraic framework of Section 3 of Fox,
Goldbring, and Hart, *Locally universal C\*-algebras with computable presentations*
(`arXiv:2303.02301`), under standard Lean axioms:

* Partial-recursive simulation of deterministic multi-tape Turing machines
  (`computable_of_computableInTimeAndSpace`, `computable_of_computableInPolyTime`).
* Nonlocal games `NonlocalGame n k` (`main.tex:514`) and their bridge `toTwoProverGame` to
  `Cslib.PCP.TwoProverGame`.
* Lemma 12 (`\label{definable}`, `main.tex:520–522`): `lemma_definable`.
* `GameMeasurement`, Ozawa's symmetric product `ozawaBullet` (`A • B`, `main.tex:526`),
  `GameStrategy`, `correlation`, `gameOperator` (`𝔊(A, B)`, `main.tex:532`), and `strategyValue`
  (`val(𝔊, σ) = φ(𝔊(A, B))`, `main.tex:531–532`).
* Commuting strategies, `δ`-op-almost-commuting measurement pairs and strategies (`main.tex:528`),
  Hilbert-space `B(ℋ)` values `commutingValue` (`val^{co}(𝔊)`, `main.tex:533`) and
  `deltaOpCommutingValue` (`val^{co}_{δ, op}(𝔊)`, `main.tex:534`), and their GNS equivalence with
  C\*-algebraic strategies (`commutingValue_eq_twoProverGame_commutingValue`,
  `norm_gameOperator_le_deltaOpCommutingValue`).
-/

public section

namespace Papers.arxiv_2303_02301

open scoped ComplexOrder InnerProductSpace
open Filter Topology PaperLib PaperLib.CStarAlgebra

section MultiTapeTMSimulation

private abbrev SimKey : Type :=
  ℕ × Option Bool × List (Option Bool)

private abbrev SimAct : Type :=
  ℕ × List (Option (Option Bool) × ℕ) × Option Bool × Option ℕ

private abbrev SimCell : Type :=
  (ℕ × ℕ) × Option Bool

private abbrev SimCfg : Type :=
  Option ℕ × ℕ × List SimCell × List ℕ × List Bool

private def encodeSign : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

private lemma encodeSign_eq_cast_add_one (m : SignType) :
    (encodeSign m : ℤ) = (m.cast : ℤ) + 1 := by
  cases m <;> rfl

private lemma val_moveInputPos_eq_encodeSign {n : ℕ} (pos : Fin (n + 2)) (m : SignType) :
    (Turing.moveInputPos pos m).val = min (n + 1) (pos.val + encodeSign m - 1) := by
  have hval := Turing.val_moveInputPos_eq pos m
  have hlt := pos.isLt
  cases m <;> simp only [encodeSign, SignType.cast] at hval ⊢ <;> omega

private def defaultSimAct : SimAct :=
  (1, [], none, none)

private def simInputSym (input : List Bool) (inPos : ℕ) : Option Bool :=
  if inPos = 0 ∨ inPos = input.length + 1 then none else input[inPos - 1]?

private lemma primrec_simInputSym : Primrec₂ simInputSym := by
  have h : Primrec (fun p : List Bool × ℕ ↦ simInputSym p.1 p.2) := by
    unfold simInputSym
    refine Primrec.ite ?_ (Primrec.const (none : Option Bool)) ?_
    · exact PrimrecPred.or
        (Primrec.eq.comp Primrec.snd (Primrec.const 0))
        (Primrec.eq.comp Primrec.snd
          (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)))
    · exact Primrec.list_getElem?.comp Primrec.fst
        (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
  exact Primrec.to₂ h

private lemma listLookup_decEq_eq {α β : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (a : α) (l : List (α × β)) :
    @List.lookup α β instBEqOfDecidableEq a l = l.lookup a := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩
    dsimp only [List.lookup]
    have hbeq : @BEq.beq α instBEqOfDecidableEq a k = (a == k) := by
      change decide (a = k) = (a == k)
      by_cases h : a = k
      · subst h; simp
      · simp [beq_false_of_ne h, h]
    rw [hbeq, ih]

private def simStep (k : ℕ) (table : List (SimKey × SimAct)) (input : List Bool)
    (c : SimCfg) : SimCfg :=
  match c.1 with
  | none => c
  | some qIdx =>
    let inPos := c.2.1
    let tapes := c.2.2.1
    let workPos := c.2.2.2.1
    let out := c.2.2.2.2
    let inSym := simInputSym input inPos
    let workSyms := (List.range k).map fun i ↦
      (tapes.lookup (i, workPos.getD i 0)).getD none
    let act := (table.lookup (qIdx, inSym, workSyms)).getD defaultSimAct
    let inMove := act.1
    let workActs := act.2.1
    let outSym := act.2.2.1
    let nextSt := act.2.2.2
    let inPos' := if input.length + 1 ≤ inPos + inMove - 1 then input.length + 1
      else inPos + inMove - 1
    let newCells := (List.range k).filterMap fun i ↦
      ((workActs.getD i (none, 1)).1).map fun s ↦ ((i, workPos.getD i 0), s)
    let tapes' := newCells ++ tapes
    let workPos' := (List.range k).map fun i ↦
      workPos.getD i 0 + (workActs.getD i (none, 1)).2 - 1
    let out' := out ++ outSym.toList
    (nextSt, inPos', tapes', workPos', out')

private lemma primrec_simStep (k : ℕ) (table : List (SimKey × SimAct)) :
    Primrec₂ (simStep k table) := by
  have hst : Primrec fun p : List Bool × SimCfg ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hc : Primrec fun p : List Bool × SimCfg ↦ p.2 := Primrec.snd
  let inpF : (List Bool × SimCfg) × ℕ → List Bool := fun x ↦ x.1.1
  let inPosF : (List Bool × SimCfg) × ℕ → ℕ := fun x ↦ x.1.2.2.1
  let tapesF : (List Bool × SimCfg) × ℕ → List SimCell := fun x ↦ x.1.2.2.2.1
  let workPosF : (List Bool × SimCfg) × ℕ → List ℕ := fun x ↦ x.1.2.2.2.2.1
  let outF : (List Bool × SimCfg) × ℕ → List Bool := fun x ↦ x.1.2.2.2.2.2
  let qIdxF : (List Bool × SimCfg) × ℕ → ℕ := fun x ↦ x.2
  have hinp : Primrec inpF := Primrec.fst.comp Primrec.fst
  have hinPos : Primrec inPosF :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have htapes : Primrec tapesF :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hworkPos : Primrec workPosF :=
    Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hout : Primrec outF :=
    Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hqIdx : Primrec qIdxF := Primrec.snd
  have hinSym : Primrec fun x ↦ simInputSym (inpF x) (inPosF x) :=
    primrec_simInputSym.comp hinp hinPos
  have hworkSyms : Primrec fun x ↦
      (List.range k).map fun i ↦ ((tapesF x).lookup (i, (workPosF x).getD i 0)).getD none := by
    have hwStep : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦
        ((tapesF y.1).lookup (y.2, (workPosF y.1).getD y.2 0)).getD none := by
      have hkey : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦
          (y.2, (workPosF y.1).getD y.2 0) :=
        Primrec.pair Primrec.snd
          ((Primrec.list_getD 0).comp (hworkPos.comp Primrec.fst) Primrec.snd)
      have hlk : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦
          (tapesF y.1).lookup (y.2, (workPosF y.1).getD y.2 0) :=
        (Primrec.listLookup.comp hkey (htapes.comp Primrec.fst)).of_eq fun _ ↦
          listLookup_decEq_eq _ _
      exact Primrec.option_getD.comp hlk (Primrec.const (none : Option Bool))
    exact Primrec.list_map (Primrec.const (List.range k)) (Primrec.to₂ hwStep)
  let actF : (List Bool × SimCfg) × ℕ → SimAct := fun x ↦
    (table.lookup (qIdxF x, simInputSym (inpF x) (inPosF x),
      (List.range k).map fun i ↦
        ((tapesF x).lookup (i, (workPosF x).getD i 0)).getD none)).getD defaultSimAct
  have hactLk : Primrec fun x : (List Bool × SimCfg) × ℕ ↦
      table.lookup (qIdxF x, simInputSym (inpF x) (inPosF x),
        (List.range k).map fun i ↦
          ((tapesF x).lookup (i, (workPosF x).getD i 0)).getD none) :=
    (Primrec.listLookup.comp (Primrec.pair hqIdx (Primrec.pair hinSym hworkSyms))
      (Primrec.const table)).of_eq fun _ ↦ listLookup_decEq_eq _ _
  have hact : Primrec actF :=
    Primrec.option_getD.comp hactLk (Primrec.const defaultSimAct)
  have hinMove : Primrec fun x ↦ (actF x).1 := Primrec.fst.comp hact
  have hworkActs : Primrec fun x ↦ (actF x).2.1 := Primrec.fst.comp (Primrec.snd.comp hact)
  have houtSym : Primrec fun x ↦ (actF x).2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hact))
  have hnextSt : Primrec fun x ↦ (actF x).2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hact))
  have hrawPos : Primrec fun x ↦ inPosF x + (actF x).1 - 1 :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hinPos hinMove) (Primrec.const 1)
  have hmaxPos : Primrec fun x ↦ (inpF x).length + 1 :=
    Primrec.succ.comp (Primrec.list_length.comp hinp)
  have hinPos' : Primrec fun x ↦
      if (inpF x).length + 1 ≤ inPosF x + (actF x).1 - 1 then (inpF x).length + 1
      else inPosF x + (actF x).1 - 1 :=
    Primrec.ite (Primrec.nat_le.comp hmaxPos hrawPos) hmaxPos hrawPos
  have hnewCells : Primrec fun x ↦
      (List.range k).filterMap fun i ↦
        (((actF x).2.1.getD i (none, 1)).1).map fun s ↦ ((i, (workPosF x).getD i 0), s) := by
    have hncStep : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦
        (((actF y.1).2.1.getD y.2 (none, 1)).1).map fun s ↦
          ((y.2, (workPosF y.1).getD y.2 0), s) := by
      have hwOpt : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦
          ((actF y.1).2.1.getD y.2 (none, 1)).1 :=
        Primrec.fst.comp
          ((Primrec.list_getD (none, 1)).comp (hworkActs.comp Primrec.fst) Primrec.snd)
      have hcellKey : Primrec fun y : (((List Bool × SimCfg) × ℕ) × ℕ) × Option Bool ↦
          (y.1.2, (workPosF y.1.1).getD y.1.2 0) :=
        Primrec.pair (Primrec.snd.comp Primrec.fst)
          ((Primrec.list_getD 0).comp (hworkPos.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
      have hpairS : Primrec fun z : (((List Bool × SimCfg) × ℕ) × ℕ) × Option Bool ↦
          ((z.1.2, (workPosF z.1.1).getD z.1.2 0), z.2) :=
        Primrec.pair hcellKey Primrec.snd
      exact Primrec.option_map hwOpt (Primrec.to₂ hpairS)
    exact Primrec.listFilterMap (Primrec.const (List.range k)) (Primrec.to₂ hncStep)
  have htapes' : Primrec fun x ↦
      ((List.range k).filterMap fun i ↦
        (((actF x).2.1.getD i (none, 1)).1).map fun s ↦
          ((i, (workPosF x).getD i 0), s)) ++ tapesF x :=
    Primrec.list_append.comp hnewCells htapes
  have hworkPos' : Primrec fun x ↦
      (List.range k).map fun i ↦
        (workPosF x).getD i 0 + ((actF x).2.1.getD i (none, 1)).2 - 1 := by
    have hwpStep : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦
        (workPosF y.1).getD y.2 0 + ((actF y.1).2.1.getD y.2 (none, 1)).2 - 1 := by
      have hp_i : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦ (workPosF y.1).getD y.2 0 :=
        (Primrec.list_getD 0).comp (hworkPos.comp Primrec.fst) Primrec.snd
      have hm_i : Primrec fun y : ((List Bool × SimCfg) × ℕ) × ℕ ↦
          ((actF y.1).2.1.getD y.2 (none, 1)).2 :=
        Primrec.snd.comp
          ((Primrec.list_getD (none, 1)).comp (hworkActs.comp Primrec.fst) Primrec.snd)
      exact Primrec.nat_sub.comp (Primrec.nat_add.comp hp_i hm_i) (Primrec.const 1)
    exact Primrec.list_map (Primrec.const (List.range k)) (Primrec.to₂ hwpStep)
  have hout' : Primrec fun x ↦ outF x ++ (actF x).2.2.1.toList :=
    Primrec.list_append.comp hout (Primrec.optionToList.comp houtSym)
  have hsome : Primrec fun x : (List Bool × SimCfg) × ℕ ↦
      ((actF x).2.2.2,
        if (inpF x).length + 1 ≤ inPosF x + (actF x).1 - 1 then (inpF x).length + 1
        else inPosF x + (actF x).1 - 1,
        ((List.range k).filterMap fun i ↦
          (((actF x).2.1.getD i (none, 1)).1).map fun s ↦
            ((i, (workPosF x).getD i 0), s)) ++ tapesF x,
        (List.range k).map fun i ↦
          (workPosF x).getD i 0 + ((actF x).2.1.getD i (none, 1)).2 - 1,
        outF x ++ (actF x).2.2.1.toList) :=
    Primrec.pair hnextSt
      (Primrec.pair hinPos' (Primrec.pair htapes' (Primrec.pair hworkPos' hout')))
  have hstepUncurry : Primrec fun p : List Bool × SimCfg ↦ simStep k table p.1 p.2 := by
    refine (Primrec.option_casesOn hst hc (Primrec.to₂ hsome)).of_eq ?_
    rintro ⟨input, st, inPos, tapes, workPos, out⟩
    cases st <;> rfl
  exact Primrec.to₂ hstepUncurry

private def simInit (k q₀Idx : ℕ) (T : ℕ) : SimCfg :=
  (some q₀Idx, 1, [], (List.range k).map (fun _ ↦ T + 1), [])

private def simRun (k q₀Idx : ℕ) (table : List (SimKey × SimAct))
    (input : List Bool) (T : ℕ) : SimCfg :=
  (simStep k table input)^[T] (simInit k q₀Idx T)

private lemma primrec_simRun (k q₀Idx : ℕ) (table : List (SimKey × SimAct)) :
    Primrec₂ (simRun k q₀Idx table) := by
  have hinit : Primrec fun p : List Bool × ℕ ↦ simInit k q₀Idx p.2 := by
    unfold simInit
    refine Primrec.pair (Primrec.const (some q₀Idx))
      (Primrec.pair (Primrec.const 1)
        (Primrec.pair (Primrec.const [])
          (Primrec.pair ?_ (Primrec.const []))))
    exact Primrec.list_map (Primrec.const (List.range k))
      (Primrec.to₂ (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
  have hstep : Primrec₂ fun (p : List Bool × ℕ) (c : SimCfg) ↦ simStep k table p.1 c :=
    (primrec_simStep k table).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.to₂ (Primrec.nat_iterate Primrec.snd hinit hstep)

private lemma lookup_filterMap_range_cells (k : ℕ) (workPos : List ℕ)
    (workActs : List (Option (Option Bool) × ℕ)) (tapes : List SimCell)
    (i : ℕ) (hi : i < k) (p : ℕ) :
    ((((List.range k).filterMap fun j ↦
        ((workActs.getD j (none, 1)).1).map fun s ↦ ((j, workPos.getD j 0), s)) ++
        tapes).lookup (i, p)).getD none =
      match (workActs.getD i (none, 1)).1 with
      | none => (tapes.lookup (i, p)).getD none
      | some s => if p = workPos.getD i 0 then s else (tapes.lookup (i, p)).getD none := by
  rw [List.lookup_append]
  set g : ℕ → Option SimCell := fun j ↦
    ((workActs.getD j (none, 1)).1).map fun s ↦ ((j, workPos.getD j 0), s)
  have hlookup_in : ∀ (l : List ℕ), (∀ j ∈ l, j ≠ i) →
      ((l.filterMap g).lookup (i, p)) = none := by
    intro l hl
    induction l with
    | nil => rfl
    | cons j tl ih =>
      have hj : j ≠ i := hl j List.mem_cons_self
      have htl : ∀ j' ∈ tl, j' ≠ i := fun j' hj' ↦ hl j' (List.mem_cons_of_mem j hj')
      simp only [List.filterMap_cons, g]
      cases (workActs.getD j (none, 1)).1 with
      | none => exact ih htl
      | some s =>
        simp only [Option.map_some, List.lookup_cons]
        have hbeq : ((i, p) == (j, workPos.getD j 0)) = false :=
          beq_false_of_ne fun h ↦ hj (Prod.mk.inj h).1.symm
        rw [hbeq]
        exact ih htl
  have hsplit : List.range k =
      List.range i ++ (i :: (List.range (k - i - 1)).map (· + (i + 1))) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      rw [List.getElem_range]
      by_cases hlt : idx < i
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hgt
        · simp
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show idx - i ≠ 0 by omega)
          simp [hd]; omega
  rw [hsplit, List.filterMap_append, List.lookup_append]
  have hleft_none : ((List.range i).filterMap g).lookup (i, p) = none :=
    hlookup_in _ fun j hj ↦ (List.mem_range.mp hj).ne
  have hright_none :
      (((List.range (k - i - 1)).map (· + (i + 1))).filterMap g).lookup (i, p) = none := by
    refine hlookup_in _ fun j hj ↦ ?_
    rcases List.mem_map.mp hj with ⟨d, _, rfl⟩
    omega
  rw [hleft_none, Option.none_or, List.filterMap_cons]
  have hgi : g i =
      ((workActs.getD i (none, 1)).1).map (fun s ↦ ((i, workPos.getD i 0), s)) := rfl
  rw [hgi]
  cases hact : (workActs.getD i (none, 1)).1 with
  | none =>
    rw [Option.map_none, hright_none]
    rfl
  | some s =>
    rw [Option.map_some, List.lookup_cons]
    dsimp only
    by_cases hp : p = workPos.getD i 0
    · subst hp; simp
    · have hbeq : ((i, p) == (i, workPos.getD i 0)) = false :=
        beq_false_of_ne fun h ↦ hp (Prod.mk.inj h).2
      rw [hbeq]
      dsimp only
      rw [hright_none, ite_eq_right hp]
      rfl

/-- Every function between `Primcodable` types computable in time and space on a deterministic
multi-tape Turing machine with finitely many states relative to `Computable` binary encodings is
`Computable` in Mathlib's partial-recursive sense. -/
theorem computable_of_computableInTimeAndSpace {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {t s : α → ℕ}
    (h : Turing.MultiTapeTM.ComputableInTimeAndSpace f encIn encOut t s)
    (hIn : _root_.Computable encIn) (hOut : _root_.Computable encOut) :
    _root_.Computable f := by
  classical
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let q₀Idx : ℕ := (eS tm.q₀).val
  let domList : List (State × Option Bool × (Fin k → Option Bool)) := Finset.univ.toList
  let encodeKey (x : State × Option Bool × (Fin k → Option Bool)) : SimKey :=
    ((eS x.1).val, x.2.1, List.ofFn x.2.2)
  let encodeAct (act : Turing.Action k Bool State) : SimAct :=
    (encodeSign act.inputTape,
      List.ofFn (fun i : Fin k ↦ ((act.workTapes i).1, encodeSign (act.workTapes i).2)),
      act.output,
      act.state.map fun q ↦ (eS q).val)
  let table : List (SimKey × SimAct) :=
    domList.map fun x ↦ (encodeKey x, encodeAct (tm.tr x.1 x.2.1 x.2.2))
  have hencodeKey_inj : Function.Injective encodeKey := by
    rintro ⟨q₁, i₁, w₁⟩ ⟨q₂, i₂, w₂⟩ heq
    rcases Prod.mk.inj heq with ⟨hq, hiw⟩
    rcases Prod.mk.inj hiw with ⟨hi, hw⟩
    have hq_eq : q₁ = q₂ := eS.injective (Fin.ext hq)
    have hw_eq : w₁ = w₂ := List.ofFn_injective hw
    subst hq_eq hi hw_eq; rfl
  have htable_lookup : ∀ (q : State) (inp : Option Bool) (work : Fin k → Option Bool),
      (table.lookup (encodeKey (q, inp, work))).getD defaultSimAct =
        encodeAct (tm.tr q inp work) := by
    intro q inp work
    have hmem : (q, inp, work) ∈ domList := Finset.mem_toList.mpr (Finset.mem_univ _)
    suffices ∀ l : List (State × Option Bool × (Fin k → Option Bool)),
        (q, inp, work) ∈ l →
        (l.map fun x ↦ (encodeKey x, encodeAct (tm.tr x.1 x.2.1 x.2.2))).lookup
          (encodeKey (q, inp, work)) = some (encodeAct (tm.tr q inp work)) by
      rw [this domList hmem]; rfl
    intro l hl
    induction l with
    | nil => simp at hl
    | cons hd tl ih =>
      simp only [List.map_cons, List.lookup_cons]
      by_cases hhd : encodeKey (q, inp, work) = encodeKey hd
      · have heq := hencodeKey_inj hhd; subst heq; simp
      · rw [beq_false_of_ne hhd]
        rcases List.mem_cons.mp hl with rfl | htl
        · exact absurd rfl hhd
        · exact ih htl
  let Rel (input : List Bool) (T : ℕ) (cfg : Turing.Cfg k Bool State input) (sc : SimCfg) : Prop :=
    sc.1 = cfg.state.map (fun q ↦ (eS q).val) ∧
    sc.2.1 = cfg.inputPos.val ∧
    (∀ (i : Fin k) (z : ℤ),
      1 ≤ z + ((T + 1 : ℕ) : ℤ) →
        (sc.2.2.1.lookup (i.val, (z + ((T + 1 : ℕ) : ℤ)).toNat)).getD none =
          cfg.workTapes i z) ∧
    (∀ i : Fin k, (cfg.workTapePos i).natAbs ≤ T ∧
      sc.2.2.2.1.getD i.val 0 = (cfg.workTapePos i + ((T + 1 : ℕ) : ℤ)).toNat) ∧
    sc.2.2.2.2 = cfg.output ∧
    sc.2.2.2.1.length = k
  have hRel_simRun : ∀ (input : List Bool) (T : ℕ),
      Rel input T (tm.runFrom (tm.initCfg input) T) (simRun k q₀Idx table input T) := by
    intro input T
    suffices ∀ n ≤ T,
        Rel input T (tm.runFrom (tm.initCfg input) n)
          ((simStep k table input)^[n] (simInit k q₀Idx T)) ∧
        ∀ i : Fin k, ((tm.runFrom (tm.initCfg input) n).workTapePos i).natAbs ≤ n from
      (this T le_rfl).1
    intro n hn
    induction n with
    | zero =>
      refine ⟨⟨rfl, rfl, fun _ _ _ ↦ rfl, ?_, rfl, by simp [simInit]⟩,
        fun _ ↦ by simp [Turing.MultiTapeTM.runFrom, Turing.MultiTapeNTM.initCfg]⟩
      intro i
      simp only [Turing.MultiTapeTM.runFrom, Function.iterate_zero, id_eq,
        Turing.MultiTapeNTM.initCfg, Turing.Cfg.init, Int.natAbs_zero, Nat.zero_le, true_and,
        simInit]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
      simp
    | succ n ih =>
      obtain ⟨⟨hst, hinPos, htapes, hpos, hout, hlen_pos⟩, hbound_n⟩ := ih (Nat.le_of_succ_le hn)
      set cfg := tm.runFrom (tm.initCfg input) n
      set sc := (simStep k table input)^[n] (simInit k q₀Idx T)
      have hrun_succ : tm.runFrom (tm.initCfg input) (n + 1) = tm.step cfg :=
        Function.iterate_succ_apply' tm.step n (tm.initCfg input)
      have hsim_succ : (simStep k table input)^[n + 1] (simInit k q₀Idx T) =
          simStep k table input sc :=
        Function.iterate_succ_apply' (simStep k table input) n (simInit k q₀Idx T)
      rw [hrun_succ, hsim_succ]
      rcases hq : cfg.state with _ | q
      · have hsc1 : sc.1 = none := by rw [hst, hq]; rfl
        rw [Turing.MultiTapeTM.step_of_halt hq]
        have hstep_sc : simStep k table input sc = sc := by
          rcases sc with ⟨st, a, b, c, d⟩; dsimp at hsc1; subst hsc1; rfl
        rw [hstep_sc]
        exact ⟨⟨hst, hinPos, htapes, hpos, hout, hlen_pos⟩,
          fun i ↦ (hbound_n i).trans (Nat.le_succ n)⟩
      · have hsc1 : sc.1 = some (eS q).val := by rw [hst, hq]; rfl
        rw [tm.step_of_state hq]
        have hinSym_eq : simInputSym input sc.2.1 = cfg.inputSymbol := by
          rw [hinPos]
          unfold simInputSym Turing.Cfg.inputSymbol
          by_cases h0 : cfg.inputPos = 0
          · simp [h0]
          · have hv0 : cfg.inputPos.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
            by_cases h1 : cfg.inputPos.val = input.length + 1
            · simp [h0, h1]
            · have hlt_in : cfg.inputPos.val - 1 < input.length := by
                have := cfg.inputPos.isLt; omega
              simp [h0, hv0, h1, List.getElem?_eq_getElem hlt_in]
        have hworkSyms_eq :
            ((List.range k).map fun i ↦ (sc.2.2.1.lookup (i, sc.2.2.2.1.getD i 0)).getD none) =
              List.ofFn cfg.workTapeSymbols := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            let i : Fin k := ⟨idx, by simpa using h1⟩
            have hi_abs : (cfg.workTapePos i).natAbs ≤ n := hbound_n i
            have hi_ge1 : 1 ≤ cfg.workTapePos i + ((T + 1 : ℕ) : ℤ) := by omega
            rw [(hpos i).2]
            exact htapes i (cfg.workTapePos i) hi_ge1
        rcases sc with ⟨_, inPos, tapes, workPos, out⟩
        dsimp at hsc1 hinPos htapes hpos hout hlen_pos hinSym_eq hworkSyms_eq
        subst hsc1
        simp only [simStep, hinSym_eq, hworkSyms_eq]
        have hact_eq : (table.lookup ((eS q).val, cfg.inputSymbol,
          List.ofFn cfg.workTapeSymbols)).getD defaultSimAct =
            encodeAct (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) :=
          htable_lookup q cfg.inputSymbol cfg.workTapeSymbols
        rw [hact_eq]
        set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
        have hworkActs_getD : ∀ i : Fin k,
            (List.ofFn (fun j : Fin k ↦
              ((act.workTapes j).1, encodeSign (act.workTapes j).2))).getD i.val (none, 1) =
              ((act.workTapes i).1, encodeSign (act.workTapes i).2) := by
          intro i
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
          simp [i.isLt]
        have hbound_next : ∀ i : Fin k, ((act.apply cfg).workTapePos i).natAbs ≤ n + 1 := by
          intro i
          have hmove := abs_le.mp (Turing.workTapePos_apply_le act cfg i)
          have hprev := hbound_n i
          omega
        refine ⟨⟨rfl, ?_, ?_, ?_, ?_, by simp⟩, hbound_next⟩
        · rw [Turing.Action.apply_inputPos, val_moveInputPos_eq_encodeSign, hinPos]
          dsimp [encodeAct]
          by_cases hle : input.length + 1 ≤ cfg.inputPos.val + encodeSign act.inputTape - 1
          · rw [ite_eq_left hle]; omega
          · rw [ite_eq_right hle]; omega
        · intro i z hz1
          dsimp [encodeAct]
          rw [lookup_filterMap_range_cells k workPos _ tapes i.val i.isLt _, hworkActs_getD i]
          dsimp [Turing.Action.apply]
          have hcur_ge1 : 1 ≤ cfg.workTapePos i + ((T + 1 : ℕ) : ℤ) := by
            have := hbound_n i; omega
          have hpos_eq_iff :
              ((z + ((T : ℤ) + 1)).toNat = workPos.getD i.val 0) ↔ z = cfg.workTapePos i := by
            rw [(hpos i).2]
            omega
          cases hw : (act.workTapes i).1 with
          | none => exact htapes i z hz1
          | some s =>
            dsimp only
            by_cases hzeq : z = cfg.workTapePos i
            · rw [ite_eq_left (hpos_eq_iff.mpr hzeq), hzeq, Function.update_self]
            · rw [ite_eq_right (mt hpos_eq_iff.mp hzeq), Function.update_of_ne hzeq]
              exact htapes i z hz1
        · intro i
          refine ⟨(hbound_next i).trans hn, ?_⟩
          dsimp [encodeAct]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
          simp only [Option.map_some, Option.getD_some, (hpos i).2, hworkActs_getD i,
            Turing.Action.apply_workTapePos]
          have hcur_ge1 : 1 ≤ cfg.workTapePos i + ((T + 1 : ℕ) : ℤ) := by
            have := hbound_n i; omega
          have henc := encodeSign_eq_cast_add_one (act.workTapes i).2
          omega
        · simp [hout, encodeAct, Turing.Action.apply_output]
  let findOutOpt (a : α) (T : ℕ) : Option (List Bool) :=
    let sc := simRun k q₀Idx table (encIn a) T
    match sc.1 with
    | none => some sc.2.2.2.2
    | some _ => none
  have hcomp_findOutOpt : _root_.Computable₂ findOutOpt := by
    have hsc : _root_.Computable fun p : α × ℕ ↦ simRun k q₀Idx table (encIn p.1) p.2 :=
      (primrec_simRun k q₀Idx table).to_comp.comp (hIn.comp _root_.Computable.fst)
        _root_.Computable.snd
    have hmain : _root_.Computable (fun p : α × ℕ ↦ findOutOpt p.1 p.2) := by
      refine (_root_.Computable.option_casesOn (_root_.Computable.fst.comp hsc)
        (_root_.Computable.option_some.comp
          (_root_.Computable.snd.comp (_root_.Computable.snd.comp
            (_root_.Computable.snd.comp (_root_.Computable.snd.comp hsc)))))
        (_root_.Computable.const none).to₂).of_eq fun ⟨a, T⟩ ↦ ?_
      dsimp [findOutOpt]
      cases (simRun k q₀Idx table (encIn a) T).1 <;> rfl
    exact _root_.Computable.to₂ hmain
  have hcomp_encOut_f : _root_.Computable (fun a : α ↦ encOut (f a)) := by
    refine (Partrec.rfindOpt hcomp_findOutOpt).of_eq_tot fun a ↦ ?_
    obtain ⟨⟨T₀, hhalt₀, hout₀⟩, -, -⟩ := htm a
    have hrel₀ := hRel_simRun (encIn a) T₀
    have hmem₀ : encOut (f a) ∈ findOutOpt a T₀ := by
      unfold findOutOpt
      dsimp only
      rw [hrel₀.1, hhalt₀, Option.map_none]
      dsimp only
      rw [hrel₀.2.2.2.2.1, hout₀]
      rfl
    have hdom : (Nat.rfindOpt (findOutOpt a)).Dom :=
      Nat.rfindOpt_dom.mpr ⟨T₀, encOut (f a), hmem₀⟩
    have hget_mem : (Nat.rfindOpt (findOutOpt a)).get hdom ∈ Nat.rfindOpt (findOutOpt a) :=
      Part.get_mem hdom
    obtain ⟨T₁, hT₁⟩ := Nat.rfindOpt_spec hget_mem
    have hrel₁ := hRel_simRun (encIn a) T₁
    dsimp [findOutOpt] at hT₁
    rcases hst₁ : (tm.runFrom (tm.initCfg (encIn a)) T₁).state with _ | q₁
    · rw [hrel₁.1, hst₁] at hT₁
      simp only [Option.map_none, Option.mem_def, Option.some.injEq] at hT₁
      have hhalt₁ : (tm.runFrom (tm.initCfg (encIn a)) T₁).Halted := hst₁
      have heq_run : tm.runFrom (tm.initCfg (encIn a)) T₁ =
          tm.runFrom (tm.initCfg (encIn a)) T₀ := by
        rcases le_total T₁ T₀ with hle | hle
        · exact (tm.runFrom_eq_of_halt _ hle hhalt₁).symm
        · exact tm.runFrom_eq_of_halt _ hle hhalt₀
      have hout_eq : (Nat.rfindOpt (findOutOpt a)).get hdom = encOut (f a) := by
        rw [← hT₁, hrel₁.2.2.2.2.1, heq_run, hout₀]
      rwa [← hout_eq]
    · rw [hrel₁.1, hst₁] at hT₁; simp at hT₁
  let decodeOutOpt (a : α) (n : ℕ) : Option β :=
    match Encodable.decode (α := β) n with
    | none => none
    | some b => if encOut b = encOut (f a) then some b else none
  have hcomp_decodeOutOpt : _root_.Computable₂ decodeOutOpt := by
    have hdec : _root_.Computable fun p : α × ℕ ↦ Encodable.decode (α := β) p.2 :=
      _root_.Computable.decode.comp _root_.Computable.snd
    have hbranch : _root_.Computable₂ fun (p : α × ℕ) (b : β) ↦
        if encOut b = encOut (f p.1) then some b else none := by
      have heq_b : _root_.Computable fun x : (α × ℕ) × β ↦
          decide (Encodable.encode (encOut x.2) = Encodable.encode (encOut (f x.1.1))) :=
        ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp).comp
          (_root_.Computable.pair
            (_root_.Computable.encode.comp (hOut.comp _root_.Computable.snd))
            (_root_.Computable.encode.comp
              (hcomp_encOut_f.comp (_root_.Computable.fst.comp _root_.Computable.fst))))
      have hbr_main : _root_.Computable (fun x : (α × ℕ) × β ↦
          if encOut x.2 = encOut (f x.1.1) then some x.2 else none) := by
        refine (_root_.Computable.cond heq_b
          (_root_.Computable.option_some.comp _root_.Computable.snd)
          (_root_.Computable.const none)).of_eq fun ⟨⟨a, _⟩, b⟩ ↦ ?_
        by_cases h : encOut b = encOut (f a) <;> simp [h, Encodable.encode_inj]
      exact _root_.Computable.to₂ hbr_main
    have hdec_main : _root_.Computable (fun p : α × ℕ ↦ decodeOutOpt p.1 p.2) := by
      refine (_root_.Computable.option_casesOn hdec (_root_.Computable.const none) hbranch).of_eq
        fun ⟨a, n⟩ ↦ ?_
      dsimp [decodeOutOpt]
      cases Encodable.decode (α := β) n <;> rfl
    exact _root_.Computable.to₂ hdec_main
  refine (Partrec.rfindOpt hcomp_decodeOutOpt).of_eq_tot fun a ↦ ?_
  have hmem_fa : f a ∈ decodeOutOpt a (Encodable.encode (f a)) := by
    simp [decodeOutOpt, Encodable.encodek]
  have hdom : (Nat.rfindOpt (decodeOutOpt a)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Encodable.encode (f a), f a, hmem_fa⟩
  have hget_mem : (Nat.rfindOpt (decodeOutOpt a)).get hdom ∈ Nat.rfindOpt (decodeOutOpt a) :=
    Part.get_mem hdom
  obtain ⟨n₁, hn₁⟩ := Nat.rfindOpt_spec hget_mem
  dsimp [decodeOutOpt] at hn₁
  rcases hdec₁ : Encodable.decode (α := β) n₁ with _ | b
  · rw [hdec₁] at hn₁; simp at hn₁
  · rw [hdec₁] at hn₁
    dsimp only at hn₁
    by_cases heq : encOut b = encOut (f a)
    · rw [ite_eq_left heq] at hn₁
      simp only [Option.mem_def, Option.some.injEq] at hn₁
      have hb_eq : b = f a := encOut.injective heq
      rwa [← hb_eq, hn₁]
    · rw [ite_eq_right heq] at hn₁; simp at hn₁

/-- Every polynomial-time multi-tape TM computable function between `Primcodable` types (relative
to `Computable` binary encodings) is `Computable` in Mathlib's partial-recursive sense. -/
theorem computable_of_computableInPolyTime {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut)
    (hIn : _root_.Computable encIn) (hOut : _root_.Computable encOut) :
    _root_.Computable f := by
  obtain ⟨t, s, -, -, hts⟩ := h
  exact computable_of_computableInTimeAndSpace hts hIn hOut

end MultiTapeTMSimulation

section NonlocalGamesAndStrategies

/-- A **nonlocal game with `n` questions and `k` answers** (`main.tex:514`): a probability
distribution `pi` on `Fin n × Fin n` together with a Boolean decision predicate
`D : Fin n → Fin n → Fin k → Fin k → Bool`. -/
@[ext]
structure NonlocalGame (n k : ℕ) where
  /-- Question distribution `π` on `[n] × [n]`. -/
  pi : Fin n × Fin n → ℝ
  /-- Nonnegativity of question probabilities. -/
  pi_nonneg : ∀ xy, 0 ≤ pi xy
  /-- Normalization `∑_{x, y} π(x, y) = 1`. -/
  sum_pi_eq_one : ∑ xy : Fin n × Fin n, pi xy = 1
  /-- Decision predicate `D(x, y, a, b) ∈ {0, 1}`. -/
  D : Fin n → Fin n → Fin k → Fin k → Bool

namespace NonlocalGame

/-- Every `NonlocalGame n k` has `0 < n` since `Fin n × Fin n` supports a probability measure. -/
theorem n_pos {n k : ℕ} (G : NonlocalGame n k) : 0 < n := by
  by_contra h0
  have hn : n = 0 := by omega
  subst hn
  have hsum := G.sum_pi_eq_one
  simp at hsum

/-- Bridge from `NonlocalGame n k` to `Cslib.PCP.TwoProverGame (Fin n) (Fin n) (Fin k) (Fin k)`. -/
@[expose] noncomputable def toTwoProverGame {n k : ℕ} (G : NonlocalGame n k) :
    Cslib.PCP.TwoProverGame (Fin n) (Fin n) (Fin k) (Fin k) where
  questions := PMF.ofFintype (fun xy ↦ ENNReal.ofReal (G.pi xy)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun xy _ ↦ G.pi_nonneg xy, G.sum_pi_eq_one,
      ENNReal.ofReal_one]
  accepts x y a b := G.D x y a b = true

@[simp]
theorem toTwoProverGame_questions_toReal {n k : ℕ} (G : NonlocalGame n k)
    (xy : Fin n × Fin n) :
    (G.toTwoProverGame.questions xy).toReal = G.pi xy := by
  simp [toTwoProverGame, PMF.ofFintype_apply, ENNReal.toReal_ofReal (G.pi_nonneg xy)]

end NonlocalGame

/-- Formula `φ_k(X) = max(max_{1 ≤ i ≤ k} inf_{Z_i} ‖Z_i* Z_i - X_i‖, ‖∑_{i=1}^k X_i - I‖)`
(`main.tex:518`). -/
noncomputable abbrev povmFormula (k : ℕ) {C : Type*} [CStarAlgebra C] (X : Fin k → C) : ℝ :=
  PaperLib.CStarAlgebra.povmDefect X

/-- **Lemma 12** (`\label{definable}`, `main.tex:520–522`): for each `ε > 0` and `k ≥ 1`, there is
`δ > 0` such that in any unital C\*-algebra `C`, any tuple `A : Fin k → C` in the unit ball with
`povmFormula k A < δ` lies within `< ε` in every coordinate of an exact POVM `B : Fin k → C`. -/
theorem lemma_definable {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ δ > 0, ∀ {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
      (A : Fin k → C), (∀ i, ‖A i‖ ≤ 1) → povmFormula k A < δ →
      ∃ B : Fin k → C, PaperLib.CStarAlgebra.IsPOVM B ∧ ∀ i, ‖A i - B i‖ < ε := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact PaperLib.CStarAlgebra.exists_isPOVM_near_of_povmDefect_lt hε

/-- A **`G`-measurement in `C`** (`main.tex:524`): for each question `x : Fin n`, a POVM of length
`k` in `C` (`Cslib.Quantum.Measurement (Fin k) C`). -/
abbrev GameMeasurement {n k : ℕ} (_G : NonlocalGame n k) (C : Type*) [Ring C] [PartialOrder C] :=
  Fin n → Cslib.Quantum.Measurement (Fin k) C

/-- **Ozawa's symmetric product** `A • B := (1/2)(A^{1/2} B A^{1/2} + B^{1/2} A B^{1/2})`
(`main.tex:526`). -/
@[expose] noncomputable def ozawaBullet {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (a b : C) : C :=
  ((2⁻¹ : ℝ) : ℂ) • (CFC.sqrt a * b * CFC.sqrt a + CFC.sqrt b * a * CFC.sqrt b)

theorem ozawaBullet_eq {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (a b : C) :
    ozawaBullet a b =
      ((2⁻¹ : ℝ) : ℂ) • (CFC.sqrt a * b * CFC.sqrt a + CFC.sqrt b * a * CFC.sqrt b) := by rfl

theorem ozawaBullet_comm {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (a b : C) : ozawaBullet a b = ozawaBullet b a := by
  simp [ozawaBullet, add_comm]

theorem ozawaBullet_nonneg {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ ozawaBullet a b := by
  have hsa : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hsb : IsSelfAdjoint (CFC.sqrt b) := (CFC.sqrt_nonneg b).isSelfAdjoint
  have h1 : 0 ≤ CFC.sqrt a * b * CFC.sqrt a := by
    have heq : CFC.sqrt a * b * CFC.sqrt a =
        star (CFC.sqrt b * CFC.sqrt a) * (CFC.sqrt b * CFC.sqrt a) := by
      rw [star_mul, hsa.star_eq, hsb.star_eq]
      calc
        CFC.sqrt a * b * CFC.sqrt a
            = CFC.sqrt a * (CFC.sqrt b * CFC.sqrt b) * CFC.sqrt a := by
              rw [CFC.sqrt_mul_sqrt_self b hb]
        _ = (CFC.sqrt a * CFC.sqrt b) * (CFC.sqrt b * CFC.sqrt a) := by simp [mul_assoc]
    rw [heq]
    exact star_mul_self_nonneg _
  have h2 : 0 ≤ CFC.sqrt b * a * CFC.sqrt b := by
    have heq : CFC.sqrt b * a * CFC.sqrt b =
        star (CFC.sqrt a * CFC.sqrt b) * (CFC.sqrt a * CFC.sqrt b) := by
      rw [star_mul, hsa.star_eq, hsb.star_eq]
      calc
        CFC.sqrt b * a * CFC.sqrt b
            = CFC.sqrt b * (CFC.sqrt a * CFC.sqrt a) * CFC.sqrt b := by
              rw [CFC.sqrt_mul_sqrt_self a ha]
        _ = (CFC.sqrt b * CFC.sqrt a) * (CFC.sqrt a * CFC.sqrt b) := by simp [mul_assoc]
    rw [heq]
    exact star_mul_self_nonneg _
  rw [ozawaBullet, Complex.coe_smul]
  exact smul_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) (add_nonneg h1 h2)

theorem ozawaBullet_eq_mul_of_commute {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcomm : Commute a b) :
    ozawaBullet a b = a * b := by
  have hca : Commute (CFC.sqrt a) b := by
    rw [CFC.sqrt_eq_real_sqrt a ha]
    exact ha.isSelfAdjoint.commute_cfcₙ hcomm Real.sqrt
  have hcb : Commute (CFC.sqrt b) a := by
    rw [CFC.sqrt_eq_real_sqrt b hb]
    exact hb.isSelfAdjoint.commute_cfcₙ hcomm.symm Real.sqrt
  have h1 : CFC.sqrt a * b * CFC.sqrt a = a * b := by
    calc
      CFC.sqrt a * b * CFC.sqrt a = b * CFC.sqrt a * CFC.sqrt a := by rw [hca.eq]
      _ = b * (CFC.sqrt a * CFC.sqrt a) := by rw [mul_assoc]
      _ = b * a := by rw [CFC.sqrt_mul_sqrt_self a ha]
      _ = a * b := hcomm.symm.eq
  have h2 : CFC.sqrt b * a * CFC.sqrt b = a * b := by
    calc
      CFC.sqrt b * a * CFC.sqrt b = a * CFC.sqrt b * CFC.sqrt b := by rw [hcb.eq]
      _ = a * (CFC.sqrt b * CFC.sqrt b) := by rw [mul_assoc]
      _ = a * b := by rw [CFC.sqrt_mul_sqrt_self b hb]
  rw [ozawaBullet, h1, h2]
  module

theorem sum_ozawaBullet_eq_one {α β C : Type*} [Fintype α] [Fintype β] [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (M : Cslib.Quantum.Measurement α C)
    (N : Cslib.Quantum.Measurement β C) :
    ∑ a : α, ∑ b : β, ozawaBullet (M.effect a) (N.effect b) = 1 := by
  simp only [ozawaBullet]
  have h1 : (∑ a : α, ∑ b : β,
      CFC.sqrt (M.effect a) * N.effect b * CFC.sqrt (M.effect a)) = 1 := by
    calc
      (∑ a : α, ∑ b : β, CFC.sqrt (M.effect a) * N.effect b * CFC.sqrt (M.effect a))
          = ∑ a : α, CFC.sqrt (M.effect a) * (∑ b : β, N.effect b) * CFC.sqrt (M.effect a) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a : α, M.effect a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [N.sum_effect, mul_one, CFC.sqrt_mul_sqrt_self _ (M.nonneg a)]
      _ = 1 := M.sum_effect
  have h2 : (∑ a : α, ∑ b : β,
      CFC.sqrt (N.effect b) * M.effect a * CFC.sqrt (N.effect b)) = 1 := by
    rw [Finset.sum_comm]
    calc
      (∑ b : β, ∑ a : α, CFC.sqrt (N.effect b) * M.effect a * CFC.sqrt (N.effect b))
          = ∑ b : β, CFC.sqrt (N.effect b) * (∑ a : α, M.effect a) * CFC.sqrt (N.effect b) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ b : β, N.effect b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [M.sum_effect, mul_one, CFC.sqrt_mul_sqrt_self _ (N.nonneg b)]
      _ = 1 := N.sum_effect
  simp_rw [← Finset.smul_sum, Finset.sum_add_distrib, h1, h2]
  module

/-- Every unital `⋆`-homomorphism between C\*-algebras is monotone for the C\*-algebraic order. -/
theorem starAlgHom_monotone {C D : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (φ : C →⋆ₐ[ℂ] D) :
    Monotone φ := by
  intro a b hab
  rw [← sub_nonneg] at hab ⊢
  obtain ⟨z, hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hab
  rw [← map_sub, hz, map_mul, map_star]
  exact star_mul_self_nonneg (φ z)

theorem map_cfc_sqrt_of_nonneg {C D : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (φ : C →⋆ₐ[ℂ] D) {a : C}
    (ha : 0 ≤ a) : φ (CFC.sqrt a) = CFC.sqrt (φ a) := by
  have hφa : 0 ≤ φ a := by simpa using starAlgHom_monotone φ ha
  rw [CFC.sqrt_eq_real_sqrt a ha, CFC.sqrt_eq_real_sqrt (φ a) hφa]
  have hcont : Continuous φ.toNonUnitalStarAlgHom := map_continuous φ
  exact NonUnitalStarAlgHom.map_cfcₙ φ.toNonUnitalStarAlgHom Real.sqrt a
    (hφ := hcont) (ha := ha.isSelfAdjoint) (hφa := hφa.isSelfAdjoint)

theorem map_ozawaBullet {C D : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (φ : C →⋆ₐ[ℂ] D) {a b : C}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    φ (ozawaBullet a b) = ozawaBullet (φ a) (φ b) := by
  simp only [ozawaBullet, map_smul, map_add, map_mul, map_cfc_sqrt_of_nonneg φ ha,
    map_cfc_sqrt_of_nonneg φ hb]

/-- Push a `Cslib.Quantum.Measurement` forward along a unital `⋆`-homomorphism between
C\*-algebras. -/
@[expose] def mapMeasurement {α C D : Type*} [Fintype α] [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (φ : C →⋆ₐ[ℂ] D) (M : Cslib.Quantum.Measurement α C) : Cslib.Quantum.Measurement α D where
  effect a := φ (M.effect a)
  nonneg a := by simpa using starAlgHom_monotone φ (M.nonneg a)
  sum_effect := by rw [← map_sum, M.sum_effect, map_one]

/-- A **`G`-strategy in `C`** (`main.tex:526`): a pair `(A, B)` of `G`-measurements in `C` together
with a state `φ ∈ S(C)` (`Cslib.Quantum.AlgState C`). -/
@[ext]
structure GameStrategy {n k : ℕ} (G : NonlocalGame n k) (C : Type*) [Ring C] [PartialOrder C]
    [Algebra ℂ C] where
  /-- Alice's `G`-measurement. -/
  alice : GameMeasurement G C
  /-- Bob's `G`-measurement. -/
  bob : GameMeasurement G C
  /-- Shared state `φ ∈ S(C)`. -/
  state : Cslib.Quantum.AlgState C

/-- Correlation matrix `p_σ(a, b | x, y) = φ(A^x_a • B^y_b)` (`main.tex:526`). -/
noncomputable def GameStrategy.correlation {n k : ℕ} {G : NonlocalGame n k} {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C)
    (x y : Fin n) (a b : Fin k) : ℝ :=
  (σ.state (ozawaBullet ((σ.alice x).effect a) ((σ.bob y).effect b))).re

theorem GameStrategy.correlation_nonneg {n k : ℕ} {G : NonlocalGame n k} {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C)
    (x y : Fin n) (a b : Fin k) : 0 ≤ σ.correlation x y a b :=
  σ.state.re_apply_nonneg (ozawaBullet_nonneg ((σ.alice x).nonneg a) ((σ.bob y).nonneg b))

theorem GameStrategy.sum_correlation_eq_one {n k : ℕ} {G : NonlocalGame n k} {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C)
    (x y : Fin n) : ∑ a : Fin k, ∑ b : Fin k, σ.correlation x y a b = 1 := by
  simp only [correlation, ← Complex.re_sum, ← map_sum, sum_ozawaBullet_eq_one,
    Cslib.Quantum.AlgState.map_one, Complex.one_re]

/-- Game operator `𝔊(A, B) := ∑_{x, y} π(x, y) ∑_{a, b} D(x, y, a, b) (A^x_a • B^y_b)`
(`main.tex:532`). -/
@[expose] noncomputable def gameOperator {n k : ℕ} (G : NonlocalGame n k) {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (A B : GameMeasurement G C) : C :=
  ∑ x : Fin n, ∑ y : Fin n, ((G.pi (x, y) : ℂ) •
    ∑ a : Fin k, ∑ b : Fin k,
      if G.D x y a b then ozawaBullet ((A x).effect a) ((B y).effect b) else 0)

theorem gameOperator_eq {n k : ℕ} (G : NonlocalGame n k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (A B : GameMeasurement G C) :
    gameOperator G A B =
      ∑ x : Fin n, ∑ y : Fin n, ((G.pi (x, y) : ℂ) •
        ∑ a : Fin k, ∑ b : Fin k,
          if G.D x y a b then ozawaBullet ((A x).effect a) ((B y).effect b) else 0) := by rfl

theorem gameOperator_nonneg {n k : ℕ} (G : NonlocalGame n k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (A B : GameMeasurement G C) :
    0 ≤ gameOperator G A B := by
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  rw [Complex.coe_smul]
  refine smul_nonneg (G.pi_nonneg (x, y))
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
  split_ifs
  · exact ozawaBullet_nonneg ((A x).nonneg a) ((B y).nonneg b)
  · exact le_rfl

theorem gameOperator_le_one {n k : ℕ} (G : NonlocalGame n k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (A B : GameMeasurement G C) :
    gameOperator G A B ≤ 1 := by
  have h1 : (1 : C) = ∑ x : Fin n, ∑ y : Fin n, (G.pi (x, y) : ℂ) • (1 : C) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_smul, ← Complex.ofReal_sum, G.sum_pi_eq_one,
      Complex.ofReal_one, one_smul]
  rw [h1, gameOperator]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  rw [Complex.coe_smul, Complex.coe_smul]
  refine smul_le_smul_of_nonneg_left ?_ (G.pi_nonneg (x, y))
  rw [← sum_ozawaBullet_eq_one (A x) (B y)]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ozawaBullet_nonneg ((A x).nonneg a) ((B y).nonneg b)

theorem norm_gameOperator_le_one {n k : ℕ} (G : NonlocalGame n k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (A B : GameMeasurement G C) :
    ‖gameOperator G A B‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial C
  · rw [Subsingleton.elim (gameOperator G A B) 0, norm_zero]; exact zero_le_one
  have hnn := gameOperator_nonneg G A B
  have hle1 := gameOperator_le_one G A B
  have hsa : IsSelfAdjoint (gameOperator G A B) := hnn.isSelfAdjoint
  rw [← cfc_id ℝ (gameOperator G A B) hsa]
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  have ht_nn : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht
  have ht_le1 : t ≤ 1 := by
    have hsub_nn : 0 ≤ (1 : C) - gameOperator G A B := sub_nonneg.mpr hle1
    have hmem : 1 - t ∈ spectrum ℝ ((1 : C) - gameOperator G A B) := by
      have hcfc_sub : cfc (fun x : ℝ ↦ 1 - x) (gameOperator G A B) =
          1 - gameOperator G A B := by
        have hfun : (fun x : ℝ ↦ 1 - x) = (fun x : ℝ ↦ (1 : ℝ) + (-1 : ℝ) * x) := by
          ext x; ring
        rw [hfun, cfc_const_add (1 : ℝ) ((-1 : ℝ) * ·) _
            ((continuous_const.mul continuous_id).continuousOn) hsa,
          cfc_const_mul_id (-1 : ℝ) _ hsa, map_one, neg_one_smul, ← sub_eq_add_neg]
      rw [← hcfc_sub, cfc_map_spectrum (fun x : ℝ ↦ 1 - x) _ hsa
        ((continuous_const.sub continuous_id).continuousOn)]
      exact ⟨t, ht, rfl⟩
    linarith [spectrum_nonneg_of_nonneg hsub_nn hmem]
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg ht_nn]
  exact ht_le1

theorem map_gameOperator {n k : ℕ} (G : NonlocalGame n k) {C D : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (φ : C →⋆ₐ[ℂ] D) (A B : GameMeasurement G C) :
    φ (gameOperator G A B) =
      gameOperator G (fun x ↦ mapMeasurement φ (A x)) (fun y ↦ mapMeasurement φ (B y)) := by
  simp only [gameOperator, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · exact map_ozawaBullet φ ((A x).nonneg a) ((B y).nonneg b)
  · exact map_zero φ

/-- Value `val(𝔊, σ) = ∑_{x, y} π(x, y) ∑_{a, b} D(x, y, a, b) p_σ(a, b | x, y)`
(`main.tex:531`). -/
noncomputable def strategyValue {n k : ℕ} (G : NonlocalGame n k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, G.pi (x, y) *
    ∑ a : Fin k, ∑ b : Fin k, if G.D x y a b then σ.correlation x y a b else 0

/-- Identity `val(𝔊, σ) = φ(𝔊(A, B))` (`main.tex:532`). -/
theorem ofReal_strategyValue_eq_state_gameOperator {n k : ℕ} (G : NonlocalGame n k) {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) :
    (strategyValue G σ : ℂ) = σ.state (gameOperator G σ.alice σ.bob) := by
  simp only [strategyValue, gameOperator, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · exact σ.state.ofReal_re_apply
      (ozawaBullet_nonneg ((σ.alice x).nonneg a) ((σ.bob y).nonneg b))
  · simp

theorem strategyValue_eq_re_state_gameOperator {n k : ℕ} (G : NonlocalGame n k) {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) :
    strategyValue G σ = (σ.state (gameOperator G σ.alice σ.bob)).re := by
  have h := congrArg Complex.re (ofReal_strategyValue_eq_state_gameOperator G σ)
  simpa using h

theorem strategyValue_nonneg {n k : ℕ} (G : NonlocalGame n k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) :
    0 ≤ strategyValue G σ := by
  rw [strategyValue_eq_re_state_gameOperator]
  exact σ.state.re_apply_nonneg (gameOperator_nonneg G σ.alice σ.bob)

theorem strategyValue_le_one {n k : ℕ} (G : NonlocalGame n k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) :
    strategyValue G σ ≤ 1 := by
  rw [strategyValue_eq_re_state_gameOperator]
  exact σ.state.re_apply_le_one (gameOperator_le_one G σ.alice σ.bob)

theorem strategyValue_le_norm_gameOperator {n k : ℕ} (G : NonlocalGame n k) {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) :
    strategyValue G σ ≤ ‖gameOperator G σ.alice σ.bob‖ := by
  obtain (_ | _) := subsingleton_or_nontrivial C
  · have h0 : gameOperator G σ.alice σ.bob = 0 := Subsingleton.elim _ _
    rw [strategyValue_eq_re_state_gameOperator, h0, map_zero, Complex.zero_re, norm_zero]
  have hnn := gameOperator_nonneg G σ.alice σ.bob
  have hsa := hnn.isSelfAdjoint
  have hle_norm : gameOperator G σ.alice σ.bob ≤
      (‖gameOperator G σ.alice σ.bob‖ : ℂ) • (1 : C) := by
    rw [Complex.coe_smul, ← sub_nonneg]
    have hcfc_sub : cfc (fun t : ℝ ↦ ‖gameOperator G σ.alice σ.bob‖ - t)
        (gameOperator G σ.alice σ.bob) =
        ‖gameOperator G σ.alice σ.bob‖ • (1 : C) - gameOperator G σ.alice σ.bob := by
      have hfun : (fun t : ℝ ↦ ‖gameOperator G σ.alice σ.bob‖ - t) =
          (fun t : ℝ ↦ ‖gameOperator G σ.alice σ.bob‖ + (-1 : ℝ) * t) := by ext t; ring
      rw [hfun, cfc_const_add _ ((-1 : ℝ) * ·) _
          ((continuous_const.mul continuous_id).continuousOn) hsa,
        cfc_const_mul_id (-1 : ℝ) _ hsa, Algebra.algebraMap_eq_smul_one,
        neg_one_smul, ← sub_eq_add_neg]
    rw [← hcfc_sub]
    refine cfc_nonneg fun t ht ↦ ?_
    have habs : |t| ≤ ‖gameOperator G σ.alice σ.bob‖ := by
      rw [← Real.norm_eq_abs]; exact spectrum.norm_le_norm_of_mem ht
    linarith [(abs_le.mp habs).2]
  rw [strategyValue_eq_re_state_gameOperator]
  have hmono := σ.state.re_apply_mono hle_norm
  rw [map_smul, Cslib.Quantum.AlgState.map_one] at hmono
  simpa using hmono

/-- A `G`-strategy `σ` is **commuting** (`main.tex:528`) if every `A^x_a` commutes with every
`B^y_b`. -/
@[expose] def GameStrategy.IsCommuting {n k : ℕ} {G : NonlocalGame n k} {C : Type*} [Ring C]
    [PartialOrder C] [Algebra ℂ C] (σ : GameStrategy G C) : Prop :=
  ∀ x y a b, Commute ((σ.alice x).effect a) ((σ.bob y).effect b)

/-- A pair `(A, B)` of `G`-measurements is a **`δ`-op-almost commuting pair** (`main.tex:528–529`)
if `∑_{a, b} ‖[A^x_a, B^y_b]‖ < δ` for all `(x, y) ∈ [n] × [n]`. -/
@[expose] def IsDeltaOpAlmostCommutingPair {n k : ℕ} {G : NonlocalGame n k} {C : Type*}
    [CStarAlgebra C] [PartialOrder C] (δ : ℝ)
    (A B : GameMeasurement G C) : Prop :=
  ∀ x y : Fin n,
    (∑ a : Fin k, ∑ b : Fin k,
      ‖(A x).effect a * (B y).effect b - (B y).effect b * (A x).effect a‖) < δ

/-- A `G`-strategy `σ = (A, B, φ)` is **`δ`-op-almost commuting** (`main.tex:528`). -/
@[expose] def GameStrategy.IsDeltaOpAlmostCommuting {n k : ℕ} {G : NonlocalGame n k} {C : Type*}
    [CStarAlgebra C] [PartialOrder C] (δ : ℝ) (σ : GameStrategy G C) : Prop :=
  IsDeltaOpAlmostCommutingPair δ σ.alice σ.bob

/-- Any pair of `G`-measurements whose effects commute is `δ`-op-almost commuting for every
`δ > 0`. -/
theorem isDeltaOpAlmostCommutingPair_of_commute {n k : ℕ} {G : NonlocalGame n k} {C : Type*}
    [CStarAlgebra C] [PartialOrder C] {δ : ℝ} (hδ : 0 < δ) {A B : GameMeasurement G C}
    (hcomm : ∀ x y a b, Commute ((A x).effect a) ((B y).effect b)) :
    IsDeltaOpAlmostCommutingPair δ A B := by
  intro x y
  have h0 : (∑ a : Fin k, ∑ b : Fin k,
      ‖(A x).effect a * (B y).effect b - (B y).effect b * (A x).effect a‖) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [(hcomm x y a b).eq, sub_self, norm_zero]
  rw [h0]
  exact hδ

/-- Every commuting `G`-strategy is `δ`-op-almost commuting for every `δ > 0`. -/
theorem GameStrategy.isDeltaOpAlmostCommuting_of_isCommuting {n k : ℕ} {G : NonlocalGame n k}
    {C : Type*} [CStarAlgebra C] [PartialOrder C] {δ : ℝ} (hδ : 0 < δ) {σ : GameStrategy G C}
    (hσ : σ.IsCommuting) : σ.IsDeltaOpAlmostCommuting δ :=
  isDeltaOpAlmostCommutingPair_of_commute hδ hσ

/-- Every constant-measurement strategy in a unital C\*-algebra is commuting. -/
theorem GameStrategy.isCommuting_const {n k : ℕ} {G : NonlocalGame n k} {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (a₀ b₀ : Fin k)
    (φ : Cslib.Quantum.AlgState C) :
    (⟨fun _ ↦ Cslib.Quantum.Measurement.const a₀,
      fun _ ↦ Cslib.Quantum.Measurement.const b₀, φ⟩ : GameStrategy G C).IsCommuting := by
  intro _ _ a b
  dsimp [Cslib.Quantum.Measurement.const]
  split_ifs <;> simp [Commute, SemiconjBy]

/-- Complex Hilbert space in `Type` (`Type 0`), used to index `B(ℋ)` in `commutingValue` and
`deltaOpCommutingValue` (`main.tex:533–534`). -/
structure HilbertSpace0 where
  /-- Underlying carrier type of the Hilbert space. -/
  carrier : Type
  /-- Normed additive group structure on `carrier`. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- Complex inner product space structure on `carrier`. -/
  [innerProductSpace : InnerProductSpace ℂ carrier]
  /-- Completeness of `carrier`. -/
  [completeSpace : CompleteSpace carrier]

instance HilbertSpace0.instNormedAddCommGroup (ℋ : HilbertSpace0) :
    NormedAddCommGroup ℋ.carrier := ℋ.normedAddCommGroup

instance HilbertSpace0.instInnerProductSpace (ℋ : HilbertSpace0) :
    InnerProductSpace ℂ ℋ.carrier := ℋ.innerProductSpace

instance HilbertSpace0.instCompleteSpace (ℋ : HilbertSpace0) :
    CompleteSpace ℋ.carrier := ℋ.completeSpace

/-- The bounded operator C\*-algebra `B(ℋ) = (ℋ.carrier →L[ℂ] ℋ.carrier)` equipped with its
C\*-algebraic spectral order as a `Cslib.Quantum.CStarAlg`. -/
@[expose] noncomputable def HilbertSpace0.toCStarAlg (ℋ : HilbertSpace0) :
    Cslib.Quantum.CStarAlg :=
  @Cslib.Quantum.CStarAlg.mk (ℋ.carrier →L[ℂ] ℋ.carrier) inferInstance
    (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)

private abbrev HilbertSpace0.asCLM {ℋ : HilbertSpace0}
    (T : ℋ.toCStarAlg.carrier) : ℋ.carrier →L[ℂ] ℋ.carrier := T

/-- Vector state `T ↦ ⟪ξ, T ξ⟫_ℂ` on `B(ℋ)` associated to a unit vector `ξ ∈ ℋ`. -/
noncomputable def hilbertVectorState (ℋ : HilbertSpace0) (ξ : ℋ.carrier) (hξ : ‖ξ‖ = 1) :
    Cslib.Quantum.AlgState ℋ.toCStarAlg.carrier where
  toFun T := ⟪ξ, HilbertSpace0.asCLM T ξ⟫_ℂ
  map_add' T₁ T₂ := by
    have h : HilbertSpace0.asCLM (T₁ + T₂) =
        HilbertSpace0.asCLM T₁ + HilbertSpace0.asCLM T₂ := rfl
    rw [h, add_apply, inner_add_right]
  map_smul' c T := by
    have h : HilbertSpace0.asCLM (c • T) = c • HilbertSpace0.asCLM T := rfl
    rw [h, smul_apply, inner_smul_right]
    simp
  monotone' T₁ T₂ h := by
    rw [← sub_nonneg] at h ⊢
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
    let T₁' := HilbertSpace0.asCLM T₁
    let T₂' := HilbertSpace0.asCLM T₂
    let S' := HilbertSpace0.asCLM S
    have hS' : T₂' - T₁' = star S' * S' := hS
    have hsub : ⟪ξ, T₂' ξ⟫_ℂ - ⟪ξ, T₁' ξ⟫_ℂ = ⟪S' ξ, S' ξ⟫_ℂ := by
      calc
        ⟪ξ, T₂' ξ⟫_ℂ - ⟪ξ, T₁' ξ⟫_ℂ = ⟪ξ, (T₂' - T₁') ξ⟫_ℂ := by
          rw [sub_apply, inner_sub_right]
        _ = ⟪ξ, (star S' * S') ξ⟫_ℂ := by rw [hS']
        _ = ⟪S' ξ, S' ξ⟫_ℂ := by
          change ⟪ξ, ContinuousLinearMap.adjoint S' (S' ξ)⟫_ℂ = _
          rw [ContinuousLinearMap.adjoint_inner_right]
    change 0 ≤ ⟪ξ, T₂' ξ⟫_ℂ - ⟪ξ, T₁' ξ⟫_ℂ
    rw [hsub, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.zero_le_real]
    exact sq_nonneg _
  map_one' := by
    have h : HilbertSpace0.asCLM (1 : ℋ.toCStarAlg.carrier) = 1 := rfl
    rw [h, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
    simp

/-- GNS Hilbert space `φ.toPositiveLinearMap.GNS` of an algebraic state `φ` on a unital
C\*-algebra `C : Type`. -/
@[expose] noncomputable def gnsHilbertSpace {C : Type} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (φ : Cslib.Quantum.AlgState C) : HilbertSpace0 :=
  ⟨φ.toPositiveLinearMap.GNS⟩

/-- GNS `⋆`-representation `C →⋆ₐ[ℂ] B(ℋ_φ)` of an algebraic state `φ`. -/
noncomputable def gnsRep {C : Type} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (φ : Cslib.Quantum.AlgState C) : C →⋆ₐ[ℂ] (gnsHilbertSpace φ).toCStarAlg.carrier :=
  φ.toPositiveLinearMap.gnsStarAlgHom

/-- GNS vector state on `B(ℋ_φ)` recovering `φ` along `gnsRep φ`. -/
noncomputable def gnsVectorAlgState {C : Type} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (φ : Cslib.Quantum.AlgState C) :
    Cslib.Quantum.AlgState (gnsHilbertSpace φ).toCStarAlg.carrier :=
  hilbertVectorState (gnsHilbertSpace φ) φ.toPositiveLinearMap.gnsVector
    (φ.toPositiveLinearMap.norm_gnsVector φ.map_one)

theorem gnsVectorAlgState_gnsRep {C : Type} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (φ : Cslib.Quantum.AlgState C) (a : C) :
    gnsVectorAlgState φ (gnsRep φ a) = φ a := by
  have h : gnsVectorAlgState φ (gnsRep φ a) =
      ⟪φ.toPositiveLinearMap.gnsVector,
        (φ.toPositiveLinearMap.gnsStarAlgHom a) φ.toPositiveLinearMap.gnsVector⟫_ℂ := rfl
  rw [h]
  simp

/-- Push any `G`-strategy `σ` in a unital C\*-algebra `C : Type` to `B(ℋ_{σ.state})` via GNS. -/
noncomputable def gnsPushStrategy {n k : ℕ} {G : NonlocalGame n k} {C : Type} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) :
    GameStrategy G (gnsHilbertSpace σ.state).toCStarAlg.carrier where
  alice x := mapMeasurement (gnsRep σ.state) (σ.alice x)
  bob y := mapMeasurement (gnsRep σ.state) (σ.bob y)
  state := gnsVectorAlgState σ.state

theorem strategyValue_gnsPushStrategy {n k : ℕ} (G : NonlocalGame n k) {C : Type} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (σ : GameStrategy G C) :
    strategyValue G (gnsPushStrategy σ) = strategyValue G σ := by
  rw [strategyValue_eq_re_state_gameOperator, strategyValue_eq_re_state_gameOperator]
  dsimp [gnsPushStrategy]
  rw [← map_gameOperator G (gnsRep σ.state) σ.alice σ.bob, gnsVectorAlgState_gnsRep]

theorem isCommuting_gnsPushStrategy {n k : ℕ} {G : NonlocalGame n k} {C : Type} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {σ : GameStrategy G C} (hσ : σ.IsCommuting) :
    (gnsPushStrategy σ).IsCommuting := by
  intro x y a b
  dsimp [gnsPushStrategy, mapMeasurement]
  exact (hσ x y a b).map (gnsRep σ.state)

theorem isDeltaOpAlmostCommuting_gnsPushStrategy {n k : ℕ} {G : NonlocalGame n k} {C : Type}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] {δ : ℝ} {σ : GameStrategy G C}
    (hσ : σ.IsDeltaOpAlmostCommuting δ) :
    (gnsPushStrategy σ).IsDeltaOpAlmostCommuting δ := by
  intro x y
  refine lt_of_le_of_lt ?_ (hσ x y)
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  dsimp [gnsPushStrategy, mapMeasurement]
  rw [← map_mul, ← map_mul, ← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le (gnsRep σ.state).toNonUnitalStarAlgHom _

/-- **Commuting value** `val^{co}(𝔊)` (`main.tex:533`): supremum of `val(𝔊, σ)` over all complex
Hilbert spaces `ℋ` and commuting `𝔊`-strategies `σ` in `B(ℋ)`. -/
noncomputable def commutingValue {n k : ℕ} (G : NonlocalGame n k) : ℝ :=
  ⨆ (ℋ : HilbertSpace0) (σ : {s : GameStrategy G ℋ.toCStarAlg.carrier // s.IsCommuting}),
    strategyValue G σ.1

/-- **`(δ, op)`-commuting value** `val^{co}_{δ, op}(𝔊)` (`main.tex:534`): supremum of `val(𝔊, σ)`
over all complex Hilbert spaces `ℋ` and `δ`-op-almost commuting `𝔊`-strategies `σ` in `B(ℋ)`. -/
noncomputable def deltaOpCommutingValue {n k : ℕ} (G : NonlocalGame n k) (δ : ℝ) : ℝ :=
  ⨆ (ℋ : HilbertSpace0)
    (σ : {s : GameStrategy G ℋ.toCStarAlg.carrier // s.IsDeltaOpAlmostCommuting δ}),
    strategyValue G σ.1

theorem commutingValue_nonneg {n k : ℕ} (G : NonlocalGame n k) : 0 ≤ commutingValue G := by
  unfold commutingValue
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun σ ↦ strategyValue_nonneg G σ.1

theorem commutingValue_le_one {n k : ℕ} (G : NonlocalGame n k) : commutingValue G ≤ 1 := by
  unfold commutingValue
  exact Real.iSup_le
    (fun _ ↦ Real.iSup_le (fun σ ↦ strategyValue_le_one G σ.1) zero_le_one) zero_le_one

theorem deltaOpCommutingValue_nonneg {n k : ℕ} (G : NonlocalGame n k) (δ : ℝ) :
    0 ≤ deltaOpCommutingValue G δ := by
  unfold deltaOpCommutingValue
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun σ ↦ strategyValue_nonneg G σ.1

theorem deltaOpCommutingValue_le_one {n k : ℕ} (G : NonlocalGame n k) (δ : ℝ) :
    deltaOpCommutingValue G δ ≤ 1 := by
  unfold deltaOpCommutingValue
  exact Real.iSup_le
    (fun _ ↦ Real.iSup_le (fun σ ↦ strategyValue_le_one G σ.1) zero_le_one) zero_le_one

theorem strategyValue_le_commutingValue {n k : ℕ} (G : NonlocalGame n k) (ℋ : HilbertSpace0)
    (σ : GameStrategy G ℋ.toCStarAlg.carrier) (hσ : σ.IsCommuting) :
    strategyValue G σ ≤ commutingValue G := by
  have hb₁ : ∀ ℋ₀ : HilbertSpace0, BddAbove
      (Set.range fun s : {s : GameStrategy G ℋ₀.toCStarAlg.carrier // s.IsCommuting} ↦
        strategyValue G s.1) :=
    fun _ ↦ ⟨1, by rintro _ ⟨s, rfl⟩; exact strategyValue_le_one G s.1⟩
  have hb₂ : BddAbove (Set.range fun ℋ₀ : HilbertSpace0 ↦
      ⨆ s : {s : GameStrategy G ℋ₀.toCStarAlg.carrier // s.IsCommuting},
        strategyValue G s.1) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact Real.iSup_le (fun s ↦ strategyValue_le_one G s.1) zero_le_one⟩
  exact (le_ciSup (hb₁ ℋ) ⟨σ, hσ⟩).trans (le_ciSup hb₂ ℋ)

theorem strategyValue_le_deltaOpCommutingValue {n k : ℕ} (G : NonlocalGame n k) {δ : ℝ}
    (ℋ : HilbertSpace0) (σ : GameStrategy G ℋ.toCStarAlg.carrier)
    (hσ : σ.IsDeltaOpAlmostCommuting δ) :
    strategyValue G σ ≤ deltaOpCommutingValue G δ := by
  have hb₁ : ∀ ℋ₀ : HilbertSpace0, BddAbove
      (Set.range fun s :
        {s : GameStrategy G ℋ₀.toCStarAlg.carrier // s.IsDeltaOpAlmostCommuting δ} ↦
        strategyValue G s.1) :=
    fun _ ↦ ⟨1, by rintro _ ⟨s, rfl⟩; exact strategyValue_le_one G s.1⟩
  have hb₂ : BddAbove (Set.range fun ℋ₀ : HilbertSpace0 ↦
      ⨆ s : {s : GameStrategy G ℋ₀.toCStarAlg.carrier // s.IsDeltaOpAlmostCommuting δ},
        strategyValue G s.1) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact Real.iSup_le (fun s ↦ strategyValue_le_one G s.1) zero_le_one⟩
  exact (le_ciSup (hb₁ ℋ) ⟨σ, hσ⟩).trans (le_ciSup hb₂ ℋ)

/-- By the GNS construction, the Hilbert-space commuting value `val^{co}(𝔊)` coincides with
`Cslib.PCP.TwoProverGame.commutingValue` of `G.toTwoProverGame`. -/
theorem commutingValue_eq_twoProverGame_commutingValue {n k : ℕ} (G : NonlocalGame n k) :
    commutingValue G = G.toTwoProverGame.commutingValue := by
  classical
  apply le_antisymm
  · unfold commutingValue
    refine Real.iSup_le (fun ℋ ↦ Real.iSup_le (fun s ↦ ?_)
      G.toTwoProverGame.commutingValue_nonneg) G.toTwoProverGame.commutingValue_nonneg
    rcases s with ⟨σ, hσ⟩
    let S : Cslib.PCP.CommutingStrategy (Fin n) (Fin n) (Fin k) (Fin k) ℋ.toCStarAlg.carrier :=
      { state := σ.state
        alice := σ.alice
        bob := σ.bob
        commute := hσ }
    have heq : strategyValue G σ = G.toTwoProverGame.commutingWinProb S := by
      rw [G.toTwoProverGame.commutingWinProb_eq_sum S]
      dsimp [strategyValue]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [G.toTwoProverGame_questions_toReal]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hprob : σ.correlation x y a b = S.prob x y a b := by
        dsimp [GameStrategy.correlation, Cslib.PCP.CommutingStrategy.prob, S]
        rw [ozawaBullet_eq_mul_of_commute ((σ.alice x).nonneg a) ((σ.bob y).nonneg b) (hσ x y a b)]
      by_cases hD : G.D x y a b = true <;> simp [NonlocalGame.toTwoProverGame, hD, hprob]
    rw [heq]
    exact G.toTwoProverGame.commutingWinProb_le_commutingValue S
  · refine G.toTwoProverGame.commutingValue_le (commutingValue_nonneg G) fun 𝒜 _ _ _ S ↦ ?_
    let σ : GameStrategy G 𝒜 := ⟨S.alice, S.bob, S.state⟩
    have hσ : σ.IsCommuting := S.commute
    have heq : G.toTwoProverGame.commutingWinProb S = strategyValue G σ := by
      rw [G.toTwoProverGame.commutingWinProb_eq_sum S]
      dsimp [strategyValue]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [G.toTwoProverGame_questions_toReal]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hprob : S.prob x y a b = σ.correlation x y a b := by
        dsimp [GameStrategy.correlation, Cslib.PCP.CommutingStrategy.prob, σ]
        rw [ozawaBullet_eq_mul_of_commute ((S.alice x).nonneg a) ((S.bob y).nonneg b)
          (S.commute x y a b)]
      by_cases hD : G.D x y a b = true <;> simp [NonlocalGame.toTwoProverGame, hD, hprob]
    rw [heq, ← strategyValue_gnsPushStrategy G σ]
    exact strategyValue_le_commutingValue G (gnsHilbertSpace σ.state) (gnsPushStrategy σ)
      (isCommuting_gnsPushStrategy hσ)

theorem commutingValue_le_deltaOpCommutingValue {n k : ℕ} (G : NonlocalGame n k) {δ : ℝ}
    (hδ : 0 < δ) : commutingValue G ≤ deltaOpCommutingValue G δ := by
  unfold commutingValue
  refine Real.iSup_le (fun ℋ ↦ Real.iSup_le (fun s ↦ ?_)
    (deltaOpCommutingValue_nonneg G δ)) (deltaOpCommutingValue_nonneg G δ)
  rcases s with ⟨σ, hσ⟩
  have hδσ : σ.IsDeltaOpAlmostCommuting δ := by
    intro x y
    have h0 : (∑ a : Fin k, ∑ b : Fin k,
        ‖(σ.alice x).effect a * (σ.bob y).effect b -
          (σ.bob y).effect b * (σ.alice x).effect a‖) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rw [(hσ x y a b).eq, sub_self, norm_zero]
    rw [h0]; exact hδ
  exact strategyValue_le_deltaOpCommutingValue G ℋ σ hδσ

/-- If `0 ≤ c` and `c < deltaOpCommutingValue G δ`, some `δ`-op-almost commuting `B(ℋ)` strategy
achieves value strictly exceeding `c`. -/
theorem exists_hilbert_deltaOp_strategy_gt {n k : ℕ} (G : NonlocalGame n k) {δ c : ℝ}
    (hc0 : 0 ≤ c) (hlt : c < deltaOpCommutingValue G δ) :
    ∃ (ℋ : HilbertSpace0) (σ : GameStrategy G ℋ.toCStarAlg.carrier),
      σ.IsDeltaOpAlmostCommuting δ ∧ c < strategyValue G σ := by
  by_contra hno
  push Not at hno
  have hle : deltaOpCommutingValue G δ ≤ c := by
    unfold deltaOpCommutingValue
    exact Real.iSup_le (fun ℋ ↦ Real.iSup_le (fun s ↦ hno ℋ s.1 s.2) hc0) hc0
  linarith

/-- Soundness bound (`main.tex:577`): in any nontrivial unital C\*-algebra `C₀ : Type`, every
`δ`-op-almost commuting pair `(A, B)` of `G`-measurements satisfies
`‖𝔊(A, B)‖ ≤ val^{co}_{δ, op}(𝔊)`. -/
theorem norm_gameOperator_le_deltaOpCommutingValue {n k : ℕ} (G : NonlocalGame n k) {C₀ : Type}
    [CStarAlgebra C₀] [PartialOrder C₀] [StarOrderedRing C₀] [Nontrivial C₀] {δ : ℝ}
    {A B : GameMeasurement G C₀} (hAB : IsDeltaOpAlmostCommutingPair δ A B) :
    ‖gameOperator G A B‖ ≤ deltaOpCommutingValue G δ := by
  obtain ⟨ω, hω1, -, hω_eq⟩ :=
    TauCeti.CStarAlgebra.exists_positiveContinuousLinearMap_apply_eq_norm
      (gameOperator_nonneg G A B)
  let φ : Cslib.Quantum.AlgState C₀ :=
    { toPositiveLinearMap := ω.toPositiveLinearMap
      map_one' := hω1 }
  let σ : GameStrategy G C₀ := ⟨A, B, φ⟩
  have hval : strategyValue G σ = ‖gameOperator G A B‖ := by
    rw [strategyValue_eq_re_state_gameOperator]
    change (ω (gameOperator G A B)).re = _
    rw [hω_eq, Complex.ofReal_re]
  rw [← hval, ← strategyValue_gnsPushStrategy G σ]
  exact strategyValue_le_deltaOpCommutingValue G (gnsHilbertSpace φ) (gnsPushStrategy σ)
    (isDeltaOpAlmostCommuting_gnsPushStrategy hAB)

end NonlocalGamesAndStrategies

end Papers.arxiv_2303_02301
