module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.GameSimEngine

import Mathlib.Computability.Primrec.List

/-!
# Primitive Recursiveness of the Parallel Simulation Enumerators

This module proves that the unified parallel game simulation engine defined in
`Papers.arxiv_2307_04530.GameSimEngine` is primitive recursive, culminating in
`primrec_simEmitU` and `primrec_simEmitV`.

## Main declarations

* `SimRegime.primrec_sOf`, `SimRegime.primrec_fOf`, `SimRegime.primrec_nAt`,
  `SimRegime.primrec_cAt`: primitive recursiveness of regime parameter maps.
* `primrec_simEmitU`, `primrec_simEmitV`: primitive recursiveness of the emitted graph enumerators
  for machines `U` and `V`.

## Source correspondence

* Section 3 (`main-eng.tex`, lines 358–405, 558–593, 685–695): computability of the enumerating
  algorithm running all sparse-pair staircase games in parallel.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

namespace SimRegime

/-- `reg.sOf` is primitive recursive. -/
theorem primrec_sOf (reg : SimRegime) : Primrec reg.sOf := by
  cases reg <;>
    exact (Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const _))
      (Primrec.const 3)).of_eq fun _ ↦ by rw [sOf_def]; rfl

/-- `reg.fOf` is primitive recursive. -/
theorem primrec_fOf (reg : SimRegime) : Primrec reg.fOf := by
  cases reg
  · exact primrec_pow2.of_eq fun _ ↦ by rw [fOf_def]
  · exact primrec_pow2.of_eq fun _ ↦ by rw [fOf_def]
  · exact (primrec_pow2.comp Primrec.succ).of_eq fun _ ↦ by rw [fOf_def]
  · exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 2) primrec_pow2).of_eq fun _ ↦ by rw [fOf_def]; rfl

/-- `reg.nAt` is primitive recursive. -/
theorem primrec_nAt (reg : SimRegime) : Primrec reg.nAt :=
  (primrec_sparseFirst reg.d reg.mod3).of_eq fun _ ↦ by rw [nAt_def]

/-- `reg.cAt` is primitive recursive. -/
theorem primrec_cAt (reg : SimRegime) : Primrec reg.cAt := by
  cases reg
  · exact primrec_sparseOffset.of_eq fun _ ↦ by rw [cAt_def]
  · exact primrec_sparseOffset.of_eq fun _ ↦ by rw [cAt_def]
  · exact (Primrec.succ.comp primrec_sparseOffset).of_eq fun _ ↦ by rw [cAt_def]
  · exact primrec_sparseOffset.of_eq fun _ ↦ by rw [cAt_def]

end SimRegime

/-! ## `SimGameData` Projections and Record Builders -/

private theorem primrec_gd_tuple :
    Primrec (simGameDataEquiv : SimGameData → SimGameDataTuple) :=
  @Primrec.of_equiv SimGameDataTuple _ SimGameData simGameDataEquiv

private theorem primrec_gd_pack :
    Primrec (simGameDataEquiv.symm : SimGameDataTuple → SimGameData) :=
  @Primrec.of_equiv_symm SimGameDataTuple _ SimGameData simGameDataEquiv

private theorem primrec_gd_n : Primrec (fun g : SimGameData ↦ g.n) :=
  (Primrec.fst.comp (Primrec.fst.comp primrec_gd_tuple)).of_eq fun _ ↦ by simp

private theorem primrec_gd_c : Primrec (fun g : SimGameData ↦ g.c) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp primrec_gd_tuple))).of_eq fun _ ↦ by simp

private theorem primrec_gd_s : Primrec (fun g : SimGameData ↦ g.s) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp primrec_gd_tuple))).of_eq fun _ ↦ by simp

private theorem primrec_gd_xPos : Primrec (fun g : SimGameData ↦ g.xPos) :=
  (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp primrec_gd_tuple))).of_eq fun _ ↦ by simp

private theorem primrec_gd_yPos : Primrec (fun g : SimGameData ↦ g.yPos) :=
  (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp primrec_gd_tuple))).of_eq fun _ ↦ by simp

private theorem primrec_gd_xWords : Primrec (fun g : SimGameData ↦ g.xWords) :=
  (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gd_tuple)))).of_eq fun _ ↦ by simp

private theorem primrec_gd_yWords : Primrec (fun g : SimGameData ↦ g.yWords) :=
  (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gd_tuple)))).of_eq fun _ ↦ by simp

private theorem primrec_gd_xCWIdx : Primrec (fun g : SimGameData ↦ g.xCWIdx) :=
  (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gd_tuple))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_yCWIdx : Primrec (fun g : SimGameData ↦ g.yCWIdx) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gd_tuple)))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_xEmitIdx : Primrec (fun g : SimGameData ↦ g.xEmitIdx) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp primrec_gd_tuple))))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_yEmitIdx : Primrec (fun g : SimGameData ↦ g.yEmitIdx) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp primrec_gd_tuple))))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_redProgs : Primrec (fun g : SimGameData ↦ g.redProgs) :=
  (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gd_tuple)))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_redCells : Primrec (fun g : SimGameData ↦ g.redCells) :=
  (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gd_tuple)))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_anchor : Primrec (fun g : SimGameData ↦ g.anchor) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gd_tuple)))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_curJ : Primrec (fun g : SimGameData ↦ g.curJ) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp primrec_gd_tuple))))))).of_eq fun _ ↦ by simp

private theorem primrec_gd_usedX : Primrec (fun g : SimGameData ↦ g.usedX) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gd_tuple)))))))).of_eq
    fun _ ↦ by simp

private theorem primrec_gd_usedY : Primrec (fun g : SimGameData ↦ g.usedY) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gd_tuple)))))))).of_eq
    fun _ ↦ by simp

private theorem primrec_mk_gd {α : Type*} [Primcodable α]
    {fn fc fs fxPos fyPos : α → ℕ} {fxW fyW : α → List (List Bool)}
    {fxCW fyCW fxEm fyEm : α → ℕ} {frP : α → List (List Bool)} {frC : α → List (ℕ × ℕ)}
    {fanc : α → Option (ℕ × ℕ)} {fcurJ fusedX fusedY : α → ℕ}
    (hn : Primrec fn) (hc : Primrec fc) (hs : Primrec fs)
    (hxPos : Primrec fxPos) (hyPos : Primrec fyPos)
    (hxW : Primrec fxW) (hyW : Primrec fyW)
    (hxCW : Primrec fxCW) (hyCW : Primrec fyCW)
    (hxEm : Primrec fxEm) (hyEm : Primrec fyEm)
    (hrP : Primrec frP) (hrC : Primrec frC)
    (hanc : Primrec fanc) (hcurJ : Primrec fcurJ) (husedX : Primrec fusedX)
    (husedY : Primrec fusedY) :
    Primrec fun a ↦
      ({ n := fn a, c := fc a, s := fs a, xPos := fxPos a, yPos := fyPos a,
         xWords := fxW a, yWords := fyW a, xCWIdx := fxCW a, yCWIdx := fyCW a,
         xEmitIdx := fxEm a, yEmitIdx := fyEm a, redProgs := frP a, redCells := frC a,
         anchor := fanc a, curJ := fcurJ a, usedX := fusedX a, usedY := fusedY a } :
        SimGameData) :=
  (primrec_gd_pack.comp
    (Primrec.pair (Primrec.pair hn (Primrec.pair hc hs))
      (Primrec.pair (Primrec.pair hxPos hyPos)
        (Primrec.pair (Primrec.pair hxW hyW)
          (Primrec.pair (Primrec.pair hxCW (Primrec.pair hyCW (Primrec.pair hxEm hyEm)))
            (Primrec.pair (Primrec.pair hrP hrC)
              (Primrec.pair hanc (Primrec.pair hcurJ (Primrec.pair husedX husedY))))))))).of_eq
    fun _ ↦ by simp

private theorem primrec_gd_incYCWIdx :
    Primrec fun g : SimGameData ↦ { g with yCWIdx := g.yCWIdx + 1 } :=
  (primrec_mk_gd primrec_gd_n primrec_gd_c primrec_gd_s primrec_gd_xPos primrec_gd_yPos
    primrec_gd_xWords primrec_gd_yWords primrec_gd_xCWIdx (Primrec.succ.comp primrec_gd_yCWIdx)
    primrec_gd_xEmitIdx primrec_gd_yEmitIdx primrec_gd_redProgs primrec_gd_redCells
    primrec_gd_anchor primrec_gd_curJ primrec_gd_usedX primrec_gd_usedY).of_eq fun _ ↦ rfl

private theorem primrec_gd_incXCWIdx :
    Primrec fun g : SimGameData ↦ { g with xCWIdx := g.xCWIdx + 1 } :=
  (primrec_mk_gd primrec_gd_n primrec_gd_c primrec_gd_s primrec_gd_xPos primrec_gd_yPos
    primrec_gd_xWords primrec_gd_yWords (Primrec.succ.comp primrec_gd_xCWIdx) primrec_gd_yCWIdx
    primrec_gd_xEmitIdx primrec_gd_yEmitIdx primrec_gd_redProgs primrec_gd_redCells
    primrec_gd_anchor primrec_gd_curJ primrec_gd_usedX primrec_gd_usedY).of_eq fun _ ↦ rfl

private theorem primrec_gd_incYEmitIdx :
    Primrec fun g : SimGameData ↦ { g with yEmitIdx := g.yEmitIdx + 1 } :=
  (primrec_mk_gd primrec_gd_n primrec_gd_c primrec_gd_s primrec_gd_xPos primrec_gd_yPos
    primrec_gd_xWords primrec_gd_yWords primrec_gd_xCWIdx primrec_gd_yCWIdx
    primrec_gd_xEmitIdx (Primrec.succ.comp primrec_gd_yEmitIdx) primrec_gd_redProgs
    primrec_gd_redCells primrec_gd_anchor primrec_gd_curJ primrec_gd_usedX
    primrec_gd_usedY).of_eq fun _ ↦ rfl

private theorem primrec_gd_incXEmitIdx :
    Primrec fun g : SimGameData ↦ { g with xEmitIdx := g.xEmitIdx + 1 } :=
  (primrec_mk_gd primrec_gd_n primrec_gd_c primrec_gd_s primrec_gd_xPos primrec_gd_yPos
    primrec_gd_xWords primrec_gd_yWords primrec_gd_xCWIdx primrec_gd_yCWIdx
    (Primrec.succ.comp primrec_gd_xEmitIdx) primrec_gd_yEmitIdx primrec_gd_redProgs
    primrec_gd_redCells primrec_gd_anchor primrec_gd_curJ primrec_gd_usedX
    primrec_gd_usedY).of_eq fun _ ↦ rfl

private theorem primrec_gd_incXPos :
    Primrec fun g : SimGameData ↦ { g with xPos := g.xPos + 1 } :=
  (primrec_mk_gd primrec_gd_n primrec_gd_c primrec_gd_s (Primrec.succ.comp primrec_gd_xPos)
    primrec_gd_yPos primrec_gd_xWords primrec_gd_yWords primrec_gd_xCWIdx primrec_gd_yCWIdx
    primrec_gd_xEmitIdx primrec_gd_yEmitIdx primrec_gd_redProgs primrec_gd_redCells
    primrec_gd_anchor primrec_gd_curJ primrec_gd_usedX primrec_gd_usedY).of_eq fun _ ↦ rfl

private theorem primrec_gd_incYPos :
    Primrec fun g : SimGameData ↦ { g with yPos := g.yPos + 1 } :=
  (primrec_mk_gd primrec_gd_n primrec_gd_c primrec_gd_s primrec_gd_xPos
    (Primrec.succ.comp primrec_gd_yPos) primrec_gd_xWords primrec_gd_yWords primrec_gd_xCWIdx
    primrec_gd_yCWIdx primrec_gd_xEmitIdx primrec_gd_yEmitIdx primrec_gd_redProgs
    primrec_gd_redCells primrec_gd_anchor primrec_gd_curJ primrec_gd_usedX
    primrec_gd_usedY).of_eq fun _ ↦ rfl

private theorem primrec_gd_updXY {α : Type*} [Primcodable α] {fg : α → SimGameData}
    {fxPos fyPos : α → ℕ} {fxW fyW : α → List (List Bool)} {fusedX fusedY : α → ℕ}
    (hg : Primrec fg) (hxPos : Primrec fxPos) (hyPos : Primrec fyPos)
    (hxW : Primrec fxW) (hyW : Primrec fyW)
    (husedX : Primrec fusedX) (husedY : Primrec fusedY) :
    Primrec fun a ↦
      { fg a with
        xPos := fxPos a, yPos := fyPos a,
        xWords := fxW a, yWords := fyW a,
        usedX := fusedX a, usedY := fusedY a } :=
  (primrec_mk_gd (primrec_gd_n.comp hg) (primrec_gd_c.comp hg) (primrec_gd_s.comp hg)
    hxPos hyPos hxW hyW (primrec_gd_xCWIdx.comp hg) (primrec_gd_yCWIdx.comp hg)
    (primrec_gd_xEmitIdx.comp hg) (primrec_gd_yEmitIdx.comp hg) (primrec_gd_redProgs.comp hg)
    (primrec_gd_redCells.comp hg) (primrec_gd_anchor.comp hg) (primrec_gd_curJ.comp hg)
    husedX husedY).of_eq fun _ ↦ rfl

private theorem primrec_gd_updRed {α : Type*} [Primcodable α] {fg : α → SimGameData}
    {frP : α → List (List Bool)} {frC : α → List (ℕ × ℕ)}
    {fanc : α → Option (ℕ × ℕ)} {fcurJ : α → ℕ}
    (hg : Primrec fg) (hrP : Primrec frP) (hrC : Primrec frC)
    (hanc : Primrec fanc) (hcurJ : Primrec fcurJ) :
    Primrec fun a ↦
      { fg a with
        redProgs := frP a, redCells := frC a, anchor := fanc a, curJ := fcurJ a } :=
  (primrec_mk_gd (primrec_gd_n.comp hg) (primrec_gd_c.comp hg) (primrec_gd_s.comp hg)
    (primrec_gd_xPos.comp hg) (primrec_gd_yPos.comp hg) (primrec_gd_xWords.comp hg)
    (primrec_gd_yWords.comp hg) (primrec_gd_xCWIdx.comp hg) (primrec_gd_yCWIdx.comp hg)
    (primrec_gd_xEmitIdx.comp hg) (primrec_gd_yEmitIdx.comp hg)
    hrP hrC hanc hcurJ (primrec_gd_usedX.comp hg) (primrec_gd_usedY.comp hg)).of_eq fun _ ↦ rfl

private theorem primrec_initSimGameData (reg : SimRegime) : Primrec (initSimGameData reg) := by
  refine (primrec_mk_gd reg.primrec_nAt reg.primrec_cAt (reg.primrec_sOf.comp reg.primrec_nAt)
    (Primrec.const 0) (Primrec.const 0) (Primrec.const []) (Primrec.const [])
    (Primrec.const 0) (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)
    (Primrec.const []) (Primrec.const []) (Primrec.const none) (Primrec.const 0)
    (Primrec.const 0) (Primrec.const 0)).of_eq fun k ↦ ?_
  rw [initSimGameData_def]

private theorem primrec_isTransp (reg : SimRegime) : Primrec reg.isTransp := by
  cases reg
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.isTransp_def]
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.isTransp_def]
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.isTransp_def]
  · exact (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.of_eq fun _ ↦ by
      rw [SimRegime.isTransp_def]; rfl

private theorem primrec_useDiag (reg : SimRegime) : Primrec reg.useDiag := by
  cases reg
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.useDiag_def]
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.useDiag_def]
  · exact (Primrec.const true).of_eq fun _ ↦ by rw [SimRegime.useDiag_def]
  · exact (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.of_eq fun _ ↦ by
      rw [SimRegime.useDiag_def]; rfl

private theorem primrec_xIsH (reg : SimRegime) : Primrec reg.xIsH := by
  cases reg
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.xIsH_def]
  · exact (Primrec.const true).of_eq fun _ ↦ by rw [SimRegime.xIsH_def]
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.xIsH_def]
  · exact (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).decide.of_eq fun _ ↦ by
      rw [SimRegime.xIsH_def]; rfl

private theorem primrec_yIsH (reg : SimRegime) : Primrec reg.yIsH := by
  cases reg
  · exact (Primrec.const false).of_eq fun _ ↦ by rw [SimRegime.yIsH_def]
  · exact (Primrec.const true).of_eq fun _ ↦ by rw [SimRegime.yIsH_def]
  · exact (Primrec.const true).of_eq fun _ ↦ by rw [SimRegime.yIsH_def]
  · exact (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.of_eq fun _ ↦ by
      rw [SimRegime.yIsH_def]; rfl

private theorem primrecPred_bool {α : Type*} [Primcodable α] {f : α → Bool} (hf : Primrec f) :
    PrimrecPred (fun a ↦ f a = true) :=
  Primrec.eq.comp hf (Primrec.const true)

/-! ## Atomic Step Primitive Recursiveness -/

private theorem primrec_oneStepBobMove :
    Primrec fun q : List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ ↦
      oneStepBobMove q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  let Q := List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ
  have hmem : PrimrecRel (fun (c : ℕ × ℕ) (l : List (ℕ × ℕ)) ↦ c ∈ l) :=
    (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × ℕ))).swap.of_eq (fun _ _ ↦ by simp)
  have hbranch : Primrec₂ (fun (q : Q) (anc : ℕ × ℕ) ↦
      let yTarget := anc.2 + (q.2.2.2.2.1 - anc.1) / q.2.2.1 + q.2.2.2.1
      if q.2.2.2.2.2 < yTarget then some true
      else if yTarget < q.2.2.2.2.2 then some false
      else if (q.2.2.2.2.1, q.2.2.2.2.2) ∈ q.1 then some false
      else (none : Option Bool)) := by
    let P := Q × (ℕ × ℕ)
    have hx : Primrec (fun p : P ↦ p.1.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))
    have hy : Primrec (fun p : P ↦ p.1.2.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))
    have hf : Primrec (fun p : P ↦ p.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hj : Primrec (fun p : P ↦ p.1.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hax : Primrec (fun p : P ↦ p.2.1) := Primrec.fst.comp Primrec.snd
    have hay : Primrec (fun p : P ↦ p.2.2) := Primrec.snd.comp Primrec.snd
    have hyT : Primrec (fun p : P ↦
        p.2.2 + (p.1.2.2.2.2.1 - p.2.1) / p.1.2.2.1 + p.1.2.2.2.1) :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp hay (Primrec.nat_div.comp (Primrec.nat_sub.comp hx hax) hf)) hj
    have hreds : Primrec (fun p : P ↦ p.1.1) := Primrec.fst.comp Primrec.fst
    exact (Primrec.ite (Primrec.nat_lt.comp hy hyT) (Primrec.const (some true))
      (Primrec.ite (Primrec.nat_lt.comp hyT hy) (Primrec.const (some false))
        (Primrec.ite (hmem.comp (Primrec.pair hx hy) hreds)
          (Primrec.const (some false)) (Primrec.const none)))).to₂
  refine (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const none) hbranch).of_eq
    fun q ↦ ?_
  rw [oneStepBobMove_def]
  rcases q.2.1 with _ | anc <;> rfl

private theorem primrec_freshWord : Primrec₂ freshWord := by
  have hpred : Primrec₂ (fun (q : ℕ × List (List Bool)) (w : List Bool) ↦ !decide (w ∈ q.2)) :=
    (Primrec.not.comp (primrec_list_decide_mem Primrec.snd
      (Primrec.snd.comp Primrec.fst))).to₂
  refine (Primrec.option_getD.comp
    (primrec_list_find? (primrec_wordsOfLength.comp Primrec.fst) hpred)
    (primrec_natAsString.comp Primrec.fst)).of_eq fun ⟨len, used⟩ ↦ ?_
  rw [freshWord_def]

private theorem primrec_redInputs (reg : SimRegime) : Primrec₂ (redInputs reg) := by
  have hFalse : Primrec₂ (fun (n c : ℕ) ↦
      (List.range (2 ^ (n + c))).map fun i ↦ encodeObj i (n + c)) := by
    have hr : Primrec (fun q : ℕ × ℕ ↦ List.range (2 ^ (q.1 + q.2))) :=
      Primrec.list_range.comp (primrec_pow2.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd))
    have hm : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ encodeObj p.2 (p.1.1 + p.1.2)) :=
      primrec_encodeObj.comp Primrec.snd
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_map hr hm.to₂
  have hTrue : Primrec₂ (fun (n c : ℕ) ↦
      (wordsOfLength (n + c)).map fun w ↦ encodeObj w (n + c)) := by
    have hw : Primrec (fun q : ℕ × ℕ ↦ wordsOfLength (q.1 + q.2)) :=
      primrec_wordsOfLength.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
    have hm : Primrec (fun p : (ℕ × ℕ) × List Bool ↦ encodeObj p.2 (p.1.1 + p.1.2)) :=
      primrec_encodeObj.comp Primrec.snd
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_map hw hm.to₂
  cases h : reg.condIsH
  · refine hFalse.of_eq fun n c ↦ ?_
    rw [redInputs_def, h]
    rfl
  · refine hTrue.of_eq fun n c ↦ ?_
    rw [redInputs_def, h]
    rfl

private lemma idxOf_eq_decidableEq {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List α) (a : α) : @List.idxOf α instBEqOfDecidableEq a l = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.idxOf_cons, ih]
    by_cases h : x = a
    · subst h; simp
    · simp [h, beq_false_of_ne h]

private theorem primrec_redCellOf_target_true :
    Primrec fun q : ℕ × List Bool ↦
      match decodeObj (List Bool) q.2 with
      | none => none
      | some (w, m) =>
        if decide (m = q.1) && decide (w ∈ wordsOfLength q.1) then
          some ((wordsOfLength q.1).idxOf w)
        else none := by
  let Q := ℕ × List Bool
  let P := Q × (List Bool × ℕ)
  have hb : Primrec (fun p : P ↦
      decide (p.2.2 = p.1.1) && decide (p.2.1 ∈ wordsOfLength p.1.1)) :=
    Primrec.and.comp
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide)
      (primrec_list_decide_mem (Primrec.fst.comp Primrec.snd)
        (primrec_wordsOfLength.comp (Primrec.fst.comp Primrec.fst)))
  have hidx : Primrec (fun p : P ↦
      @List.idxOf (List Bool) instBEqOfDecidableEq p.2.1 (wordsOfLength p.1.1)) :=
    primrec_list_idxOf.comp (primrec_wordsOfLength.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  have hbranch :=
    (Primrec.ite (primrecPred_bool hb) (Primrec.option_some.comp hidx) (Primrec.const none)).to₂
  refine (Primrec.option_casesOn ((primrec_decodeObj (List Bool)).comp Primrec.snd)
    (Primrec.const none) hbranch).of_eq fun q ↦ ?_
  rcases decodeObj (List Bool) q.2 with _ | ⟨w, m⟩
  · rfl
  · simp [idxOf_eq_decidableEq]

private theorem primrec_redCellOf_target_false :
    Primrec fun q : ℕ × List Bool ↦
      match decodeObj ℕ q.2 with
      | none => none
      | some (v, m) => if decide (m = q.1) then some v else none := by
  let Q := ℕ × List Bool
  have hbranch : Primrec₂ (fun (q : Q) (vm : ℕ × ℕ) ↦
      if vm.2 = q.1 then some vm.1 else (none : Option ℕ)) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)).to₂
  refine (Primrec.option_casesOn ((primrec_decodeObj ℕ).comp Primrec.snd)
    (Primrec.const none) hbranch).of_eq fun q ↦ ?_
  rcases decodeObj ℕ q.2 with _ | ⟨v, m⟩ <;> simp

private theorem primrec_redCellOf (reg : SimRegime) :
    Primrec fun q : ℕ × ℕ × ℕ × List Bool ↦ redCellOf reg q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := ℕ × ℕ × ℕ × List Bool
  have hn : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hc : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hcIdx : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hout : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have htarg : Primrec fun q : Q ↦
      if reg.targetIsH then
        match decodeObj (List Bool) q.2.2.2 with
        | none => none
        | some (w, m) =>
          if decide (m = q.1) && decide (w ∈ wordsOfLength q.1) then
            some ((wordsOfLength q.1).idxOf w)
          else none
      else
        match decodeObj ℕ q.2.2.2 with
        | none => none
        | some (v, m) => if decide (m = q.1) then some v else none := by
    cases reg.targetIsH
    · exact (primrec_redCellOf_target_false.comp (Primrec.pair hn hout)).of_eq fun _ ↦ rfl
    · exact (primrec_redCellOf_target_true.comp (Primrec.pair hn hout)).of_eq fun _ ↦ rfl
  have hmap : Primrec₂ (fun (q : Q) (tIdx : ℕ) ↦
      if reg.isTransp q.2.1 = true then (tIdx, q.2.2.1) else (q.2.2.1, tIdx)) :=
    (Primrec.ite (primrecPred_bool ((primrec_isTransp reg).comp (hc.comp Primrec.fst)))
      (Primrec.pair Primrec.snd (hcIdx.comp Primrec.fst))
      (Primrec.pair (hcIdx.comp Primrec.fst) Primrec.snd)).to₂
  refine (Primrec.option_map htarg hmap).of_eq fun q ↦ ?_
  rw [redCellOf_def]
  cases reg.targetIsH
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases decodeObj ℕ q.2.2.2 with _ | ⟨v, m⟩
    · rfl
    · cases decide (m = q.1) <;> simp
  · simp only [↓reduceIte]
    rcases decodeObj (List Bool) q.2.2.2 with _ | ⟨w, m⟩
    · rfl
    · cases decide (m = q.1) && decide (w ∈ wordsOfLength q.1) <;> simp

private theorem primrec_collectReds (reg : SimRegime) (cT : Nat.Partrec.Code) :
    Primrec fun q : ℕ × ℕ × ℕ × List Bool ↦ collectReds reg cT q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := ℕ × ℕ × ℕ × List Bool
  have hn : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hc : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hinps : Primrec fun q : Q ↦ redInputs reg q.1 q.2.1 :=
    (primrec_redInputs reg).comp hn hc
  have hrange : Primrec fun q : Q ↦ List.range (redInputs reg q.1 q.2.1).length :=
    Primrec.list_range.comp (Primrec.list_length.comp hinps)
  have hinp : Primrec fun p : Q × ℕ ↦ (redInputs reg p.1.1 p.1.2.1).getD p.2 [] :=
    primrec_list_getD.comp
      (Primrec.pair (hinps.comp Primrec.fst) (Primrec.pair Primrec.snd (Primrec.const [])))
  have hev : Primrec fun p : Q × ℕ ↦
      evalPlainStep cT p.1.2.2.2 ((redInputs reg p.1.1 p.1.2.1).getD p.2 []) p.1.2.2.1 :=
    (primrec_evalPlainStep_code cT).comp
      (Primrec.pair (Primrec.pair (hq.comp Primrec.fst) hinp) (ht.comp Primrec.fst))
  have hbind : Primrec fun r : (Q × ℕ) × List Bool ↦
      redCellOf reg r.1.1.1 r.1.1.2.1 r.1.2 r.2 :=
    (primrec_redCellOf reg).comp
      (Primrec.pair (hn.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (hc.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  refine (Primrec.listFilterMap hrange (Primrec.option_bind hev hbind.to₂).to₂).of_eq fun q ↦ ?_
  rw [collectReds_def]

private theorem primrec_addYWord (reg : SimRegime) : Primrec₂ (addYWord reg) := by
  let Q := SimGameData × List Bool
  have hg : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hw : Primrec (fun q : Q ↦ q.2) := Primrec.snd
  have hxW := primrec_gd_xWords.comp hg
  have hyW := primrec_gd_yWords.comp hg
  have hxPos := primrec_gd_xPos.comp hg
  have hyPos := primrec_gd_yPos.comp hg
  have husedX := primrec_gd_usedX.comp hg
  have husedY := primrec_gd_usedY.comp hg
  have hmemX : PrimrecPred fun q : Q ↦ q.2 ∈ q.1.xWords :=
    (primrecPred_bool (primrec_list_decide_mem hw hxW)).of_eq fun _ ↦ by simp
  have hmemY : PrimrecPred fun q : Q ↦ q.2 ∈ q.1.yWords :=
    (primrecPred_bool (primrec_list_decide_mem hw hyW)).of_eq fun _ ↦ by simp
  have hlenY : PrimrecPred fun q : Q ↦ q.2.length = q.1.n :=
    Primrec.eq.comp (Primrec.list_length.comp hw) (primrec_gd_n.comp hg)
  have hywNew := Primrec.ite (PrimrecPred.and hlenY (PrimrecPred.not hmemY))
    (Primrec.list_cons.comp hw hyW) hyW
  have hgTransp := Primrec.ite hmemX hg
    (primrec_gd_updXY hg (Primrec.succ.comp hxPos) hyPos
      (Primrec.list_cons.comp hw hxW) hywNew husedX husedY)
  have hgYIsH := Primrec.ite (PrimrecPred.and hlenY (PrimrecPred.not hmemY))
    (primrec_gd_updXY hg hxPos hyPos hxW (Primrec.list_cons.comp hw hyW) husedX husedY) hg
  have hgNotH := Primrec.ite (PrimrecPred.not hmemY)
    (primrec_gd_updXY hg hxPos (Primrec.succ.comp hyPos) hxW
      (Primrec.list_cons.comp hw hyW) husedX husedY) hg
  have hc := primrec_gd_c.comp hg
  refine (Primrec.ite (primrecPred_bool ((primrec_isTransp reg).comp hc)) hgTransp
    (Primrec.ite (primrecPred_bool ((primrec_yIsH reg).comp hc)) hgYIsH hgNotH)).of_eq
    fun ⟨g, w⟩ ↦ ?_
  rw [addYWord_def]

private theorem primrec_addXWord (reg : SimRegime) : Primrec₂ (addXWord reg) := by
  let Q := SimGameData × List Bool
  have hg : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hw : Primrec (fun q : Q ↦ q.2) := Primrec.snd
  have hxW := primrec_gd_xWords.comp hg
  have hyW := primrec_gd_yWords.comp hg
  have hc := primrec_gd_c.comp hg
  have hmemX : PrimrecPred fun q : Q ↦ q.2 ∈ q.1.xWords :=
    (primrecPred_bool (primrec_list_decide_mem hw hxW)).of_eq fun _ ↦ by simp
  have hlenX : PrimrecPred fun q : Q ↦ q.2.length = q.1.n + q.1.c :=
    Primrec.eq.comp (Primrec.list_length.comp hw)
      (Primrec.nat_add.comp (primrec_gd_n.comp hg) hc)
  have hxPos := primrec_gd_xPos.comp hg
  have hyPos := primrec_gd_yPos.comp hg
  have husedX := primrec_gd_usedX.comp hg
  have husedY := primrec_gd_usedY.comp hg
  have hgXIsH := Primrec.ite (PrimrecPred.and hlenX (PrimrecPred.not hmemX))
    (primrec_gd_updXY hg hxPos hyPos (Primrec.list_cons.comp hw hxW) hyW husedX husedY) hg
  have hgNotH := Primrec.ite (PrimrecPred.not hmemX)
    (primrec_gd_updXY hg (Primrec.succ.comp hxPos) hyPos
      (Primrec.list_cons.comp hw hxW) hyW husedX husedY) hg
  refine (Primrec.ite (primrecPred_bool ((primrec_xIsH reg).comp hc)) hgXIsH hgNotH).of_eq
    fun ⟨g, w⟩ ↦ ?_
  rw [addXWord_def]

private theorem primrec_stepBobMove (reg : SimRegime) : Primrec₂ (stepBobMove reg) := by
  let Q := SimGameData × Bool
  have hg : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hb : PrimrecPred (fun q : Q ↦ q.2 = true) := Primrec.eq.comp Primrec.snd (Primrec.const true)
  have hn := primrec_gd_n.comp hg
  have hc := primrec_gd_c.comp hg
  have hxPos := primrec_gd_xPos.comp hg
  have hyPos := primrec_gd_yPos.comp hg
  have hxW := primrec_gd_xWords.comp hg
  have hyW := primrec_gd_yWords.comp hg
  have husedX := primrec_gd_usedX.comp hg
  have husedY := primrec_gd_usedY.comp hg
  have hIsT := primrecPred_bool ((primrec_isTransp reg).comp hc)
  have hIsD := primrecPred_bool ((primrec_useDiag reg).comp hc)
  have hIsYH := primrecPred_bool ((primrec_yIsH reg).comp hc)
  have hIsXH := primrecPred_bool ((primrec_xIsH reg).comp hc)
  have hpYIdx := Primrec.ite hIsT (Primrec.nat_add.comp husedX husedY) husedY
  have hpY := primrec_list_getD.comp (Primrec.pair
    (primrec_freeProgs.comp (Primrec.const reg.e) (Primrec.nat_sub.comp hn (Primrec.const 1)))
    (Primrec.pair hpYIdx (Primrec.const ([] : List Bool))))
  have hyCurr := primrec_list_getD.comp (Primrec.pair (primrec_wordsOfLength.comp hn)
    (Primrec.pair hyPos (Primrec.const ([] : List Bool))))
  have hpXIdx := Primrec.ite hIsT (Primrec.nat_add.comp husedX husedY) husedX
  have hmX := Primrec.nat_add.comp hn hc
  have hpX := primrec_list_getD.comp (Primrec.pair
    (primrec_freeProgs.comp (Primrec.const reg.e) (Primrec.nat_sub.comp hmX (Primrec.const 1)))
    (Primrec.pair husedX (Primrec.const ([] : List Bool))))
  have hpXR := primrec_list_getD.comp (Primrec.pair
    (primrec_freeProgs.comp (Primrec.const reg.e) (Primrec.nat_sub.comp hmX (Primrec.const 1)))
    (Primrec.pair hpXIdx (Primrec.const ([] : List Bool))))
  have hfreshX := primrec_freshWord.comp (Primrec.succ.comp hmX) hxW
  have hfreshY := primrec_freshWord.comp (Primrec.succ.comp hmX) hyW
  have hyCurrMemX : PrimrecPred fun q : Q ↦
      ((wordsOfLength q.1.n).getD q.1.yPos []) ∈ q.1.xWords :=
    (primrecPred_bool (primrec_list_decide_mem hyCurr hxW)).of_eq fun _ ↦ by simp
  let mkRes := fun {g' : Q → SimGameData} {u' v' : Q → List (List Bool × List Bool)}
      (hg' : Primrec g') (hu' : Primrec u') (hv' : Primrec v') ↦
    Primrec.pair hg' (Primrec.pair hu' hv')
  have hDiagBoth := mkRes
    (primrec_gd_updXY hg (Primrec.succ.comp hxPos) (Primrec.succ.comp hyPos)
      (Primrec.list_cons.comp hfreshX hxW) (Primrec.list_cons.comp hyCurr hyW)
      (Primrec.succ.comp husedX) (Primrec.succ.comp husedY))
    (Primrec.list_cons.comp (Primrec.pair hpY hyCurr)
      (Primrec.list_cons.comp (Primrec.pair hpX hfreshX) (Primrec.const [])))
    (Primrec.const [])
  have hxwOne := Primrec.ite hyCurrMemX hxW (Primrec.list_cons.comp hyCurr hxW)
  have hDiagOne := mkRes
    (primrec_gd_updXY hg (Primrec.succ.comp hxPos) (Primrec.succ.comp hyPos)
      hxwOne (Primrec.list_cons.comp hyCurr hyW) husedX (Primrec.succ.comp husedY))
    (Primrec.list_cons.comp (Primrec.pair hpY hyCurr) (Primrec.const []))
    (Primrec.const [])
  have hDiag := Primrec.ite (PrimrecPred.and (PrimrecPred.not hIsT) hyCurrMemX) hDiagBoth hDiagOne
  have hUpH := mkRes
    (primrec_gd_updXY hg hxPos (Primrec.succ.comp hyPos)
      hxW (Primrec.list_cons.comp hyCurr hyW) husedX (Primrec.succ.comp husedY))
    (Primrec.list_cons.comp (Primrec.pair hpY hyCurr) (Primrec.const []))
    (Primrec.const [])
  have hUpN := mkRes
    (primrec_gd_updXY hg hxPos (Primrec.succ.comp hyPos)
      hxW (Primrec.list_cons.comp hfreshY hyW) husedX (Primrec.succ.comp husedY))
    (Primrec.list_cons.comp (Primrec.pair hpY hfreshY) (Primrec.const []))
    (Primrec.const [])
  have hTrue := Primrec.ite hIsYH (Primrec.ite hIsD hDiag hUpH) hUpN
  have hxCurr := primrec_list_getD.comp (Primrec.pair (primrec_wordsOfLength.comp hmX)
    (Primrec.pair hxPos (Primrec.const ([] : List Bool))))
  have hwX := Primrec.ite hIsXH hxCurr hfreshX
  have hgR := primrec_gd_updXY hg (Primrec.succ.comp hxPos) hyPos
    (Primrec.list_cons.comp hwX hxW) hyW (Primrec.succ.comp husedX) husedY
  have hFalse : Primrec fun q : Q ↦
      let pXIdx := if reg.isTransp q.1.c then q.1.usedX + q.1.usedY else q.1.usedX
      let pX := (freeProgs reg.e (q.1.n + q.1.c - 1)).getD pXIdx []
      let wX := if reg.xIsH q.1.c then (wordsOfLength (q.1.n + q.1.c)).getD q.1.xPos []
        else freshWord (q.1.n + q.1.c + 1) q.1.xWords
      let g' := { q.1 with
        xPos := q.1.xPos + 1, xWords := wX :: q.1.xWords, usedX := q.1.usedX + 1 }
      if reg.sameMachine then (g', [(pX, wX)], []) else (g', [], [(pX, wX)]) := by
    cases reg.sameMachine
    · exact (mkRes hgR (Primrec.const [])
        (Primrec.list_cons.comp (Primrec.pair hpXR hwX) (Primrec.const []))).of_eq
        fun _ ↦ by simp
    · exact (mkRes hgR
        (Primrec.list_cons.comp (Primrec.pair hpXR hwX) (Primrec.const []))
        (Primrec.const [])).of_eq fun _ ↦ by simp
  refine (Primrec.ite hb hTrue hFalse).of_eq fun ⟨g, b⟩ ↦ ?_
  rw [stepBobMove_def]
  cases b <;> simp

/-! ## Substep Scanner and Full Engine Primitive Recursiveness -/

private theorem primrec_stepCScannerYCW (reg : SimRegime) (cW : Nat.Partrec.Code) :
    Primrec fun q : ℕ × SimGameData ↦ stepCScannerYCW reg cW q.1 q.2 := by
  let Q := ℕ × SimGameData
  have ht : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hg : Primrec (fun q : Q ↦ q.2) := Primrec.snd
  have hprogs := primrec_progsLengthLt.comp
    (Primrec.nat_sub.comp (primrec_gd_n.comp hg) (Primrec.const reg.e))
  have hlen0 : PrimrecPred fun q : Q ↦ (progsLengthLt (q.2.n - reg.e)).length = 0 :=
    Primrec.eq.comp (Primrec.list_length.comp hprogs) (Primrec.const 0)
  have hq := primrec_list_getD.comp (Primrec.pair hprogs (Primrec.pair
    (Primrec.nat_mod.comp (primrec_gd_yCWIdx.comp hg) (Primrec.list_length.comp hprogs))
    (Primrec.const ([] : List Bool))))
  have hg1 := primrec_gd_incYCWIdx.comp hg
  have hev := (primrec_evalPlainStep_code cW).comp
    (Primrec.pair (Primrec.pair hq (Primrec.const ([] : List Bool))) ht)
  refine (Primrec.ite hlen0 hg
    (Primrec.option_casesOn hev hg1
      (((primrec_addYWord reg).comp (hg1.comp Primrec.fst) Primrec.snd).to₂))).of_eq
    fun q ↦ ?_
  rw [stepCScannerYCW_def]
  dsimp only
  split_ifs
  · rfl
  · rcases evalPlainStep cW ((progsLengthLt (q.2.n - reg.e)).getD
        (q.2.yCWIdx % (progsLengthLt (q.2.n - reg.e)).length) []) [] q.1 with _ | w <;> rfl

private theorem primrec_stepCScannerXCW (reg : SimRegime) (cW : Nat.Partrec.Code) :
    Primrec fun q : ℕ × SimGameData ↦ stepCScannerXCW reg cW q.1 q.2 := by
  let Q := ℕ × SimGameData
  have ht : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hg : Primrec (fun q : Q ↦ q.2) := Primrec.snd
  have hIsT := primrecPred_bool ((primrec_isTransp reg).comp (primrec_gd_c.comp hg))
  have hprogs := primrec_progsLengthLt.comp
    (Primrec.nat_sub.comp (Primrec.nat_add.comp (primrec_gd_n.comp hg) (primrec_gd_c.comp hg))
      (Primrec.const reg.e))
  have hlen0 : PrimrecPred fun q : Q ↦ (progsLengthLt (q.2.n + q.2.c - reg.e)).length = 0 :=
    Primrec.eq.comp (Primrec.list_length.comp hprogs) (Primrec.const 0)
  have hq := primrec_list_getD.comp (Primrec.pair hprogs (Primrec.pair
    (Primrec.nat_mod.comp (primrec_gd_xCWIdx.comp hg) (Primrec.list_length.comp hprogs))
    (Primrec.const ([] : List Bool))))
  have hg1 := primrec_gd_incXCWIdx.comp hg
  have hev := (primrec_evalPlainStep_code cW).comp
    (Primrec.pair (Primrec.pair hq (Primrec.const ([] : List Bool))) ht)
  refine (Primrec.ite hIsT hg (Primrec.ite hlen0 hg
    (Primrec.option_casesOn hev hg1
      (((primrec_addXWord reg).comp (hg1.comp Primrec.fst) Primrec.snd).to₂)))).of_eq
    fun q ↦ ?_
  rw [stepCScannerXCW_def]
  dsimp only
  split_ifs
  · rfl
  · rfl
  · rcases evalPlainStep cW ((progsLengthLt (q.2.n + q.2.c - reg.e)).getD
        (q.2.xCWIdx % (progsLengthLt (q.2.n + q.2.c - reg.e)).length) []) [] q.1 with _ | w <;> rfl

private theorem primrec_stepCScannerYEmit (reg : SimRegime) :
    Primrec fun q : SimGameData × List (List Bool × List Bool) ↦
      stepCScannerYEmit reg q.1 q.2 := by
  let Q := SimGameData × List (List Bool × List Bool)
  have hg : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have heU : Primrec (fun q : Q ↦ q.2) := Primrec.snd
  have hfilt : Primrec₂ (fun (q : Q) (px : List Bool × List Bool) ↦
      decide (px.1.length < q.1.n - 7)) :=
    ((Primrec.nat_lt.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_sub.comp (primrec_gd_n.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const 7))).decide).to₂
  have hrel := primrec_list_filter heU hfilt
  have hyEm := primrec_gd_yEmitIdx.comp hg
  have hw := Primrec.snd.comp (primrec_list_getD.comp (Primrec.pair hrel
    (Primrec.pair hyEm (Primrec.const (([] : List Bool), ([] : List Bool))))))
  have hg1 := primrec_gd_incYEmitIdx.comp hg
  refine (Primrec.ite (Primrec.nat_lt.comp hyEm (Primrec.list_length.comp hrel))
    ((primrec_addYWord reg).comp hg1 hw) hg).of_eq fun q ↦ ?_
  rw [stepCScannerYEmit_def]

private theorem primrec_stepCScannerXEmit (reg : SimRegime) :
    Primrec fun q : SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool) ↦
      stepCScannerXEmit reg q.1 q.2.1 q.2.2 := by
  let Q := SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool)
  have hg : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have heU : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have heV : Primrec (fun q : Q ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  have hIsT := primrecPred_bool ((primrec_isTransp reg).comp (primrec_gd_c.comp hg))
  have hsrc : Primrec fun q : Q ↦ if reg.sameMachine then q.2.1 else q.2.2 := by
    cases reg.sameMachine
    · exact heV.of_eq fun _ ↦ rfl
    · exact heU.of_eq fun _ ↦ rfl
  have hfilt : Primrec₂ (fun (q : Q) (px : List Bool × List Bool) ↦
      decide (px.1.length < q.1.n - 7)) :=
    ((Primrec.nat_lt.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_sub.comp (primrec_gd_n.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const 7))).decide).to₂
  have hrel := primrec_list_filter hsrc hfilt
  have hxEm := primrec_gd_xEmitIdx.comp hg
  have hw := Primrec.snd.comp (primrec_list_getD.comp (Primrec.pair hrel
    (Primrec.pair hxEm (Primrec.const (([] : List Bool), ([] : List Bool))))))
  have hg1 := primrec_gd_incXEmitIdx.comp hg
  refine (Primrec.ite hIsT hg
    (Primrec.ite (Primrec.nat_lt.comp hxEm (Primrec.list_length.comp hrel))
      ((primrec_addXWord reg).comp hg1 hw) hg)).of_eq fun q ↦ ?_
  rw [stepCScannerXEmit_def]

private theorem primrec_stepCScannerRed (reg : SimRegime) (cT : Nat.Partrec.Code) :
    Primrec fun q : ℕ × SimGameData ↦ stepCScannerRed reg cT q.1 q.2 := by
  have ht : Primrec (fun q : ℕ × SimGameData ↦ q.1) := Primrec.fst
  have hg : Primrec (fun q : ℕ × SimGameData ↦ q.2) := Primrec.snd
  have hn := primrec_gd_n.comp hg
  have hc := primrec_gd_c.comp hg
  have hrP := primrec_gd_redProgs.comp hg
  have hcands := primrec_progsLengthLt.comp (primrec_gd_s.comp hg)
  have hinps := (primrec_redInputs reg).comp hn hc
  have hreadyPred : Primrec₂ (fun (q : ℕ × SimGameData) (r : List Bool) ↦
      !decide (r ∈ q.2.redProgs) &&
        (redInputs reg q.2.n q.2.c).all fun inp ↦ (evalPlainStep cT r inp q.1).isSome) := by
    have hnotMem := Primrec.not.comp
      (primrec_list_decide_mem Primrec.snd (hrP.comp Primrec.fst))
    have hallPred : Primrec₂ (fun (p : (ℕ × SimGameData) × List Bool) (inp : List Bool) ↦
        (evalPlainStep cT p.2 inp p.1.1).isSome) :=
      (Primrec.option_isSome.comp ((primrec_evalPlainStep_code cT).comp
        (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (ht.comp (Primrec.fst.comp Primrec.fst))))).to₂
    exact (Primrec.and.comp hnotMem (primrec_list_all (hinps.comp Primrec.fst) hallPred)).to₂
  have hreadyQ := primrec_list_find? hcands hreadyPred
  have hqFst : Primrec (fun p : (ℕ × SimGameData) × List Bool ↦ p.1) := Primrec.fst
  have hrSnd : Primrec (fun p : (ℕ × SimGameData) × List Bool ↦ p.2) := Primrec.snd
  have hgP := hg.comp hqFst
  have hnP := hn.comp hqFst
  have hcP := hc.comp hqFst
  have htP := ht.comp hqFst
  have hnewReds :=
    (primrec_collectReds reg cT).comp
      (Primrec.pair hnP (Primrec.pair hcP (Primrec.pair htP hrSnd)))
  have hreds' :=
    primrec_dedupCells_pub.comp
      (Primrec.list_append.comp hnewReds ((primrec_gd_redCells.comp hg).comp hqFst))
  have hf := reg.primrec_fOf.comp hcP
  have hΔ :=
    Primrec.succ.comp (Primrec.nat_sqrt.comp (Primrec.nat_div.comp
      (Primrec.nat_mul.comp (primrec_pow2.comp (Primrec.nat_add.comp hnP hcP))
        (primrec_pow2.comp ((primrec_gd_s.comp hg).comp hqFst))) hf))
  have hxPosP := (primrec_gd_xPos.comp hg).comp hqFst
  have hyPosP := (primrec_gd_yPos.comp hg).comp hqFst
  have hj' :=
    primrec_bestStaircase_joint.comp
      (Primrec.pair hreds' (Primrec.pair hxPosP (Primrec.pair hyPosP (Primrec.pair hf hΔ))))
  have hBranch :=
    (primrec_gd_updRed hgP (Primrec.list_cons.comp hrSnd (hrP.comp hqFst))
      hreds' (Primrec.option_some.comp (Primrec.pair hxPosP hyPosP)) hj').to₂
  refine (Primrec.option_casesOn hreadyQ hg hBranch).of_eq fun q ↦ ?_
  rw [stepCScannerRed_def]
  dsimp only
  cases List.find?
      (fun q_1 ↦ !decide (q_1 ∈ q.2.redProgs) &&
        (redInputs reg q.2.n q.2.c).all fun inp ↦ (evalPlainStep cT q_1 inp q.1).isSome)
      (progsLengthLt q.2.s) <;> rfl

private theorem primrec_stepCScanner (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    Primrec fun q : ℕ × SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool) ↦
      stepCScanner reg cW cT q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := ℕ × SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool)
  have ht : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hg : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have heU : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have heV : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsub : Primrec (fun q : Q ↦ q.1.unpair.2 % 5) :=
    Primrec.nat_mod.comp (Primrec.snd.comp (Primrec.unpair.comp ht)) (Primrec.const 5)
  have h0 := (primrec_stepCScannerYCW reg cW).comp (Primrec.pair ht hg)
  have h1 := (primrec_stepCScannerXCW reg cW).comp (Primrec.pair ht hg)
  have h2 := (primrec_stepCScannerYEmit reg).comp (Primrec.pair hg heU)
  have h3 := (primrec_stepCScannerXEmit reg).comp (Primrec.pair hg (Primrec.pair heU heV))
  have h4 := (primrec_stepCScannerRed reg cT).comp (Primrec.pair ht hg)
  refine (Primrec.ite (Primrec.eq.comp hsub (Primrec.const 0)) h0
    (Primrec.ite (Primrec.eq.comp hsub (Primrec.const 1)) h1
      (Primrec.ite (Primrec.eq.comp hsub (Primrec.const 2)) h2
        (Primrec.ite (Primrec.eq.comp hsub (Primrec.const 3)) h3 h4)))).of_eq fun q ↦ ?_
  rw [stepCScanner_def]

private theorem primrec_stepGameAtom (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    Primrec fun q : ℕ × SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool) ↦
      stepGameAtom reg cW cT q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := ℕ × SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool)
  have hg : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hn := primrec_gd_n.comp hg
  have hc := primrec_gd_c.comp hg
  have hxPos := primrec_gd_xPos.comp hg
  have hyPos := primrec_gd_yPos.comp hg
  have hxW := primrec_gd_xWords.comp hg
  have hyW := primrec_gd_yWords.comp hg
  have hrC := primrec_gd_redCells.comp hg
  have hanc := primrec_gd_anchor.comp hg
  have hcurJ := primrec_gd_curJ.comp hg
  have hxCurr := primrec_list_getD.comp (Primrec.pair
    (primrec_wordsOfLength.comp (Primrec.nat_add.comp hn hc))
    (Primrec.pair hxPos (Primrec.const ([] : List Bool))))
  have hyCurr := primrec_list_getD.comp (Primrec.pair
    (primrec_wordsOfLength.comp hn)
    (Primrec.pair hyPos (Primrec.const ([] : List Bool))))
  have hCaseACond := primrecPred_bool (Primrec.and.comp ((primrec_xIsH reg).comp hc)
    (primrec_list_decide_mem hxCurr hxW))
  have hCaseBCond := primrecPred_bool (Primrec.and.comp ((primrec_yIsH reg).comp hc)
    (primrec_list_decide_mem hyCurr hyW))
  have hNilEm : Primrec (fun _ : Q ↦
      (([] : List (List Bool × List Bool)), ([] : List (List Bool × List Bool)))) :=
    Primrec.const ([], [])
  have hCaseA := Primrec.pair (primrec_gd_incXPos.comp hg) hNilEm
  have hCaseB := Primrec.pair (primrec_gd_incYPos.comp hg) hNilEm
  have hbm := primrec_oneStepBobMove.comp
    (Primrec.pair hrC (Primrec.pair hanc (Primrec.pair (reg.primrec_fOf.comp hc)
      (Primrec.pair hcurJ (Primrec.pair hxPos hyPos)))))
  have hNilEm2 : Primrec (fun _ : Q ↦
      (([] : List (List Bool × List Bool)), ([] : List (List Bool × List Bool)))) :=
    Primrec.const ([], [])
  have hCaseC := Primrec.option_casesOn hbm
    (Primrec.pair (primrec_stepCScanner reg cW cT) hNilEm2)
    ((primrec_stepBobMove reg).comp (hg.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.ite hCaseACond hCaseA (Primrec.ite hCaseBCond hCaseB hCaseC)).of_eq fun q ↦ ?_
  rw [stepGameAtom_def]
  rcases q with ⟨t, g, eU, eV⟩
  dsimp only
  split_ifs <;> try rfl
  rcases oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos with _ | b <;> rfl

private theorem primrec_st_tuple : Primrec (simStateEquiv : SimState → SimStateTuple) :=
  @Primrec.of_equiv SimStateTuple _ SimState simStateEquiv

private theorem primrec_st_pack : Primrec (simStateEquiv.symm : SimStateTuple → SimState) :=
  @Primrec.of_equiv_symm SimStateTuple _ SimState simStateEquiv

private theorem primrec_st_step : Primrec (fun st : SimState ↦ st.step) :=
  (Primrec.fst.comp primrec_st_tuple).of_eq fun _ ↦ by simp

private theorem primrec_st_games : Primrec (fun st : SimState ↦ st.games) :=
  (Primrec.fst.comp (Primrec.snd.comp primrec_st_tuple)).of_eq fun _ ↦ by simp

private theorem primrec_st_emitU : Primrec (fun st : SimState ↦ st.emitU) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_st_tuple))).of_eq
    fun _ ↦ by simp

private theorem primrec_st_emitV : Primrec (fun st : SimState ↦ st.emitV) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_st_tuple))).of_eq
    fun _ ↦ by simp

private theorem primrec_stepSim (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    Primrec (stepSim reg cW cT) := by
  have ht := primrec_st_step
  have hk := Primrec.fst.comp (Primrec.unpair.comp ht)
  have hgames := primrec_st_games
  have heU := primrec_st_emitU
  have heV := primrec_st_emitV
  have hgames1 := Primrec.list_append.comp hgames
    (Primrec.list_cons.comp ((primrec_initSimGameData reg).comp (Primrec.list_length.comp hgames))
      (Primrec.const ([] : List SimGameData)))
  have hg := primrec_list_getD.comp
    (Primrec.pair hgames1 (Primrec.pair hk ((primrec_initSimGameData reg).comp hk)))
  have hres := (primrec_stepGameAtom reg cW cT).comp
    (Primrec.pair ht (Primrec.pair hg (Primrec.pair heU heV)))
  have hgames2 := Primrec.list_append.comp
    (Primrec.list_take.comp hk hgames1)
    (Primrec.list_cons.comp (Primrec.fst.comp hres)
      (Primrec.list_drop.comp (Primrec.succ.comp hk) hgames1))
  refine (primrec_st_pack.comp (Primrec.pair (Primrec.succ.comp ht)
    (Primrec.pair hgames2
      (Primrec.pair (Primrec.list_append.comp heU (Primrec.fst.comp (Primrec.snd.comp hres)))
        (Primrec.list_append.comp heV (Primrec.snd.comp (Primrec.snd.comp hres))))))).of_eq
    fun st ↦ ?_
  rw [stepSim_def]
  simp

private theorem primrec_runSim (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    Primrec (runSim reg cW cT) := by
  have hrec : Primrec (Nat.rec initSimState (fun _ acc ↦ stepSim reg cW cT acc)) :=
    Primrec.nat_rec₁ initSimState ((primrec_stepSim reg cW cT).comp Primrec.snd).to₂
  refine hrec.of_eq fun t ↦ ?_
  induction t with
  | zero => rw [runSim_zero]; rfl
  | succ t ih =>
    dsimp only
    rw [runSim_succ, ih]

/-- `simEmitU reg cW cT` is primitive recursive. -/
theorem primrec_simEmitU (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    Primrec (simEmitU reg cW cT) :=
  (primrec_st_emitU.comp (primrec_runSim reg cW cT)).of_eq fun _ ↦ by rw [simEmitU_def]

/-- `simEmitV reg cW cT` is primitive recursive. -/
theorem primrec_simEmitV (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    Primrec (simEmitV reg cW cT) :=
  (primrec_st_emitV.comp (primrec_runSim reg cW cT)).of_eq fun _ ↦ by rw [simEmitV_def]

end Papers.arxiv_2307_04530
