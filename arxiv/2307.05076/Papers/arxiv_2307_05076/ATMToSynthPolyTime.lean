module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.ATMToSynth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Computability of the `AEXPSPACE` → 2-Player LTL Synthesis Reduction

Proves `computableInPolyTime_atmToTwoPlayerGame`, establishing that the reduction
`w ↦ atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w` defined in `ATMToSynth` runs in deterministic
polynomial time with respect to `encBits` and `encTwoPlayerGame`.

## Main results

* `Papers.arxiv_2307_05076.computableInPolyTime_atmToTwoPlayerGame`: deterministic polynomial-time
  computability of `atmToTwoPlayerGame`.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing Turing.MultiTapeTM

public section

private def encFin (N : ℕ) : Fin N ↪ List Bool :=
  Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩ encUnary

private theorem computableInPolyTime_toFinMod (N : ℕ) (hN : 0 < N) :
    ComputableInPolyTime (toFinMod N hN) encUnary (encFin N) := by
  have hmod : ComputableInPolyTime (fun x : ℕ => x % N) encUnary encUnary :=
    ComputableInPolyTime.unary_mod.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const N))
  have heq : ∀ x, encFin N (toFinMod N hN x) = encUnary (x % N) := fun _ => rfl
  obtain ⟨t, s, ht, hs, tapes, State, hfin, tm, htm⟩ := hmod
  exact ⟨t, s, ht, hs, tapes, State, hfin, tm, fun x => by rw [heq]; exact htm x⟩

private theorem computableInPolyTime_unary_pow_const (d : ℕ) :
    ComputableInPolyTime (fun x : ℕ => x ^ d) encUnary encUnary := by
  induction d with
  | zero => simpa using (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1)
  | succ d ih =>
    have h := ComputableInPolyTime.unary_mul' ih ComputableInPolyTime.id'
    simpa only [pow_succ] using h

private theorem computableInPolyTime_atmAddrBits (deg c₁ c₂ : ℕ) :
    ComputableInPolyTime (fun w : List Bool => atmAddrBits deg c₁ c₂ w.length)
      encBits encUnary := by
  simp_rw [atmAddrBits_eq]
  have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hpow : ComputableInPolyTime (fun w : List Bool => (w.length + 1) ^ deg) encBits encUnary :=
    (computableInPolyTime_unary_pow_const deg).comp
      (ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hpow (ComputableInPolyTime.const c₁))
      (ComputableInPolyTime.const c₂))
    (ComputableInPolyTime.const 4)

private theorem computableInPolyTime_swapIdx {α : Type} {encIn : α ↪ List Bool}
    {fa fx : α → ℕ} (ha : ComputableInPolyTime fa encIn encUnary)
    (hx : ComputableInPolyTime fx encIn encUnary) :
    ComputableInPolyTime (fun x => swapIdx (fa x) (fx x)) encIn encUnary := by
  simp_rw [swapIdx_eq]
  exact ComputableInPolyTime.ite (encMid := encUnary)
    (ComputableInPolyTime.unary_beq hx (ComputableInPolyTime.const 0)) ha
    (ComputableInPolyTime.ite (encMid := encUnary)
      (ComputableInPolyTime.unary_beq hx ha) (ComputableInPolyTime.const 0) hx)

private theorem computableInPolyTime_packState {α : Type} {encIn : α ↪ List Bool}
    {fn fm fc fi fb : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hm : ComputableInPolyTime fm encIn encUnary)
    (hc : ComputableInPolyTime fc encIn encUnary)
    (hi : ComputableInPolyTime fi encIn encUnary)
    (hb : ComputableInPolyTime fb encIn encUnary) :
    ComputableInPolyTime (fun x => packState (fn x) (fm x) (fc x) (fi x) (fb x))
      encIn encUnary := by
  simp_rw [packState_eq]
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hc
          (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)))
        hi)
      (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2)))
    hb

private theorem computableInPolyTime_atmTransCell {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (initCoreIdx : ℕ) :
    ComputableInPolyTime
      (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
        atmTransCell atm eCore eAct1 initCoreIdx r.1 r.2)
      (encPair (encPair encBits (encPair encUnary (encPair encUnary encUnary))) encUnary)
      encUnary := by
  let ePar := encPair encBits (encPair encUnary (encPair encUnary encUnary))
  let eIn := encPair ePar encUnary
  have hw : ComputableInPolyTime (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ => r.1.1) eIn encBits :=
    (ComputableInPolyTime.fst encBits _).comp (ComputableInPolyTime.fst ePar encUnary)
  have hm : ComputableInPolyTime (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ => r.1.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encBits _).comp (ComputableInPolyTime.fst ePar encUnary))
  have hsIdx : ComputableInPolyTime (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ => r.1.2.2.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encBits _).comp (ComputableInPolyTime.fst ePar encUnary)))
  have haIdx : ComputableInPolyTime (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ => r.2) eIn encUnary :=
    ComputableInPolyTime.snd ePar encUnary
  have hn : ComputableInPolyTime (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ => r.1.1.length)
      eIn encUnary := ComputableInPolyTime.length_bits.comp hw
  have hinitRaw : ComputableInPolyTime
      (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ => packState r.1.1.length r.1.2.1 initCoreIdx 1 0)
      eIn encUnary :=
    computableInPolyTime_packState hn hm (ComputableInPolyTime.const initCoreIdx)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have hraw := computableInPolyTime_swapIdx hinitRaw hsIdx
  have hm2 := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2)
  have hn2 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)
  have hbitIdx := ComputableInPolyTime.unary_mod.comp (hraw.prod hm2)
  have hq1 := ComputableInPolyTime.unary_div.comp (hraw.prod hm2)
  have hipos := ComputableInPolyTime.unary_mod.comp (hq1.prod hn2)
  have hcoreIdx := ComputableInPolyTime.unary_div.comp (hq1.prod hn2)
  have hsub1 : ComputableInPolyTime (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
      (swapIdx (packState r.1.1.length r.1.2.1 initCoreIdx 1 0) r.1.2.2.2 / (r.1.2.1 + 2)) %
        (r.1.1.length + 2) - 1) eIn encUnary :=
    ComputableInPolyTime.unary_sub.comp (hipos.prod (ComputableInPolyTime.const 1))
  have hwBit := ComputableInPolyTime.bitsGetDWithInput hw hsub1 false
  have hn1 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hbd : ComputableInPolyTime (fun r : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
      let ipos := (swapIdx (packState r.1.1.length r.1.2.1 initCoreIdx 1 0) r.1.2.2.2 /
        (r.1.2.1 + 2)) % (r.1.1.length + 2)
      ipos == 0 || ipos == r.1.1.length + 1) eIn encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq hipos (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.unary_beq hipos hn1)
  have hinSymCode := ComputableInPolyTime.ite (encMid := encUnary) hbd
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite (encMid := encUnary) hwBit
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
  have hmSub1 := ComputableInPolyTime.unary_sub.comp (hm.prod (ComputableInPolyTime.const 1))
  have hisM1 := ComputableInPolyTime.unary_beq hbitIdx hmSub1
  have hisM := ComputableInPolyTime.unary_beq hbitIdx hm
  let Ncore := Fintype.card (CoreState k Q)
  let Nact1 := Fintype.card (SysAct k)
  have hC : 0 < Ncore := Fintype.card_pos
  have hA : 0 < 2 * Nact1 := by
    have : 0 < Nact1 := Fintype.card_pos_iff.mpr ⟨(false, fun _ => (none, false))⟩
    omega
  let eArg := encPair (encFin Ncore) (encPair (encFin (2 * Nact1))
    (encPair (encFin 3) (encPair encBool encBool)))
  have harg :=
    ((computableInPolyTime_toFinMod Ncore hC).comp hcoreIdx).prod
      (((computableInPolyTime_toFinMod (2 * Nact1) hA).comp haIdx).prod
        (((computableInPolyTime_toFinMod 3 (by decide)).comp hinSymCode).prod
          (hisM1.prod hisM)))
  have hstepFin : ComputableInPolyTime (coreStepPacked atm eCore eAct1) eArg
      (encPair encUnary (encPair encUnary encUnary)) :=
    ComputableInPolyTime.of_finite _
  have hstep := hstepFin.comp harg
  have hnextCore := (ComputableInPolyTime.fst encUnary _).comp hstep
  have hstepRest := (ComputableInPolyTime.snd encUnary _).comp hstep
  have hiposDelta := (ComputableInPolyTime.fst encUnary encUnary).comp hstepRest
  have hbitOp := (ComputableInPolyTime.snd encUnary encUnary).comp hstepRest
  have hnextIpos := ComputableInPolyTime.ite (encMid := encUnary)
    (ComputableInPolyTime.unary_beq hiposDelta (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.ite (encMid := encUnary)
      (ComputableInPolyTime.unary_beq hipos (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 0) hsub1)
    (ComputableInPolyTime.ite (encMid := encUnary)
      (ComputableInPolyTime.unary_beq hiposDelta (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.ite (encMid := encUnary)
        (ComputableInPolyTime.unary_beq hipos hn1) hn1
        (ComputableInPolyTime.unary_add' hipos (ComputableInPolyTime.const 1)))
      hipos)
  have hbitPlus1 := ComputableInPolyTime.unary_add' hbitIdx (ComputableInPolyTime.const 1)
  have hbitLt := ComputableInPolyTime.unary_lt' hbitPlus1 hm2
  have hnextBitIdx := ComputableInPolyTime.ite (encMid := encUnary)
    (ComputableInPolyTime.unary_beq hbitOp (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite (encMid := encUnary) hbitLt hbitPlus1
      (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)))
  have hnextRaw := computableInPolyTime_packState hn hm hnextCore hnextIpos hnextBitIdx
  have hres := computableInPolyTime_swapIdx hinitRaw hnextRaw
  simpa only [atmTransCell_eq, Function.comp_def, decide_eq_true_eq] using hres

private theorem computableInPolyTime_atmLabelBit {k : ℕ} {Q : Type} [Fintype Q]
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (initCoreIdx : ℕ) :
    ComputableInPolyTime
      (fun r : (ℕ × ℕ × ℕ) × ℕ => atmLabelBit eCore initCoreIdx r.1 r.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary) encBool := by
  let ePar := encPair encUnary (encPair encUnary encUnary)
  let eIn := encPair ePar encUnary
  have hn : ComputableInPolyTime (fun r : (ℕ × ℕ × ℕ) × ℕ => r.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst ePar encUnary)
  have hm : ComputableInPolyTime (fun r : (ℕ × ℕ × ℕ) × ℕ => r.1.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst ePar encUnary))
  have hsIdx : ComputableInPolyTime (fun r : (ℕ × ℕ × ℕ) × ℕ => r.1.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst ePar encUnary))
  have hp : ComputableInPolyTime (fun r : (ℕ × ℕ × ℕ) × ℕ => r.2) eIn encUnary :=
    ComputableInPolyTime.snd ePar encUnary
  have hinitRaw := computableInPolyTime_packState hn hm
    (ComputableInPolyTime.const initCoreIdx) (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const 0)
  have hraw := computableInPolyTime_swapIdx hinitRaw hsIdx
  have hm2 := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2)
  have hn2 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)
  have hbitIdx := ComputableInPolyTime.unary_mod.comp (hraw.prod hm2)
  have hcoreIdx := ComputableInPolyTime.unary_div.comp
    ((ComputableInPolyTime.unary_div.comp (hraw.prod hm2)).prod hn2)
  let Ncore := Fintype.card (CoreState k Q)
  have hC : 0 < Ncore := Fintype.card_pos
  have hcFin := (computableInPolyTime_toFinMod Ncore hC).comp hcoreIdx
  have hisZero := ComputableInPolyTime.unary_beq hbitIdx (ComputableInPolyTime.const 0)
  have hge1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hbitIdx
  have hleM := ComputableInPolyTime.unary_le' hbitIdx hm
  have hisIn1ToM := ComputableInPolyTime.bool_and' hge1 hleM
  have hisM := ComputableInPolyTime.unary_beq hbitIdx hm
  have hpLt := ComputableInPolyTime.unary_lt' hp (ComputableInPolyTime.const (5 + 9 * k))
  let eBaseArg := encPair (encFin Ncore) (encPair encBool (encPair encBool
    (encPair encBool (encFin (5 + 9 * k)))))
  have hbaseFin : ComputableInPolyTime
      (fun a : Fin Ncore × Bool × Bool × Bool × Fin (5 + 9 * k) =>
        coreLabelBase (eCore.symm a.1) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      eBaseArg encBool := ComputableInPolyTime.of_finite _
  have hbase := hbaseFin.comp
    (hcFin.prod (hisZero.prod (hisIn1ToM.prod (hisM.prod
      ((computableInPolyTime_toFinMod (5 + 9 * k) (by omega)).comp hp)))))
  have hauditFin : ComputableInPolyTime
      (fun c : Fin Ncore => coreIsAuditTrue (eCore.symm c)) (encFin Ncore) encBool :=
    ComputableInPolyTime.of_finite _
  have hbitSub1 := ComputableInPolyTime.unary_sub.comp (hbitIdx.prod (ComputableInPolyTime.const 1))
  have hauditEq := ComputableInPolyTime.unary_beq hp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (5 + 9 * k)) hbitSub1)
  have haudit := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (hauditFin.comp hcFin) hisIn1ToM) hauditEq
  have hres := ComputableInPolyTime.ite (encMid := encBool) hpLt hbase haudit
  simpa only [atmLabelBit_eq, Function.comp_def, decide_eq_true_eq] using hres

/-! #### Token-Stream Poly-Time Proofs for `atmWinFormula` -/

private theorem ltlToTokens_nextPow (d : ℕ) (φ : LTL ℕ) :
    ltlToTokens (LTL.nextPow d φ) = List.replicate d (4, 0) ++ ltlToTokens φ := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, ih]

private theorem ltlToTokens_and (φ ψ : LTL ℕ) :
    ltlToTokens (LTL.and φ ψ) =
      [(2, 0), (3, 0), (2, 0)] ++ ltlToTokens φ ++ [(2, 0)] ++ ltlToTokens ψ := by
  simp [LTL.and_eq, List.append_assoc]

private theorem ltlToTokens_imp (φ ψ : LTL ℕ) :
    ltlToTokens (LTL.imp φ ψ) = [(3, 0), (2, 0)] ++ ltlToTokens φ ++ ltlToTokens ψ := by
  simp [LTL.imp_eq]

private theorem ltlToTokens_iff (φ ψ : LTL ℕ) :
    ltlToTokens (LTL.iff φ ψ) =
      [(2, 0), (3, 0), (2, 0), (3, 0), (2, 0)] ++ ltlToTokens φ ++ ltlToTokens ψ ++
        [(2, 0), (3, 0), (2, 0)] ++ ltlToTokens ψ ++ ltlToTokens φ := by
  simp [LTL.iff_eq, LTL.and_eq, LTL.imp_eq, List.append_assoc]

private theorem ltlToTokens_eventually (φ : LTL ℕ) :
    ltlToTokens (LTL.eventually φ) = [(5, 0), (0, 0)] ++ ltlToTokens φ := by
  simp [LTL.eventually_eq]

private theorem ltlToTokens_always (φ : LTL ℕ) :
    ltlToTokens (LTL.always φ) = [(2, 0), (5, 0), (0, 0), (2, 0)] ++ ltlToTokens φ := by
  simp [LTL.always_eq, LTL.eventually_eq]

private theorem ltlToTokens_bigAnd (fs : List (LTL ℕ)) :
    ltlToTokens (LTL.bigAnd fs) =
      (fs.flatMap fun φ => [(2, 0), (3, 0), (2, 0)] ++ ltlToTokens φ ++ [(2, 0)]) ++ [(0, 0)] := by
  induction fs with
  | nil => simp
  | cons φ rest ih =>
    simp only [LTL.bigAnd_cons, ltlToTokens_and, ih, List.flatMap_cons, List.append_assoc]

private abbrev encTokList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encPair encUnary encUnary)

private theorem computableInPolyTime_tokNextPow {α : Type} {encIn : α ↪ List Bool}
    {fd : α → ℕ} {fφ : α → LTL ℕ}
    (hd : ComputableInPolyTime fd encIn encUnary)
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.nextPow (fd x) (fφ x))) encIn encTokList := by
  have heq : (fun x => ltlToTokens (LTL.nextPow (fd x) (fφ x))) =
      fun x => List.replicate (fd x) (4, 0) ++ ltlToTokens (fφ x) := by
    funext x; exact ltlToTokens_nextPow _ _
  rw [heq]
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (4, 0))) hφ

private theorem computableInPolyTime_tokNeg {α : Type} {encIn : α ↪ List Bool}
    {fφ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.neg (fφ x))) encIn encTokList := by
  have heq : (fun x => ltlToTokens (LTL.neg (fφ x))) =
      fun x => [(2, 0)] ++ ltlToTokens (fφ x) := by
    funext x; simp
  rw [heq]
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [(2, 0)]) hφ

private theorem computableInPolyTime_tokNext {α : Type} {encIn : α ↪ List Bool}
    {fφ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.next (fφ x))) encIn encTokList := by
  have heq : (fun x => ltlToTokens (LTL.next (fφ x))) =
      fun x => [(4, 0)] ++ ltlToTokens (fφ x) := by
    funext x; simp
  rw [heq]
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [(4, 0)]) hφ

private theorem computableInPolyTime_tokOr {α : Type} {encIn : α ↪ List Bool}
    {fφ fψ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList)
    (hψ : ComputableInPolyTime (fun x => ltlToTokens (fψ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.or (fφ x) (fψ x))) encIn encTokList := by
  have heq : (fun x => ltlToTokens (LTL.or (fφ x) (fψ x))) =
      fun x => [(3, 0)] ++ (ltlToTokens (fφ x) ++ ltlToTokens (fψ x)) := by
    funext x; simp
  rw [heq]
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [(3, 0)])
    (ComputableInPolyTime.listAppend' hφ hψ)

private theorem computableInPolyTime_tokUnt {α : Type} {encIn : α ↪ List Bool}
    {fφ fψ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList)
    (hψ : ComputableInPolyTime (fun x => ltlToTokens (fψ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.unt (fφ x) (fψ x))) encIn encTokList := by
  have heq : (fun x => ltlToTokens (LTL.unt (fφ x) (fψ x))) =
      fun x => [(5, 0)] ++ (ltlToTokens (fφ x) ++ ltlToTokens (fψ x)) := by
    funext x; simp
  rw [heq]
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [(5, 0)])
    (ComputableInPolyTime.listAppend' hφ hψ)

private theorem computableInPolyTime_tokAnd {α : Type} {encIn : α ↪ List Bool}
    {fφ fψ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList)
    (hψ : ComputableInPolyTime (fun x => ltlToTokens (fψ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.and (fφ x) (fψ x))) encIn encTokList :=
  computableInPolyTime_tokNeg
    (computableInPolyTime_tokOr (computableInPolyTime_tokNeg hφ) (computableInPolyTime_tokNeg hψ))

private theorem computableInPolyTime_tokImp {α : Type} {encIn : α ↪ List Bool}
    {fφ fψ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList)
    (hψ : ComputableInPolyTime (fun x => ltlToTokens (fψ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.imp (fφ x) (fψ x))) encIn encTokList :=
  computableInPolyTime_tokOr (computableInPolyTime_tokNeg hφ) hψ

private theorem computableInPolyTime_tokIff {α : Type} {encIn : α ↪ List Bool}
    {fφ fψ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList)
    (hψ : ComputableInPolyTime (fun x => ltlToTokens (fψ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.iff (fφ x) (fψ x))) encIn encTokList :=
  computableInPolyTime_tokAnd (computableInPolyTime_tokImp hφ hψ)
    (computableInPolyTime_tokImp hψ hφ)

private theorem computableInPolyTime_tokEventually {α : Type} {encIn : α ↪ List Bool}
    {fφ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.eventually (fφ x))) encIn encTokList :=
  computableInPolyTime_tokUnt
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encTokList) (ltlToTokens .top)) hφ

private theorem computableInPolyTime_tokAlways {α : Type} {encIn : α ↪ List Bool}
    {fφ : α → LTL ℕ}
    (hφ : ComputableInPolyTime (fun x => ltlToTokens (fφ x)) encIn encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.always (fφ x))) encIn encTokList :=
  computableInPolyTime_tokNeg
    (computableInPolyTime_tokEventually (computableInPolyTime_tokNeg hφ))

private theorem computableInPolyTime_tokVar {α : Type} {encIn : α ↪ List Bool}
    {fp : α → ℕ} (hp : ComputableInPolyTime fp encIn encUnary) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.var (fp x))) encIn encTokList := by
  have heq : (fun x => ltlToTokens (LTL.var (fp x))) = fun x => [(1, fp x)] := by
    funext x; simp
  rw [heq]
  exact ComputableInPolyTime.cons' ((ComputableInPolyTime.const 1).prod hp)
    (ComputableInPolyTime.const [])

private theorem computableInPolyTime_tokBigAndMap {α β : Type}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {fl : α → List β} {f : α → β → LTL ℕ}
    (hl : ComputableInPolyTime fl encIn (encList encB))
    (hf : ComputableInPolyTime (fun p : α × β => ltlToTokens (f p.1 p.2))
      (encPair encIn encB) encTokList) :
    ComputableInPolyTime (fun x => ltlToTokens (LTL.bigAnd ((fl x).map (f x))))
      encIn encTokList := by
  have heq : (fun x => ltlToTokens (LTL.bigAnd ((fl x).map (f x)))) =
      fun x => ((fl x).flatMap fun b =>
        [(2, 0), (3, 0), (2, 0)] ++ ltlToTokens (f x b) ++ [(2, 0)]) ++ [(0, 0)] := by
    funext x
    rw [ltlToTokens_bigAnd, List.flatMap_map]
  rw [heq]
  have hbody : ComputableInPolyTime
      (fun p : α × β => [(2, 0), (3, 0), (2, 0)] ++ ltlToTokens (f p.1 p.2) ++ [(2, 0)])
      (encPair encIn encB) encTokList :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [(2, 0), (3, 0), (2, 0)]) hf)
      (ComputableInPolyTime.const [(2, 0)])
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.flatMapWithInput hl hbody)
    (ComputableInPolyTime.const [(0, 0)])

private theorem computableInPolyTime_tokAtTarget (k : ℕ) :
    ComputableInPolyTime (fun m : ℕ => ltlToTokens (ltlAtTarget k m)) encUnary encTokList := by
  simp_rw [ltlAtTarget_eq]
  refine computableInPolyTime_tokBigAndMap ComputableInPolyTime.range ?_
  have hj := ComputableInPolyTime.snd encUnary encUnary
  have hj1 := ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1)
  have hlhs := computableInPolyTime_tokNextPow hj1
    (ComputableInPolyTime.const (ltlToTokens (.var propAddrBit)))
  have hrhs := computableInPolyTime_tokEventually
    (computableInPolyTime_tokVar
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (5 + 9 * k)) hj))
  exact computableInPolyTime_tokIff hlhs hrhs

private theorem computableInPolyTime_tokIncCounter :
    ComputableInPolyTime (fun m : ℕ => ltlToTokens (ltlIncCounter m)) encUnary encTokList := by
  simp_rw [ltlIncCounter_eq]
  have hprem := computableInPolyTime_tokAnd
    (ComputableInPolyTime.const (ltlToTokens (.var propCellStart)))
    (computableInPolyTime_tokNeg
      (computableInPolyTime_tokNextPow ComputableInPolyTime.id'
        (ComputableInPolyTime.const (ltlToTokens (.var propIsLastCell)))))
  have hconc : ComputableInPolyTime
      (fun m : ℕ => ltlToTokens (LTL.bigAnd <| (List.range m).map fun j =>
        LTL.iff (LTL.nextPow (m + 3 + j) (.var propAddrBit))
          (LTL.nextPow (j + 1) (.var propExpNextBit))))
      encUnary encTokList := by
    refine computableInPolyTime_tokBigAndMap ComputableInPolyTime.range ?_
    have hm := ComputableInPolyTime.fst encUnary encUnary
    have hj := ComputableInPolyTime.snd encUnary encUnary
    have hm3j := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 3)) hj
    have hj1 := ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1)
    exact computableInPolyTime_tokIff
      (computableInPolyTime_tokNextPow hm3j
        (ComputableInPolyTime.const (ltlToTokens (.var propAddrBit))))
      (computableInPolyTime_tokNextPow hj1
        (ComputableInPolyTime.const (ltlToTokens (.var propExpNextBit))))
  exact computableInPolyTime_tokAlways (computableInPolyTime_tokImp hprem hconc)

private theorem computableInPolyTime_tokNextTargetMatches (k : ℕ) {fψ : ℕ → LTL ℕ}
    (hψ : ComputableInPolyTime (fun m => ltlToTokens (fψ m)) encUnary encTokList) :
    ComputableInPolyTime (fun m => ltlToTokens (ltlNextTargetMatches k m (fψ m)))
      encUnary encTokList := by
  simp_rw [ltlNextTargetMatches_eq]
  have hcs := ComputableInPolyTime.const (encIn := encUnary) (encOut := encTokList)
    (ltlToTokens (.var propCellStart))
  have hat := computableInPolyTime_tokAtTarget k
  have hacc := ComputableInPolyTime.const (encIn := encUnary) (encOut := encTokList)
    (ltlToTokens (.var propAccepted))
  exact computableInPolyTime_tokNext
    (computableInPolyTime_tokUnt
      (computableInPolyTime_tokNeg (computableInPolyTime_tokAnd hcs hat))
      (computableInPolyTime_tokOr hacc
        (computableInPolyTime_tokAnd hcs (computableInPolyTime_tokAnd hat hψ))))

private theorem computableInPolyTime_tokTapeConsistent (k : ℕ) (r : Fin k) :
    ComputableInPolyTime (fun m : ℕ => ltlToTokens (ltlTapeConsistent k m r))
      encUnary encTokList := by
  have hm1 := ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1)
  have h2m3 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
    (ComputableInPolyTime.const 3)
  have hemit : ∀ φ : LTL ℕ,
      ComputableInPolyTime (fun m : ℕ => ltlToTokens (LTL.nextPow (m + 1) φ))
        encUnary encTokList := fun φ =>
    computableInPolyTime_tokNextPow hm1 (ComputableInPolyTime.const (ltlToTokens φ))
  have hnextEmit : ∀ φ : LTL ℕ,
      ComputableInPolyTime (fun m : ℕ => ltlToTokens (LTL.nextPow (2 * m + 3) φ))
        encUnary encTokList := fun φ =>
    computableInPolyTime_tokNextPow h2m3 (ComputableInPolyTime.const (ltlToTokens φ))
  have hsym : ∀ s : Option Bool,
      ComputableInPolyTime
        (fun m : ℕ => ltlToTokens (LTL.imp (LTL.nextPow (m + 1) (.var (propExpSymIs r s)))
          (ltlNextTargetMatches k m (LTL.nextPow (m + 1) (.var (propSymIs r s))))))
        encUnary encTokList := fun s =>
    computableInPolyTime_tokImp (hemit (.var (propExpSymIs r s)))
      (computableInPolyTime_tokNextTargetMatches k (hemit (.var (propSymIs r s))))
  have hfHeadPos := computableInPolyTime_tokImp
    (computableInPolyTime_tokAnd (hemit (LTL.neg (.var (propDirIsNeg r))))
      (hemit (.var (propExpHeadLocal r))))
    (computableInPolyTime_tokNextTargetMatches k (hemit (.var (propHeadAt r))))
  have hfHeadNeg := computableInPolyTime_tokImp
    (computableInPolyTime_tokAnd (hemit (LTL.neg (.var (propDirIsNeg r))))
      (hemit (LTL.neg (.var (propExpHeadLocal r)))))
    (computableInPolyTime_tokNextTargetMatches k (hemit (LTL.neg (.var (propHeadAt r)))))
  have hfLeftLast := computableInPolyTime_tokImp
    (computableInPolyTime_tokAnd (hemit (.var (propDirIsNeg r)))
      (hemit (.var propIsLastCell)))
    (computableInPolyTime_tokNextTargetMatches k (hemit (LTL.neg (.var (propHeadAt r)))))
  have hfLeftTrue := computableInPolyTime_tokImp
    (computableInPolyTime_tokAnd
      (computableInPolyTime_tokAnd (hemit (.var (propDirIsNeg r)))
        (hemit (LTL.neg (.var propIsLastCell))))
      (hnextEmit (.var (propHeadAt r))))
    (computableInPolyTime_tokNextTargetMatches k (hemit (.var (propHeadAt r))))
  have hfLeftFalse := computableInPolyTime_tokImp
    (computableInPolyTime_tokAnd
      (computableInPolyTime_tokAnd (hemit (.var (propDirIsNeg r)))
        (hemit (LTL.neg (.var propIsLastCell))))
      (hnextEmit (LTL.neg (.var (propHeadAt r)))))
    (computableInPolyTime_tokNextTargetMatches k (hemit (LTL.neg (.var (propHeadAt r)))))
  have hgoal :=
    computableInPolyTime_tokAnd (hsym none)
      (computableInPolyTime_tokAnd (hsym (some false))
        (computableInPolyTime_tokAnd (hsym (some true))
          (computableInPolyTime_tokAnd hfHeadPos
            (computableInPolyTime_tokAnd hfHeadNeg
              (computableInPolyTime_tokAnd hfLeftLast
                (computableInPolyTime_tokAnd hfLeftTrue
                  (computableInPolyTime_tokAnd hfLeftFalse
                    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encTokList)
                      (ltlToTokens .top)))))))))
  simpa only [ltlTapeConsistent_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    LTL.bigAnd_cons, LTL.bigAnd_nil] using hgoal

private theorem computableInPolyTime_tokBigAndFin {k : ℕ} {f : Fin k → ℕ → LTL ℕ}
    (hf : ∀ r : Fin k, ComputableInPolyTime (fun m => ltlToTokens (f r m)) encUnary encTokList) :
    ComputableInPolyTime (fun m => ltlToTokens (LTL.bigAnd ((List.finRange k).map fun r => f r m)))
      encUnary encTokList := by
  have heq : (fun m => ltlToTokens (LTL.bigAnd ((List.finRange k).map fun r => f r m))) =
      fun m => ((List.finRange k).flatMap fun r =>
        [(2, 0), (3, 0), (2, 0)] ++ ltlToTokens (f r m) ++ [(2, 0)]) ++ [(0, 0)] := by
    funext m
    rw [ltlToTokens_bigAnd, List.flatMap_map]
  rw [heq]
  refine ComputableInPolyTime.listAppend' ?_ (ComputableInPolyTime.const [(0, 0)])
  refine ComputableInPolyTime.flatMapConst (List.finRange k) fun r _ => ?_
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [(2, 0), (3, 0), (2, 0)]) (hf r))
    (ComputableInPolyTime.const [(2, 0)])

private theorem computableInPolyTime_atmWinFormula (k : ℕ) :
    ComputableInPolyTime (atmWinFormula k) encUnary encLTLNat := by
  apply computableInPolyTime_ltlOfTokens
  simp_rw [atmWinFormula_eq, ltlMemConsistent_eq]
  refine computableInPolyTime_tokAnd
    (computableInPolyTime_tokEventually
      (ComputableInPolyTime.const (ltlToTokens (.var propAccepted))))
    (computableInPolyTime_tokAnd computableInPolyTime_tokIncCounter ?_)
  refine computableInPolyTime_tokAlways (computableInPolyTime_tokImp
    (computableInPolyTime_tokAnd
      (ComputableInPolyTime.const (ltlToTokens (.var propCellStart)))
      (computableInPolyTime_tokAtTarget k)) ?_)
  exact computableInPolyTime_tokBigAndFin (computableInPolyTime_tokTapeConsistent k)

private def atmTransRow {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (initCoreIdx : ℕ) (par : List Bool × ℕ × ℕ) (sIdx : ℕ) : List ℕ :=
  (List.range (2 * Fintype.card (SysAct k))).map fun aIdx =>
    atmTransCell atm eCore eAct1 initCoreIdx (par.1, par.2.1, par.2.2, sIdx) aIdx

private theorem computableInPolyTime_atmTransRow {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (initCoreIdx : ℕ) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ × ℕ) × ℕ => atmTransRow atm eCore eAct1 initCoreIdx q.1 q.2)
      (encPair (encPair encBits (encPair encUnary encUnary)) encUnary)
      (encList encUnary) := by
  let eTrPar := encPair encBits (encPair encUnary encUnary)
  have htrRowPar : ComputableInPolyTime
      (fun q : (List Bool × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1, q.1.2.2, q.2))
      (encPair eTrPar encUnary)
      (encPair encBits (encPair encUnary (encPair encUnary encUnary))) :=
    ((ComputableInPolyTime.fst encBits _).comp (ComputableInPolyTime.fst eTrPar encUnary)).prod
      (((ComputableInPolyTime.fst encUnary encUnary).comp
          ((ComputableInPolyTime.snd encBits _).comp
            (ComputableInPolyTime.fst eTrPar encUnary))).prod
        (((ComputableInPolyTime.snd encUnary encUnary).comp
            ((ComputableInPolyTime.snd encBits _).comp
              (ComputableInPolyTime.fst eTrPar encUnary))).prod
          (ComputableInPolyTime.snd eTrPar encUnary)))
  unfold atmTransRow
  exact ComputableInPolyTime.mapWith
    (computableInPolyTime_atmTransCell atm eCore eAct1 initCoreIdx)
    htrRowPar
    (ComputableInPolyTime.const (List.range (2 * Fintype.card (SysAct k))))

private def atmLabelRow {k : ℕ} {Q : Type} [Fintype Q]
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (initCoreIdx : ℕ) (par : ℕ × ℕ) (sIdx : ℕ) : List Bool :=
  (List.range (5 + 9 * k + par.2)).map fun p =>
    atmLabelBit eCore initCoreIdx (par.1, par.2, sIdx) p

private theorem computableInPolyTime_atmLabelRow {k : ℕ} {Q : Type} [Fintype Q]
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (initCoreIdx : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => atmLabelRow eCore initCoreIdx q.1 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encBits := by
  let eLabPar := encPair encUnary encUnary
  let eQ := encPair eLabPar encUnary
  have hlabRowPar : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.1.2, q.2))
      eQ (encPair encUnary (encPair encUnary encUnary)) :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.fst eLabPar encUnary)).prod
      (((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.fst eLabPar encUnary)).prod
        (ComputableInPolyTime.snd eLabPar encUnary))
  have hlabRng : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => List.range (5 + 9 * k + q.1.2))
      eQ (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (5 + 9 * k))
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.fst eLabPar encUnary)))
  unfold atmLabelRow
  exact ComputableInPolyTime.mapToBitsWithInput hlabRng
    ((computableInPolyTime_atmLabelBit eCore initCoreIdx).comp
      ((hlabRowPar.comp (ComputableInPolyTime.fst eQ encUnary)).prod
        (ComputableInPolyTime.snd eQ encUnary)))

/-- **Polynomial-time computability of the `AEXPSPACE` → 2-player LTL synthesis reduction**. -/
theorem computableInPolyTime_atmToTwoPlayerGame {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) :
    ComputableInPolyTime (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂)
      encBits encTwoPlayerGame := by
  let Ncore := Fintype.card (CoreState k Q)
  let Nact1 := Fintype.card (SysAct k)
  let initCoreIdx := (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val
  have hn : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hm := computableInPolyTime_atmAddrBits deg c₁ c₂
  have hnumStates : ComputableInPolyTime
      (fun w : List Bool => Ncore * (w.length + 2) * (atmAddrBits deg c₁ c₂ w.length + 2))
      encBits encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const Ncore)
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2))
  have hS := ComputableInPolyTime.unary_sub.comp (hnumStates.prod (ComputableInPolyTime.const 1))
  have hnumProps : ComputableInPolyTime
      (fun w : List Bool => 5 + 9 * k + atmAddrBits deg c₁ c₂ w.length) encBits encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (5 + 9 * k)) hm
  have hP := ComputableInPolyTime.unary_sub.comp (hnumProps.prod (ComputableInPolyTime.const 1))
  have hA1 := ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) (Nact1 - 1)
  have hA2 := ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) 1
  have htrPar : ComputableInPolyTime
      (fun w : List Bool => (w, atmAddrBits deg c₁ c₂ w.length, w.length))
      encBits (encPair encBits (encPair encUnary encUnary)) :=
    ComputableInPolyTime.id'.prod (hm.prod hn)
  have hTr0 := ComputableInPolyTime.mapWith
    (computableInPolyTime_atmTransRow atm eCore eAct1 initCoreIdx)
    htrPar (ComputableInPolyTime.range.comp hnumStates)
  have hTr : ComputableInPolyTime
      (fun w : List Bool =>
        (List.range (Ncore * (w.length + 2) * (atmAddrBits deg c₁ c₂ w.length + 2))).map
          fun sIdx => (List.range (2 * Nact1)).map fun aIdx =>
            atmTransCell atm eCore eAct1 initCoreIdx
              (w, atmAddrBits deg c₁ c₂ w.length, w.length, sIdx) aIdx)
      encBits (encList (encList encUnary)) := by
    simpa only [atmTransRow, Function.comp_def] using hTr0
  have hlabPar : ComputableInPolyTime
      (fun w : List Bool => (w.length, atmAddrBits deg c₁ c₂ w.length))
      encBits (encPair encUnary encUnary) := hn.prod hm
  have hLab0 := ComputableInPolyTime.mapWith
    (computableInPolyTime_atmLabelRow eCore initCoreIdx)
    hlabPar (ComputableInPolyTime.range.comp hnumStates)
  have hLab : ComputableInPolyTime
      (fun w : List Bool =>
        (List.range (Ncore * (w.length + 2) * (atmAddrBits deg c₁ c₂ w.length + 2))).map
          fun sIdx => (List.range (5 + 9 * k + atmAddrBits deg c₁ c₂ w.length)).map fun p =>
            atmLabelBit eCore initCoreIdx
              (w.length, atmAddrBits deg c₁ c₂ w.length, sIdx) p)
      encBits (encList encBits) := by
    simpa only [atmLabelRow, Function.comp_def] using hLab0
  have hGoal : ComputableInPolyTime
      (fun w : List Bool => atmWinFormula k (atmAddrBits deg c₁ c₂ w.length))
      encBits encLTLNat :=
    (computableInPolyTime_atmWinFormula k).comp hm
  have hmk := computableInPolyTime_mkTwoPlayerGame hS hP hA1 hA2 hTr hLab hGoal
  convert hmk using 1
  exact funext fun w => atmToTwoPlayerGame_eq atm eCore eAct1 deg c₁ c₂ w

end

end Papers.arxiv_2307_05076
