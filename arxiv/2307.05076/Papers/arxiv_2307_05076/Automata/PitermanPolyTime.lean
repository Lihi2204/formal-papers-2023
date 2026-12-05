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

public import Papers.arxiv_2307_05076.Automata.PolyTimeHelpers
import Papers.arxiv_2307_05076.Automata.PitermanStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Executable Polynomial-Time Piterman NBW-to-DPW Determinizer

Provides the concrete flat-table Piterman determinizer `rawNBWToRawDPW`, proves exact agreement
with `nbwToDPW` whenever the unary budget satisfies `pitermanNumStates R.numStates ≤ M`, and
establishes deterministic polynomial-time computability in `(A, R)` and unary budget `M`.

## Main definitions

* `Papers.arxiv_2307_05076.rawNBWToRawDPW`: executable Piterman NBW-to-DPW builder.

## Main results

* `Papers.arxiv_2307_05076.rawNBWToRawDPW_toDPW`: exact agreement with `nbwToDPW`.
* `Papers.arxiv_2307_05076.computableInPolyTime_rawNBWToRawDPW`: polytime computability.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

private lemma fin_val_eq_of_heq_dpw {n m : ℕ} {a : Fin n} {b : Fin m}
    (h : n = m) (hab : a ≍ b) : a.val = b.val := by
  cases h; cases hab; rfl

private lemma map_val_finRange (N : ℕ) : (List.finRange N).map Fin.val = List.range N :=
  List.ext_getElem (by simp) fun i hi _ => by simp

/-! ### Flat List-Based Piterman Step Functions -/

private abbrev TreeRep : Type := ℕ × List ℕ × List ℕ
private abbrev eTree : TreeRep ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encList encUnary))

private def rawUnpackTree (N idx : ℕ) : TreeRep :=
  let rest := idx / (2 * N + 2)
  let k := rest % (N + 1)
  let rest₁ := rest / (N + 1)
  let parList := unpackDigits (N + 1) N rest₁
  let rest₂ := (fun x => x / (N + 1))^[N] rest₁
  let locList := unpackDigits (N + 1) N rest₂
  (k, parList, locList)

private def rawIsAncList (parList : List ℕ) (bound u v : ℕ) : Bool :=
  ((fun cur =>
    if cur == u then u else if cur < bound then parList.getD cur bound else bound)^[bound] v) == u

private def rawPar1List (N : ℕ) (tr : TreeRep) : List ℕ :=
  (List.range (2 * tr.1)).map fun x =>
    if x == 0 then 2 * N else if x < tr.1 then tr.2.1.getD x N else x - tr.1

private def rawInLab (N : ℕ) (tr : TreeRep) (x q : ℕ) : Bool :=
  decide (x < tr.1) && rawIsAncList tr.2.1 tr.1 x (tr.2.2.getD q N)

private def rawInL1 (R : RawNBW) (tr : TreeRep) (a x q' : ℕ) : Bool :=
  if x < tr.1 then
    (List.range R.numStates).any fun q =>
      rawInLab R.numStates tr x q && ((R.step.getD q []).getD a []).getD q' false
  else if x < 2 * tr.1 then
    R.accept.getD q' false &&
      (List.range R.numStates).any fun q =>
        rawInLab R.numStates tr (x - tr.1) q && ((R.step.getD q []).getD a []).getD q' false
  else false

private def rawFirstChild (R : RawNBW) (tr : TreeRep) (par1List : List ℕ)
    (a q' cur : ℕ) : ℕ :=
  ((List.range (2 * tr.1)).find? fun c =>
    (par1List.getD c (2 * R.numStates) == cur) && rawInL1 R tr a c q').getD cur

private def rawLoc2 (R : RawNBW) (tr : TreeRep) (par1List : List ℕ) (a q' : ℕ) : ℕ :=
  if 0 < tr.1 && rawInL1 R tr a 0 q' then
    (rawFirstChild R tr par1List a q')^[R.numStates] 0
  else 2 * R.numStates

private def rawGreen (N k : ℕ) (par1List loc2List : List ℕ) (x : ℕ) : Bool :=
  decide (x < 2 * k) &&
    (List.range N).any (fun q' => rawIsAncList par1List (2 * k) x (loc2List.getD q' (2 * N))) &&
    (List.range N).all (fun q' => loc2List.getD q' (2 * N) != x)

private def rawLoc3 (N k : ℕ) (par1List loc2List : List ℕ) (greenList : List Bool)
    (q' : ℕ) : ℕ :=
  let v := loc2List.getD q' (2 * N)
  if v < 2 * k then
    ((List.range (2 * k)).find? fun x =>
      rawIsAncList par1List (2 * k) x v && greenList.getD x false).getD v
  else 2 * N

private def rawAlive (N k : ℕ) (loc3List : List ℕ) (x : ℕ) : Bool :=
  decide (x < 2 * k) &&
    (List.range N).any (fun q' => loc3List.getD q' (2 * N) == x)

private def rawPitermanStep (R : RawNBW) (M idx a : ℕ) : ℕ :=
  let N := R.numStates
  let tr := rawUnpackTree N idx
  let k := tr.1
  let par1List := rawPar1List N tr
  let loc2List := (List.range N).map (fun q' => rawLoc2 R tr par1List a q')
  let greenList := (List.range (2 * k)).map (fun x => rawGreen N k par1List loc2List x)
  let loc3List := (List.range N).map (fun q' => rawLoc3 N k par1List loc2List greenList q')
  let aliveList := (List.range (2 * k)).map (fun x => rawAlive N k loc3List x)
  let rankList := (List.range (2 * k + 1)).map fun x =>
    ((List.range x).filter (fun y => aliveList.getD y false)).length
  let k' := rankList.getD (2 * k) 0
  let e := ((List.range k).find? (fun v => !(aliveList.getD v false))).getD N
  let f := ((List.range k).find?
    (fun v => aliveList.getD v false && greenList.getD v false)).getD N
  let prio' := min (2 * e + 1) (2 * f + 2)
  let par' := (List.range N).map fun v' =>
    if 0 < v' && v' < k' then
      let x := ((List.range (2 * k)).find?
        (fun y => aliveList.getD y false && (rankList.getD y 0 == v'))).getD (2 * N)
      rankList.getD (par1List.getD x (2 * N)) k'
    else N
  let loc' := (List.range N).map fun q' =>
    let v := loc3List.getD q' (2 * N)
    if v < 2 * k then rankList.getD v k' else N
  min (prio' + (2 * N + 2) * packDigitsBounded (N + 1) M (k' :: par' ++ loc')) M

private def rawPitermanInit (R : RawNBW) (M : ℕ) : ℕ :=
  let N := R.numStates
  let hasInit := (List.range N).any (fun q => R.init.getD q false)
  let k₀ := if hasInit then 1 else 0
  let par₀ := List.replicate N N
  let loc₀ := (List.range N).map (fun q => if R.init.getD q false then 0 else N)
  min ((2 * N + 1) + (2 * N + 2) * packDigitsBounded (N + 1) M (k₀ :: par₀ ++ loc₀)) M

/-- Executable Piterman NBW-to-DPW builder taking alphabet size `A`, `R : RawNBW`, and unary
budget `M`. -/
def rawNBWToRawDPW (A : ℕ) (R : RawNBW) (M : ℕ) : RawDPW :=
  let N := R.numStates
  let numS := min ((2 * N + 2) * powBounded (N + 1) (2 * N + 1) M) M
  { numStates := numS
    init := rawPitermanInit R M
    step := (List.range numS).map fun idx => (List.range A).map fun a => rawPitermanStep R M idx a
    prio := (List.range numS).map fun idx => idx % (2 * N + 2) }

/-! ### Exact Agreement with `nbwToDPW` -/

private lemma range_any_eq_finRange_any (N : ℕ) (p : ℕ → Bool) :
    (List.range N).any p = (List.finRange N).any (fun q => p q.val) := by
  rw [← map_val_finRange N, List.any_map]; rfl

private lemma range_all_eq_finRange_all (N : ℕ) (p : ℕ → Bool) :
    (List.range N).all p = (List.finRange N).all (fun q => p q.val) := by
  rw [← map_val_finRange N, List.all_map]; rfl

private lemma rawIsAncList_eq_isAncFn {parList : List ℕ} {par : ℕ → ℕ} {bound u v : ℕ}
    (hagree : ∀ x < bound, parList.getD x bound = par x) :
    rawIsAncList parList bound u v = isAncFn par bound u v := by
  unfold rawIsAncList
  rw [isAncFn_eq]
  congr 1
  have hstep : ∀ x,
      (if x == u then u else if x < bound then parList.getD x bound else bound) =
        isAncStep par bound u x := by
    intro x; rw [isAncStep_eq]
    split_ifs with h1 h2
    · rfl
    · exact hagree x h2
    · rfl
  have hf :
      (fun cur => if cur == u then u else if cur < bound then parList.getD cur bound else bound) =
      isAncStep par bound u := funext hstep
  rw [hf]

private lemma rawPitermanInit_eq (A : ℕ) (R : RawNBW) {M : ℕ}
    (hM : pitermanNumStates R.numStates ≤ M) :
    rawPitermanInit R M = packPiterman (pitermanInit (R.toNBW A)) := by
  have hhas : (List.range R.numStates).any (fun q => R.init.getD q false) =
      (List.finRange R.numStates).any (fun q => (R.toNBW A).init q) := by
    rw [range_any_eq_finRange_any]; rfl
  have hpar : List.replicate R.numStates R.numStates =
      (List.finRange (R.toNBW A).numStates).map (pitermanInit (R.toNBW A)).parent := by
    apply List.ext_getElem
    · simp [RawNBW.toNBW_numStates]
    · intro i hi _
      rw [List.getElem_replicate, List.getElem_map, List.getElem_finRange, pitermanInit_parent,
        RawNBW.toNBW_numStates]
  have hloc : (List.range R.numStates).map
        (fun q => if R.init.getD q false then 0 else R.numStates) =
      (List.finRange (R.toNBW A).numStates).map (pitermanInit (R.toNBW A)).loc := by
    apply List.ext_getElem
    · simp [RawNBW.toNBW_numStates]
    · intro i hi _
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_finRange,
        pitermanInit_loc, RawNBW.toNBW_init]
      simp only [Fin.val_cast]
      rfl
  unfold rawPitermanInit
  rw [packPiterman_eq]
  dsimp only
  rw [hhas, hpar, hloc]
  set ds := (pitermanInit (R.toNBW A)).k ::
    (List.finRange (R.toNBW A).numStates).map (pitermanInit (R.toNBW A)).parent ++
    (List.finRange (R.toNBW A).numStates).map (pitermanInit (R.toNBW A)).loc
  have hbdd := (pitermanInit_valid (R.toNBW A)).bounded
  have hds : ∀ d ∈ ds, d < R.numStates + 1 := by
    intro d hd
    simp only [ds, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hd
    rcases hd with rfl | ⟨v, rfl⟩ | ⟨q, rfl⟩
    · have := hbdd.1; simpa [RawNBW.toNBW_numStates] using Nat.lt_succ_of_le this
    · have := hbdd.2.1 v; simpa [RawNBW.toNBW_numStates] using Nat.lt_succ_of_le this
    · have := hbdd.2.2.1 q; simpa [RawNBW.toNBW_numStates] using Nat.lt_succ_of_le this
  have hlen : ds.length = 2 * R.numStates + 1 := by
    simp only [ds, List.cons_append, List.length_cons, List.length_append, List.length_map,
      List.length_finRange, RawNBW.toNBW_numStates]
    omega
  have hpowM : (R.numStates + 1) ^ ds.length ≤ M := by
    rw [hlen]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * R.numStates + 2)).trans hM
  change min ((2 * R.numStates + 1) +
      (2 * R.numStates + 2) * packDigitsBounded (R.numStates + 1) M ds) M =
    (pitermanInit (R.toNBW A)).prio + (2 * (R.toNBW A).numStates + 2) *
      packDigits ((R.toNBW A).numStates + 1) ds
  rw [packDigitsBounded_eq hds hpowM]
  have hlt : packPiterman (pitermanInit (R.toNBW A)) < pitermanNumStates R.numStates :=
    packPiterman_lt hbdd
  exact Nat.min_eq_left (by rw [packPiterman_eq] at hlt; exact (le_of_lt hlt).trans hM)

private lemma rawPitermanStep_eq (A : ℕ) (R : RawNBW) {M : ℕ}
    (hM : pitermanNumStates R.numStates ≤ M) (idx : ℕ) (a : Fin A) :
    rawPitermanStep R M idx a =
      packPiterman (pitermanStep (R.toNBW A) (unpackPiterman R.numStates idx) a) := by
  let B := R.toNBW A
  let T : PitermanTree B.numStates := unpackPiterman B.numStates idx
  let tr := rawUnpackTree R.numStates idx
  have hTbdd : T.Bounded := unpackPiterman_bounded B.numStates idx
  have hkLe : T.k ≤ R.numStates := hTbdd.1
  have htrK : tr.1 = T.k := rfl
  have htrPar : ∀ x < R.numStates, tr.2.1.getD x R.numStates = T.parFn x := by
    intro x hx
    rw [PitermanTree.parFn_eq]
    simp [hx, T, unpackPiterman_parent, tr, rawUnpackTree, B, RawNBW.toNBW_numStates]
  have htrLoc : ∀ q : Fin B.numStates, tr.2.2.getD q.val R.numStates = T.loc q := fun _ => rfl
  have hparAgree : ∀ x < T.k, tr.2.1.getD x T.k = T.parFn x := by
    intro x hx
    have hxN : x < R.numStates := lt_of_lt_of_le hx hkLe
    have hlen : tr.2.1.length = R.numStates := unpackDigits_length (R.numStates + 1) R.numStates _
    have h1 : tr.2.1.getD x T.k = tr.2.1.getD x R.numStates := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : x < tr.2.1.length)]
    rw [h1, htrPar x hxN]
  have hinLab : ∀ x (q : Fin B.numStates), rawInLab R.numStates tr x q.val = T.inLabel x q := by
    intro x q
    unfold rawInLab
    rw [PitermanTree.inLabel_eq, htrK, htrLoc q, rawIsAncList_eq_isAncFn hparAgree]
  have hinL1 : ∀ x (q' : Fin B.numStates),
      rawInL1 R tr a.val x q'.val = pitInL1 B T a x q' := by
    intro x q'
    unfold rawInL1
    rw [pitInL1_eq, htrK]
    split_ifs with h1 h2
    · rw [range_any_eq_finRange_any]
      congr 1; funext q; rw [hinLab x q]; rfl
    · congr 1
      rw [range_any_eq_finRange_any]
      congr 1; funext q; rw [hinLab (x - T.k) q]; rfl
    · rfl
  let par1List := rawPar1List R.numStates tr
  have hpar1Get : ∀ x, par1List.getD x (2 * R.numStates) = pitPar1 T x := by
    intro x
    unfold par1List rawPar1List
    rw [pitPar1_eq, htrK]
    by_cases hx2k : x < 2 * T.k
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx2k,
        Option.map_some, Option.getD_some, beq_iff_eq]
      split_ifs with h0 h1
      · rfl
      · exact htrPar x (lt_of_lt_of_le h1 hkLe)
      · rfl
    · have hnone : (List.range (2 * T.k))[x]? = none :=
        List.getElem?_eq_none (by simp only [List.length_range]; omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hnone, Option.map_none,
        Option.getD_none, hx2k, ↓reduceIte]
      split_ifs with h0 h1
      · rfl
      · omega
      · rfl
  have hpar1Agree : ∀ x < 2 * T.k, par1List.getD x (2 * T.k) = pitPar1 T x := by
    intro x hx
    have hlen : par1List.length = 2 * T.k := by simp [par1List, rawPar1List, htrK]
    have h1 : par1List.getD x (2 * T.k) = par1List.getD x (2 * R.numStates) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : x < par1List.length)]
    rw [h1, hpar1Get x]
  have hanc1 : ∀ u v, rawIsAncList par1List (2 * T.k) u v = isAncFn (pitPar1 T) (2 * T.k) u v :=
    fun _ _ => rawIsAncList_eq_isAncFn hpar1Agree
  have hfc : ∀ (q' : Fin B.numStates) cur,
      rawFirstChild R tr par1List a.val q'.val cur = pitFirstChild B T a q' cur := by
    intro q' cur
    unfold rawFirstChild
    rw [pitFirstChild_eq, htrK]
    congr 1; congr 1; funext c
    rw [hpar1Get c, hinL1 c q']
  have hloc2 : ∀ (q' : Fin B.numStates),
      rawLoc2 R tr par1List a.val q'.val = pitLoc2 B T a q' := by
    intro q'
    unfold rawLoc2
    rw [pitLoc2_eq, htrK, hinL1 0 q']
    have hf : rawFirstChild R tr par1List a.val q'.val = pitFirstChild B T a q' :=
      funext (hfc q')
    rw [hf]
    by_cases h0 : 0 < T.k ∧ pitInL1 B T a 0 q' = true
    · simp only [h0, decide_true, Bool.and_self, ↓reduceIte]; rfl
    · simp only [h0, ↓reduceIte]
      by_cases hk0 : 0 < T.k
      · have hfalse : pitInL1 B T a 0 q' = false := by
          cases hl : pitInL1 B T a 0 q'
          · rfl
          · exact (h0 ⟨hk0, hl⟩).elim
        simp only [hk0, hfalse, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [hk0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
  let loc2List := (List.range R.numStates).map (fun q' => rawLoc2 R tr par1List a.val q')
  have hloc2Get : ∀ q' : Fin B.numStates,
      loc2List.getD q'.val (2 * R.numStates) = pitLoc2 B T a q' := by
    intro q'
    have hlt : q'.val < R.numStates := q'.isLt
    simp [loc2List, List.getD_eq_getElem?_getD, hlt, hloc2 q']
  have hgreen : ∀ x, rawGreen R.numStates T.k par1List loc2List x = pitGreen B T a x := by
    intro x
    unfold rawGreen
    rw [pitGreen_eq, pitNonempty2_eq]
    rw [range_any_eq_finRange_any, range_all_eq_finRange_all]
    congr 1
    · congr 1; congr 1; funext q'; rw [hloc2Get q', hanc1]
    · congr 1; funext q'; rw [hloc2Get q']
  let greenList := (List.range (2 * T.k)).map
    (fun x => rawGreen R.numStates T.k par1List loc2List x)
  have hgreenGet : ∀ x < 2 * T.k, greenList.getD x false = pitGreen B T a x := by
    intro x hx
    simp [greenList, List.getD_eq_getElem?_getD, hx, hgreen x]
  have hloc3 : ∀ q' : Fin B.numStates,
      rawLoc3 R.numStates T.k par1List loc2List greenList q'.val = pitLoc3 B T a q' := by
    intro q'
    unfold rawLoc3
    rw [pitLoc3_eq]
    dsimp only
    rw [hloc2Get q']
    split_ifs with hlt
    · congr 1
      apply List.find?_congr
      intro x hx
      rw [hanc1, hgreenGet x (List.mem_range.mp hx)]
    · rfl
  let loc3List := (List.range R.numStates).map
    (fun q' => rawLoc3 R.numStates T.k par1List loc2List greenList q')
  have hloc3Get : ∀ q' : Fin B.numStates,
      loc3List.getD q'.val (2 * R.numStates) = pitLoc3 B T a q' := by
    intro q'
    have hlt : q'.val < R.numStates := q'.isLt
    simp [loc3List, List.getD_eq_getElem?_getD, hlt, hloc3 q']
  have halive : ∀ x, rawAlive R.numStates T.k loc3List x = pitAlive B T a x := by
    intro x
    unfold rawAlive
    rw [pitAlive_eq]
    rw [range_any_eq_finRange_any]
    congr 1; congr 1; funext q'; rw [hloc3Get q']
  let aliveList := (List.range (2 * T.k)).map (fun x => rawAlive R.numStates T.k loc3List x)
  have haliveGet : ∀ x, aliveList.getD x false = pitAlive B T a x := by
    intro x
    by_cases hx : x < 2 * T.k
    · simp [aliveList, List.getD_eq_getElem?_getD, hx, halive x]
    · have hnone : (List.range (2 * T.k))[x]? = none :=
        List.getElem?_eq_none (by simp only [List.length_range]; omega)
      simp only [aliveList, List.getD_eq_getElem?_getD, List.getElem?_map, hnone,
        Option.map_none, Option.getD_none]
      rw [pitAlive_eq]; simp [hx]
  let rankList := (List.range (2 * T.k + 1)).map fun x =>
    ((List.range x).filter (fun y => aliveList.getD y false)).length
  have hrankEq : ∀ x, ((List.range x).filter (fun y => aliveList.getD y false)).length =
      pitRank B T a x := by
    intro x; rw [pitRank_eq]; congr 1; apply List.filter_congr; intro y _; exact haliveGet y
  have hrankGet : ∀ x d, x ≤ 2 * T.k → rankList.getD x d = pitRank B T a x := by
    intro x d hx
    simp only [rankList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : x < 2 * T.k + 1), Option.map_some, Option.getD_some]
    exact hrankEq x
  have hk'Eq : rankList.getD (2 * T.k) 0 = pitRank B T a (2 * T.k) := hrankGet _ 0 le_rfl
  have hrankGe : ∀ x, rankList.getD x (pitRank B T a (2 * T.k)) = pitRank B T a x := by
    intro x
    by_cases hx : x ≤ 2 * T.k
    · exact hrankGet x _ hx
    · have hnone : (List.range (2 * T.k + 1))[x]? = none :=
        List.getElem?_eq_none (by simp only [List.length_range]; omega)
      simp only [rankList, List.getD_eq_getElem?_getD, List.getElem?_map, hnone,
        Option.map_none, Option.getD_none]
      have hconst : ∀ m, pitRank B T a (2 * T.k + m) = pitRank B T a (2 * T.k) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hsucc := pitRank_succ B T a (2 * T.k + m)
          rw [← Nat.add_assoc, hsucc, ih]
          have hfalse : pitAlive B T a (2 * T.k + m) = false := by
            rw [pitAlive_eq]; simp [show ¬ (2 * T.k + m < 2 * T.k) by omega]
          simp [hfalse]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 * T.k ≤ x)
      exact (hconst m).symm
  have heEq : ((List.range T.k).find? (fun v => !(aliveList.getD v false))).getD R.numStates =
      pitE B T a := by
    rw [pitE_eq]; congr 1; apply List.find?_congr; intro v _; rw [haliveGet v]
  have hfEq : ((List.range T.k).find?
      (fun v => aliveList.getD v false && greenList.getD v false)).getD R.numStates =
      pitF B T a := by
    rw [pitF_eq]; congr 1; apply List.find?_congr; intro v hv
    rw [haliveGet v, hgreenGet v (by have := List.mem_range.mp hv; omega)]
  have hpar'Eq : ((List.range R.numStates).map fun v' =>
      if 0 < v' && v' < rankList.getD (2 * T.k) 0 then
        let x := ((List.range (2 * T.k)).find?
          (fun y => aliveList.getD y false && (rankList.getD y 0 == v'))).getD (2 * R.numStates)
        rankList.getD (par1List.getD x (2 * R.numStates)) (rankList.getD (2 * T.k) 0)
      else R.numStates) = (List.finRange B.numStates).map (pitermanStep B T a).parent := by
    apply List.ext_getElem
    · simp [B, RawNBW.toNBW_numStates]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, pitermanStep_parent,
        Fin.val_cast]
      rw [hk'Eq]
      by_cases hcond : 0 < i ∧ i < pitRank B T a (2 * T.k)
      · simp only [hcond.1, hcond.2, decide_true, Bool.and_self, ↓reduceIte, and_self]
        have hinv : ((List.range (2 * T.k)).find?
            (fun y => aliveList.getD y false && (rankList.getD y 0 == i))).getD (2 * R.numStates) =
            pitInvRank B T a i := by
          rw [pitInvRank_eq]; congr 1; apply List.find?_congr; intro y hy
          rw [haliveGet y, hrankGet y 0 (le_of_lt (List.mem_range.mp hy))]
        rw [hinv, hpar1Get, hrankGe]
      · have hbf : (decide (0 < i) && decide (i < pitRank B T a (2 * T.k))) = false := by
          by_cases h1 : 0 < i
          · have h2 : ¬ (i < pitRank B T a (2 * T.k)) := fun h => hcond ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        simp only [hcond, hbf, Bool.false_eq_true, ↓reduceIte]; rfl
  have hloc'Eq : ((List.range R.numStates).map fun q' =>
      let v := loc3List.getD q' (2 * R.numStates)
      if v < 2 * T.k then rankList.getD v (rankList.getD (2 * T.k) 0) else R.numStates) =
      (List.finRange B.numStates).map (pitermanStep B T a).loc := by
    apply List.ext_getElem
    · simp [B, RawNBW.toNBW_numStates]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, pitermanStep_loc]
      let qi : Fin B.numStates := ⟨i, by simpa [B, RawNBW.toNBW_numStates] using hi⟩
      rw [hk'Eq, hloc3Get qi]
      change (if pitLoc3 B T a qi < 2 * T.k then
          rankList.getD (pitLoc3 B T a qi) (pitRank B T a (2 * T.k)) else R.numStates) =
        if pitLoc3 B T a qi < 2 * T.k then pitRank B T a (pitLoc3 B T a qi) else R.numStates
      by_cases hlt : pitLoc3 B T a qi < 2 * T.k
      · simp only [hlt, ↓reduceIte]
        exact hrankGe _
      · simp only [hlt, ↓reduceIte]
  unfold rawPitermanStep
  change min ((min (2 * ((List.range T.k).find?
        (fun v => !(aliveList.getD v false))).getD R.numStates + 1)
      (2 * ((List.range T.k).find?
        (fun v => aliveList.getD v false && greenList.getD v false)).getD R.numStates + 2)) +
      (2 * R.numStates + 2) * packDigitsBounded (R.numStates + 1) M
        (rankList.getD (2 * T.k) 0 ::
          ((List.range R.numStates).map fun v' =>
            if 0 < v' && v' < rankList.getD (2 * T.k) 0 then
              let x := ((List.range (2 * T.k)).find?
                (fun y => aliveList.getD y false &&
                  (rankList.getD y 0 == v'))).getD (2 * R.numStates)
              rankList.getD (par1List.getD x (2 * R.numStates)) (rankList.getD (2 * T.k) 0)
            else R.numStates) ++
          ((List.range R.numStates).map fun q' =>
            let v := loc3List.getD q' (2 * R.numStates)
            if v < 2 * T.k then rankList.getD v (rankList.getD (2 * T.k) 0)
            else R.numStates))) M = _
  rw [heEq, hfEq, hpar'Eq, hloc'Eq, hk'Eq]
  have hSbdd := pitermanStep_bounded B T a hkLe
  set T' := pitermanStep B T a
  set ds := T'.k :: (List.finRange B.numStates).map T'.parent ++
    (List.finRange B.numStates).map T'.loc
  have hds : ∀ d ∈ ds, d < R.numStates + 1 := by
    intro d hd
    simp only [ds, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hd
    rcases hd with rfl | ⟨v, rfl⟩ | ⟨q, rfl⟩
    · have := hSbdd.1; simpa [B, RawNBW.toNBW_numStates] using Nat.lt_succ_of_le this
    · have := hSbdd.2.1 v; simpa [B, RawNBW.toNBW_numStates] using Nat.lt_succ_of_le this
    · have := hSbdd.2.2.1 q; simpa [B, RawNBW.toNBW_numStates] using Nat.lt_succ_of_le this
  have hlen : ds.length = 2 * R.numStates + 1 := by
    simp only [ds, List.cons_append, List.length_cons, List.length_append, List.length_map,
      List.length_finRange, B, RawNBW.toNBW_numStates]
    omega
  have hpowM : (R.numStates + 1) ^ ds.length ≤ M := by
    rw [hlen]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * R.numStates + 2)).trans hM
  change min (T'.prio + (2 * R.numStates + 2) * packDigitsBounded (R.numStates + 1) M ds) M =
    packPiterman T'
  rw [packDigitsBounded_eq hds hpowM]
  have hlt : packPiterman T' < pitermanNumStates R.numStates := packPiterman_lt hSbdd
  exact Nat.min_eq_left ((le_of_lt hlt).trans hM)

theorem rawNBWToRawDPW_numStates_eq (A : ℕ) (R : RawNBW) {M : ℕ}
    (hM : pitermanNumStates R.numStates ≤ M) :
    (rawNBWToRawDPW A R M).numStates = pitermanNumStates R.numStates := by
  unfold rawNBWToRawDPW
  dsimp only
  have hpowLe : (R.numStates + 1) ^ (2 * R.numStates + 1) ≤ M :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * R.numStates + 2)).trans hM
  rw [powBounded_eq (by omega) hpowLe]
  exact Nat.min_eq_left hM

theorem rawNBWToRawDPW_init_lt (A : ℕ) (R : RawNBW) {M : ℕ}
    (hM : pitermanNumStates R.numStates ≤ M) :
    (rawNBWToRawDPW A R M).init < (rawNBWToRawDPW A R M).numStates := by
  rw [rawNBWToRawDPW_numStates_eq A R hM]
  change rawPitermanInit R M < pitermanNumStates R.numStates
  rw [rawPitermanInit_eq A R hM]
  exact packPiterman_lt (pitermanInit_valid (R.toNBW A)).bounded

theorem rawNBWToRawDPW_toDPW (A : ℕ) (R : RawNBW) {M : ℕ}
    (hM : pitermanNumStates R.numStates ≤ M) :
    (rawNBWToRawDPW A R M).toDPW A (by
        rw [rawNBWToRawDPW_numStates_eq A R hM]; exact pitermanNumStates_pos R.numStates) =
      nbwToDPW (R.toNBW A) := by
  have hNum := rawNBWToRawDPW_numStates_eq A R hM
  set numS := min ((2 * R.numStates + 2) * powBounded (R.numStates + 1) (2 * R.numStates + 1) M) M
  have hNumS : numS = pitermanNumStates R.numStates := hNum
  apply DPW.ext
  · exact hNum
  · refine (Fin.heq_ext_iff hNum).mpr ?_
    change rawPitermanInit R M % numS = packPiterman (pitermanInit (R.toNBW A))
    rw [hNumS, rawPitermanInit_eq A R hM]
    exact Nat.mod_eq_of_lt (packPiterman_lt (pitermanInit_valid (R.toNBW A)).bounded)
  · refine Function.hfunext (congrArg Fin hNum) fun q₁ q₂ hq => ?_
    refine Function.hfunext rfl fun a₁ a₂ ha => ?_
    cases eq_of_heq ha
    have hv : q₁.val = q₂.val := fin_val_eq_of_heq_dpw hNum hq
    refine (Fin.heq_ext_iff hNum).mpr ?_
    have hlt1 : q₂.val < numS := by rw [← hv]; exact q₁.isLt
    change ((((List.range numS).map fun idx =>
        (List.range A).map fun a => rawPitermanStep R M idx a).getD q₁.val []).getD a₁.val 0) %
          numS =
      packPiterman (pitermanStep (R.toNBW A) (unpackPiterman R.numStates q₂.val) a₁)
    rw [hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt1, List.getElem?_range a₁.isLt, Option.map_some, Option.getD_some]
    rw [hNumS, rawPitermanStep_eq A R hM q₂.val a₁]
    exact Nat.mod_eq_of_lt (packPiterman_lt (pitermanStep_bounded (R.toNBW A) _ a₁
      (unpackPiterman_bounded _ _).1))
  · refine Function.hfunext (congrArg Fin hNum) fun q₁ q₂ hq => ?_
    have hv : q₁.val = q₂.val := fin_val_eq_of_heq_dpw hNum hq
    have hlt1 : q₂.val < numS := by rw [← hv]; exact q₁.isLt
    rw [heq_eq_eq]
    change (((List.range numS).map fun idx => idx % (2 * R.numStates + 2)).getD q₁.val 0) =
      q₂.val % (2 * R.numStates + 2)
    rw [hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt1, Option.map_some, Option.getD_some]

/-! ### Polynomial-Time Computability of `rawNBWToRawDPW` -/

private theorem computableInPolyTime_rawUnpackTree :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawUnpackTree p.1 p.2)
      (encPair encUnary encUnary) eTree := by
  have hN := ComputableInPolyTime.fst encUnary encUnary
  have hIdx := ComputableInPolyTime.snd encUnary encUnary
  have h2N2 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN)
    (ComputableInPolyTime.const 2)
  have hN1 := ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)
  have hRest := ComputableInPolyTime.unary_div' hIdx h2N2
  have hK := ComputableInPolyTime.unary_mod' hRest hN1
  have hRest1 := ComputableInPolyTime.unary_div' hRest hN1
  have hPar := computableInPolyTime_unpackDigits.comp ((hN1.prod hN).prod hRest1)
  have hRest2 := computableInPolyTime_divIter.comp ((hN1.prod hN).prod hRest1)
  have hLoc := computableInPolyTime_unpackDigits.comp ((hN1.prod hN).prod hRest2)
  exact hK.prod (hPar.prod hLoc)

private abbrev eGetD : (List ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encPair encUnary encUnary)

private theorem computableInPolyTime_listGetDNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => p.1.getD p.2.1 p.2.2) eGetD encUnary := by
  have hl := ComputableInPolyTime.fst (encList encUnary) (encPair encUnary encUnary)
  have hr := ComputableInPolyTime.snd (encList encUnary) (encPair encUnary encUnary)
  have hi := (ComputableInPolyTime.fst encUnary encUnary).comp hr
  have hd := (ComputableInPolyTime.snd encUnary encUnary).comp hr
  have h1 := computableInPolyTime_ite_lt hi ((ComputableInPolyTime.length_list encUnary).comp hl)
    (ComputableInPolyTime.listGetDWithInput hl hi 0) hd
  exact computableInPolyTime_congr h1 fun ⟨l, i, d⟩ => by
    dsimp only [Function.comp_apply]
    by_cases hlt : i < l.length
    · simp [hlt, List.getD_eq_getElem?_getD]
    · simp [hlt, List.getD_eq_getElem?_getD]

private abbrev eAncIn : (List ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encPair encUnary (encPair encUnary encUnary))

private theorem computableInPolyTime_rawIsAncList :
    ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ × ℕ => rawIsAncList p.1 p.2.1 p.2.2.1 p.2.2.2)
      eAncIn encBool := by
  have hPL := ComputableInPolyTime.fst (encList encUnary)
    (encPair encUnary (encPair encUnary encUnary))
  have hR1 := ComputableInPolyTime.snd (encList encUnary)
    (encPair encUnary (encPair encUnary encUnary))
  have hBnd := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hR1
  have hR2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hR1
  have hU := (ComputableInPolyTime.fst encUnary encUnary).comp hR2
  have hV := (ComputableInPolyTime.snd encUnary encUnary).comp hR2
  let ePar := encPair (encList encUnary) (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × ℕ × ℕ) × ℕ =>
        if q.2 == q.1.2.2 then q.1.2.2
        else if q.2 < q.1.2.1 then q.1.1.getD q.2 q.1.2.1 else q.1.2.1)
      (encPair ePar encUnary) encUnary := by
    have hp := ComputableInPolyTime.fst ePar encUnary
    have hcur := ComputableInPolyTime.snd ePar encUnary
    have hpl := (ComputableInPolyTime.fst (encList encUnary) (encPair encUnary encUnary)).comp hp
    have hbu := (ComputableInPolyTime.snd (encList encUnary) (encPair encUnary encUnary)).comp hp
    have hb := (ComputableInPolyTime.fst encUnary encUnary).comp hbu
    have hu := (ComputableInPolyTime.snd encUnary encUnary).comp hbu
    have hgetB := computableInPolyTime_listGetDNat.comp (hpl.prod (hcur.prod hb))
    exact computableInPolyTime_congr
      (ComputableInPolyTime.ite (encMid := encUnary)
        (ComputableInPolyTime.unary_beq hcur hu) hu
        (computableInPolyTime_ite_lt hcur hb hgetB hb))
      fun _ => rfl
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun (par : List ℕ × ℕ × ℕ) cur =>
      if cur == par.2.2 then par.2.2
      else if cur < par.2.1 then par.1.getD cur par.2.1 else par.2.1)
    (hPL.prod (hBnd.prod hU)) hBnd hV hstep
    (fun p _ cur => cur ≤ (eAncIn p).length)
    (fun p => by
      dsimp only [Function.comp_apply]
      simp only [eAncIn, length_encPair, encUnary_apply, List.length_replicate]; omega)
    (fun p _ cur _ hcur => by
      dsimp only [Function.comp_apply]
      have hElem : ∀ d ∈ p.1, d ≤ (encList encUnary p.1).length := fun d hd => by
        have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          p.1 d hd
        simpa only [encUnary_apply, List.length_replicate] using h1
      have hGetLe : p.1.getD cur p.2.1 ≤ (eAncIn p).length := by
        by_cases hlt : cur < p.1.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have h1 := hElem p.1[cur] (List.getElem_mem hlt)
          simp only [eAncIn, length_encPair]; omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          simp only [eAncIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hBLe : p.2.1 ≤ (eAncIn p).length := by
        simp only [eAncIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hULe : p.2.2.1 ≤ (eAncIn p).length := by
        simp only [eAncIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      split_ifs <;> omega)
    (size := fun p => (eAncIn p).length)
    PolyBounded.self
    (fun p _ st _ hst => by simpa only [encUnary_apply, List.length_replicate] using hst)
  exact ComputableInPolyTime.unary_beq hiter.1 hU

private theorem computableInPolyTime_rawPar1List :
    ComputableInPolyTime (fun p : ℕ × TreeRep => rawPar1List p.1 p.2)
      (encPair encUnary eTree) (encList encUnary) := by
  have hN := ComputableInPolyTime.fst encUnary eTree
  have hTr := ComputableInPolyTime.snd encUnary eTree
  have hK := (ComputableInPolyTime.fst encUnary
    (encPair (encList encUnary) (encList encUnary))).comp hTr
  have hCell : ComputableInPolyTime
      (fun q : (ℕ × TreeRep) × ℕ =>
        if q.2 == 0 then 2 * q.1.1
        else if q.2 < q.1.2.1 then q.1.2.2.1.getD q.2 q.1.1 else q.2 - q.1.2.1)
      (encPair (encPair encUnary eTree) encUnary) encUnary := by
    have hP := ComputableInPolyTime.fst (encPair encUnary eTree) encUnary
    have hX := ComputableInPolyTime.snd (encPair encUnary eTree) encUnary
    have hn := (ComputableInPolyTime.fst encUnary eTree).comp hP
    have htr := (ComputableInPolyTime.snd encUnary eTree).comp hP
    have hk := (ComputableInPolyTime.fst encUnary
      (encPair (encList encUnary) (encList encUnary))).comp htr
    have hpl := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp
      ((ComputableInPolyTime.snd encUnary
        (encPair (encList encUnary) (encList encUnary))).comp htr)
    have hgetN := computableInPolyTime_listGetDNat.comp (hpl.prod (hX.prod hn))
    exact computableInPolyTime_congr
      (ComputableInPolyTime.ite (encMid := encUnary)
        (ComputableInPolyTime.unary_beq hX (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
        (computableInPolyTime_ite_lt hX hk hgetN (ComputableInPolyTime.unary_sub' hX hk)))
      fun _ => rfl
  exact ComputableInPolyTime.mapWith hCell
    (ComputableInPolyTime.id' (encIn := encPair encUnary eTree))
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hK))

private abbrev eInLab : (ℕ × TreeRep × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair eTree (encPair encUnary encUnary))

private theorem computableInPolyTime_rawInLab :
    ComputableInPolyTime (fun p : ℕ × TreeRep × ℕ × ℕ => rawInLab p.1 p.2.1 p.2.2.1 p.2.2.2)
      eInLab encBool := by
  have hN := ComputableInPolyTime.fst encUnary (encPair eTree (encPair encUnary encUnary))
  have hR1 := ComputableInPolyTime.snd encUnary (encPair eTree (encPair encUnary encUnary))
  have hTr := (ComputableInPolyTime.fst eTree (encPair encUnary encUnary)).comp hR1
  have hR2 := (ComputableInPolyTime.snd eTree (encPair encUnary encUnary)).comp hR1
  have hX := (ComputableInPolyTime.fst encUnary encUnary).comp hR2
  have hQ := (ComputableInPolyTime.snd encUnary encUnary).comp hR2
  have hK := (ComputableInPolyTime.fst encUnary
    (encPair (encList encUnary) (encList encUnary))).comp hTr
  have hLists := (ComputableInPolyTime.snd encUnary
    (encPair (encList encUnary) (encList encUnary))).comp hTr
  have hPar := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hLists
  have hLoc := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hLists
  have hLocQ := computableInPolyTime_listGetDNat.comp (hLoc.prod (hQ.prod hN))
  exact ComputableInPolyTime.bool_and'
    (computableInPolyTime_unary_lt' hX hK)
    (computableInPolyTime_rawIsAncList.comp (hPar.prod (hK.prod (hX.prod hLocQ))))

private abbrev eInL1 : (RawNBW × TreeRep × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encRawNBW (encPair eTree (encPair encUnary (encPair encUnary encUnary)))

private theorem computableInPolyTime_rawInL1 :
    ComputableInPolyTime
      (fun p : RawNBW × TreeRep × ℕ × ℕ × ℕ => rawInL1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      eInL1 encBool := by
  have hR := ComputableInPolyTime.fst encRawNBW
    (encPair eTree (encPair encUnary (encPair encUnary encUnary)))
  have hRep := computableInPolyTime_rawNBW_toRep.comp hR
  have hN := (ComputableInPolyTime.fst encUnary
    (encPair encBits (encPair (encList (encList encBits)) encBits))).comp hRep
  have hAcc := (ComputableInPolyTime.snd (encList (encList encBits)) encBits).comp
    ((ComputableInPolyTime.snd encBits (encPair (encList (encList encBits)) encBits)).comp
      ((ComputableInPolyTime.snd encUnary
        (encPair encBits (encPair (encList (encList encBits)) encBits))).comp hRep))
  have hR1 := ComputableInPolyTime.snd encRawNBW
    (encPair eTree (encPair encUnary (encPair encUnary encUnary)))
  have hTr := (ComputableInPolyTime.fst eTree (encPair encUnary (encPair encUnary encUnary))).comp
    hR1
  have hK := (ComputableInPolyTime.fst encUnary
    (encPair (encList encUnary) (encList encUnary))).comp hTr
  have h2K := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hK
  have hR2 := (ComputableInPolyTime.snd eTree (encPair encUnary (encPair encUnary encUnary))).comp
    hR1
  have hA := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hR2
  have hR3 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hR2
  have hX := (ComputableInPolyTime.fst encUnary encUnary).comp hR3
  have hQ' := (ComputableInPolyTime.snd encUnary encUnary).comp hR3
  let pred1 : (RawNBW × TreeRep × ℕ × ℕ × ℕ) → ℕ → Bool := fun p q =>
    rawInLab p.1.numStates p.2.1 p.2.2.2.1 q &&
      ((p.1.step.getD q []).getD p.2.2.1 []).getD p.2.2.2.2 false
  have hpred : ComputableInPolyTime (fun q : (RawNBW × TreeRep × ℕ × ℕ × ℕ) × ℕ => pred1 q.1 q.2)
      (encPair eInL1 encUnary) encBool := by
    have hp := ComputableInPolyTime.fst eInL1 encUnary
    have hq := ComputableInPolyTime.snd eInL1 encUnary
    have hr := (ComputableInPolyTime.fst encRawNBW
      (encPair eTree (encPair encUnary (encPair encUnary encUnary)))).comp hp
    have hrep := computableInPolyTime_rawNBW_toRep.comp hr
    have hn := (ComputableInPolyTime.fst encUnary
      (encPair encBits (encPair (encList (encList encBits)) encBits))).comp hrep
    have hstep := (ComputableInPolyTime.fst (encList (encList encBits)) encBits).comp
      ((ComputableInPolyTime.snd encBits (encPair (encList (encList encBits)) encBits)).comp
        ((ComputableInPolyTime.snd encUnary
          (encPair encBits (encPair (encList (encList encBits)) encBits))).comp hrep))
    have hr1 := (ComputableInPolyTime.snd encRawNBW
      (encPair eTree (encPair encUnary (encPair encUnary encUnary)))).comp hp
    have htr := (ComputableInPolyTime.fst eTree (encPair encUnary (encPair encUnary encUnary))).comp
      hr1
    have hr2 := (ComputableInPolyTime.snd eTree (encPair encUnary (encPair encUnary encUnary))).comp
      hr1
    have ha := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hr2
    have hr3 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hr2
    have hx := (ComputableInPolyTime.fst encUnary encUnary).comp hr3
    have hq' := (ComputableInPolyTime.snd encUnary encUnary).comp hr3
    have hmat := ComputableInPolyTime.listGetDWithInput hstep hq []
    have hrow := ComputableInPolyTime.listGetDWithInput hmat ha []
    have hbit := ComputableInPolyTime.bitsGetDWithInput hrow hq' false
    exact ComputableInPolyTime.bool_and'
      (computableInPolyTime_rawInLab.comp (hn.prod (htr.prod (hx.prod hq)))) hbit
  have hAny1 := computableInPolyTime_anyRange (pred := pred1)
    (ComputableInPolyTime.id' (encIn := eInL1)) hN hpred
  have hAny2 := computableInPolyTime_anyRange (pred := pred1)
    (hR.prod (hTr.prod (hA.prod ((ComputableInPolyTime.unary_sub' hX hK).prod hQ')))) hN hpred
  have hAccQ' := ComputableInPolyTime.bitsGetDWithInput hAcc hQ' false
  exact computableInPolyTime_congr
    (computableInPolyTime_ite_lt hX hK hAny1
      (computableInPolyTime_ite_lt hX h2K
        (ComputableInPolyTime.bool_and' hAccQ' hAny2)
        (ComputableInPolyTime.const false)))
    fun _ => rfl

private abbrev eLoc2Par : (RawNBW × TreeRep × List ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encRawNBW (encPair eTree (encPair (encList encUnary) (encPair encUnary encUnary)))

private theorem computableInPolyTime_rawFirstChild :
    ComputableInPolyTime
      (fun p : (RawNBW × TreeRep × List ℕ × ℕ × ℕ) × ℕ =>
        rawFirstChild p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair eLoc2Par encUnary) encUnary := by
  have hP := ComputableInPolyTime.fst eLoc2Par encUnary
  have hCur := ComputableInPolyTime.snd eLoc2Par encUnary
  have hTr := (ComputableInPolyTime.fst eTree
    (encPair (encList encUnary) (encPair encUnary encUnary))).comp
    ((ComputableInPolyTime.snd encRawNBW
      (encPair eTree (encPair (encList encUnary) (encPair encUnary encUnary)))).comp hP)
  have h2K := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    ((ComputableInPolyTime.fst encUnary
      (encPair (encList encUnary) (encList encUnary))).comp hTr)
  let predFC : ((RawNBW × TreeRep × List ℕ × ℕ × ℕ) × ℕ) → ℕ → Bool := fun p c =>
    (p.1.2.2.1.getD c (2 * p.1.1.numStates) == p.2) &&
      rawInL1 p.1.1 p.1.2.1 p.1.2.2.2.1 c p.1.2.2.2.2
  have hpred : ComputableInPolyTime
      (fun q : ((RawNBW × TreeRep × List ℕ × ℕ × ℕ) × ℕ) × ℕ => predFC q.1 q.2)
      (encPair (encPair eLoc2Par encUnary) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eLoc2Par encUnary) encUnary
    have hc := ComputableInPolyTime.snd (encPair eLoc2Par encUnary) encUnary
    have hp := (ComputableInPolyTime.fst eLoc2Par encUnary).comp hq1
    have hcur := (ComputableInPolyTime.snd eLoc2Par encUnary).comp hq1
    have hr := (ComputableInPolyTime.fst encRawNBW
      (encPair eTree (encPair (encList encUnary) (encPair encUnary encUnary)))).comp hp
    have hn := (ComputableInPolyTime.fst encUnary
      (encPair encBits (encPair (encList (encList encBits)) encBits))).comp
      (computableInPolyTime_rawNBW_toRep.comp hr)
    have hr1 := (ComputableInPolyTime.snd encRawNBW
      (encPair eTree (encPair (encList encUnary) (encPair encUnary encUnary)))).comp hp
    have htr := (ComputableInPolyTime.fst eTree
      (encPair (encList encUnary) (encPair encUnary encUnary))).comp hr1
    have hr2 := (ComputableInPolyTime.snd eTree
      (encPair (encList encUnary) (encPair encUnary encUnary))).comp hr1
    have hp1 := (ComputableInPolyTime.fst (encList encUnary) (encPair encUnary encUnary)).comp hr2
    have haq := (ComputableInPolyTime.snd (encList encUnary) (encPair encUnary encUnary)).comp hr2
    have ha := (ComputableInPolyTime.fst encUnary encUnary).comp haq
    have hq' := (ComputableInPolyTime.snd encUnary encUnary).comp haq
    have hparC := computableInPolyTime_listGetDNat.comp
      (hp1.prod (hc.prod (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hparC hcur)
      (computableInPolyTime_rawInL1.comp (hr.prod (htr.prod (ha.prod (hc.prod hq')))))
  exact computableInPolyTime_findRange (pred := predFC)
    (ComputableInPolyTime.id' (encIn := encPair eLoc2Par encUnary)) h2K hCur hpred

private theorem computableInPolyTime_rawLoc2 :
    ComputableInPolyTime
      (fun p : RawNBW × TreeRep × List ℕ × ℕ × ℕ =>
        rawLoc2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      eLoc2Par encUnary := by
  have hR := ComputableInPolyTime.fst encRawNBW
    (encPair eTree (encPair (encList encUnary) (encPair encUnary encUnary)))
  have hN := (ComputableInPolyTime.fst encUnary
    (encPair encBits (encPair (encList (encList encBits)) encBits))).comp
    (computableInPolyTime_rawNBW_toRep.comp hR)
  have hR1 := ComputableInPolyTime.snd encRawNBW
    (encPair eTree (encPair (encList encUnary) (encPair encUnary encUnary)))
  have hTr := (ComputableInPolyTime.fst eTree
    (encPair (encList encUnary) (encPair encUnary encUnary))).comp hR1
  have hK := (ComputableInPolyTime.fst encUnary
    (encPair (encList encUnary) (encList encUnary))).comp hTr
  have hR2 := (ComputableInPolyTime.snd eTree
    (encPair (encList encUnary) (encPair encUnary encUnary))).comp hR1
  have hAQ := (ComputableInPolyTime.snd (encList encUnary) (encPair encUnary encUnary)).comp hR2
  have hA := (ComputableInPolyTime.fst encUnary encUnary).comp hAQ
  have hQ' := (ComputableInPolyTime.snd encUnary encUnary).comp hAQ
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun p cur => rawFirstChild p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 cur)
    (ComputableInPolyTime.id' (encIn := eLoc2Par)) hN
    (ComputableInPolyTime.const (encOut := encUnary) 0)
    computableInPolyTime_rawFirstChild
    (fun p _ cur => cur ≤ 2 * p.2.1.1)
    (fun _ => Nat.zero_le _)
    (fun p _ cur _ hcur => by
      unfold rawFirstChild
      cases hf : (List.range (2 * p.2.1.1)).find? _ with
      | none => exact hcur
      | some c =>
        have hc := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        simp only [Option.getD_some]; omega)
    (size := fun p => (eLoc2Par p).length)
    PolyBounded.self
    (fun p _ st _ hst => by
      have hKLe : 2 * p.2.1.1 ≤ (eLoc2Par p).length := by
        simp only [eLoc2Par, eTree, length_encPair, encUnary_apply, List.length_replicate]; omega
      simp only [encUnary_apply, List.length_replicate]; omega)
  exact ComputableInPolyTime.ite (encMid := encUnary)
    (ComputableInPolyTime.bool_and'
      (computableInPolyTime_unary_lt' (ComputableInPolyTime.const 0) hK)
      (computableInPolyTime_rawInL1.comp
        (hR.prod (hTr.prod (hA.prod ((ComputableInPolyTime.const 0).prod hQ'))))))
    hiter.1
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN)

private abbrev eGreenPar : (ℕ × ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary)))

private theorem computableInPolyTime_rawGreen :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℕ × List ℕ) × ℕ => rawGreen p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair eGreenPar encUnary) encBool := by
  have hP := ComputableInPolyTime.fst eGreenPar encUnary
  have hX := ComputableInPolyTime.snd eGreenPar encUnary
  have hN := (ComputableInPolyTime.fst encUnary
    (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hP
  have hK := (ComputableInPolyTime.fst encUnary
    (encPair (encList encUnary) (encList encUnary))).comp
    ((ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hP)
  have h2K := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hK
  let predAny : ((ℕ × ℕ × List ℕ × List ℕ) × ℕ) → ℕ → Bool := fun p q' =>
    rawIsAncList p.1.2.2.1 (2 * p.1.2.1) p.2 (p.1.2.2.2.getD q' (2 * p.1.1))
  let predAll : ((ℕ × ℕ × List ℕ × List ℕ) × ℕ) → ℕ → Bool := fun p q' =>
    p.1.2.2.2.getD q' (2 * p.1.1) != p.2
  have hpAny : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List ℕ × List ℕ) × ℕ) × ℕ => predAny q.1 q.2)
      (encPair (encPair eGreenPar encUnary) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eGreenPar encUnary) encUnary
    have hq' := ComputableInPolyTime.snd (encPair eGreenPar encUnary) encUnary
    have hp := (ComputableInPolyTime.fst eGreenPar encUnary).comp hq1
    have hx := (ComputableInPolyTime.snd eGreenPar encUnary).comp hq1
    have hn := (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hp
    have hr1 := (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hp
    have hk := (ComputableInPolyTime.fst encUnary
      (encPair (encList encUnary) (encList encUnary))).comp hr1
    have hls := (ComputableInPolyTime.snd encUnary
      (encPair (encList encUnary) (encList encUnary))).comp hr1
    have hp1 := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hls
    have hl2 := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hls
    have h2k := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk
    have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
    have hval := computableInPolyTime_listGetDNat.comp (hl2.prod (hq'.prod h2n))
    exact computableInPolyTime_rawIsAncList.comp (hp1.prod (h2k.prod (hx.prod hval)))
  have hpAll : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List ℕ × List ℕ) × ℕ) × ℕ => predAll q.1 q.2)
      (encPair (encPair eGreenPar encUnary) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eGreenPar encUnary) encUnary
    have hq' := ComputableInPolyTime.snd (encPair eGreenPar encUnary) encUnary
    have hp := (ComputableInPolyTime.fst eGreenPar encUnary).comp hq1
    have hx := (ComputableInPolyTime.snd eGreenPar encUnary).comp hq1
    have hn := (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hp
    have hl2 := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp
      ((ComputableInPolyTime.snd encUnary (encPair (encList encUnary) (encList encUnary))).comp
        ((ComputableInPolyTime.snd encUnary
          (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hp))
    have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
    exact computableInPolyTime_unary_bne
      (computableInPolyTime_listGetDNat.comp (hl2.prod (hq'.prod h2n))) hx
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (computableInPolyTime_unary_lt' hX h2K)
      (computableInPolyTime_anyRange (pred := predAny)
        (ComputableInPolyTime.id' (encIn := encPair eGreenPar encUnary)) hN hpAny))
    (computableInPolyTime_allRange (pred := predAll)
      (ComputableInPolyTime.id' (encIn := encPair eGreenPar encUnary)) hN hpAll)

private abbrev eLoc3Par : (ℕ × ℕ × List ℕ × List ℕ × List Bool) ↪ List Bool :=
  encPair encUnary
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary) encBits)))

private theorem computableInPolyTime_rawLoc3 :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℕ × List ℕ × List Bool) × ℕ =>
        rawLoc3 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair eLoc3Par encUnary) encUnary := by
  have hP := ComputableInPolyTime.fst eLoc3Par encUnary
  have hQ' := ComputableInPolyTime.snd eLoc3Par encUnary
  have hN := (ComputableInPolyTime.fst encUnary
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary) encBits)))).comp hP
  have hR1 := (ComputableInPolyTime.snd encUnary
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary) encBits)))).comp hP
  have hK := (ComputableInPolyTime.fst encUnary
    (encPair (encList encUnary) (encPair (encList encUnary) encBits))).comp hR1
  have h2K := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hK
  have h2N := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN
  have hR2 := (ComputableInPolyTime.snd encUnary
    (encPair (encList encUnary) (encPair (encList encUnary) encBits))).comp hR1
  have hP1 := (ComputableInPolyTime.fst (encList encUnary)
    (encPair (encList encUnary) encBits)).comp hR2
  have hR3 := (ComputableInPolyTime.snd (encList encUnary)
    (encPair (encList encUnary) encBits)).comp hR2
  have hL2 := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hR3
  have hGL := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hR3
  have hV := computableInPolyTime_listGetDNat.comp (hL2.prod (hQ'.prod h2N))
  let eFPar := encPair (encList encUnary) (encPair encUnary (encPair encUnary encBits))
  let predL3 : (List ℕ × ℕ × ℕ × List Bool) → ℕ → Bool := fun p x =>
    rawIsAncList p.1 p.2.1 x p.2.2.1 && p.2.2.2.getD x false
  have hpred : ComputableInPolyTime
      (fun q : (List ℕ × ℕ × ℕ × List Bool) × ℕ => predL3 q.1 q.2)
      (encPair eFPar encUnary) encBool := by
    have hp := ComputableInPolyTime.fst eFPar encUnary
    have hx := ComputableInPolyTime.snd eFPar encUnary
    have hp1 := (ComputableInPolyTime.fst (encList encUnary)
      (encPair encUnary (encPair encUnary encBits))).comp hp
    have hr1 := (ComputableInPolyTime.snd (encList encUnary)
      (encPair encUnary (encPair encUnary encBits))).comp hp
    have h2k := (ComputableInPolyTime.fst encUnary (encPair encUnary encBits)).comp hr1
    have hr2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encBits)).comp hr1
    have hv := (ComputableInPolyTime.fst encUnary encBits).comp hr2
    have hgl := (ComputableInPolyTime.snd encUnary encBits).comp hr2
    exact ComputableInPolyTime.bool_and'
      (computableInPolyTime_rawIsAncList.comp (hp1.prod (h2k.prod (hx.prod hv))))
      (ComputableInPolyTime.bitsGetDWithInput hgl hx false)
  have hfind := computableInPolyTime_findRange (pred := predL3)
    (hP1.prod (h2K.prod (hV.prod hGL))) h2K hV hpred
  exact computableInPolyTime_congr
    (computableInPolyTime_ite_lt hV h2K hfind h2N) fun _ => rfl

private abbrev eAlivePar : (ℕ × ℕ × List ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encUnary))

private theorem computableInPolyTime_rawAlive :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℕ) × ℕ => rawAlive p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair eAlivePar encUnary) encBool := by
  have hP := ComputableInPolyTime.fst eAlivePar encUnary
  have hX := ComputableInPolyTime.snd eAlivePar encUnary
  have hN := (ComputableInPolyTime.fst encUnary (encPair encUnary (encList encUnary))).comp hP
  have hK := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp
    ((ComputableInPolyTime.snd encUnary (encPair encUnary (encList encUnary))).comp hP)
  have h2K := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hK
  let predAl : ((ℕ × ℕ × List ℕ) × ℕ) → ℕ → Bool := fun p q' =>
    p.1.2.2.getD q' (2 * p.1.1) == p.2
  have hpred : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List ℕ) × ℕ) × ℕ => predAl q.1 q.2)
      (encPair (encPair eAlivePar encUnary) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eAlivePar encUnary) encUnary
    have hq' := ComputableInPolyTime.snd (encPair eAlivePar encUnary) encUnary
    have hp := (ComputableInPolyTime.fst eAlivePar encUnary).comp hq1
    have hx := (ComputableInPolyTime.snd eAlivePar encUnary).comp hq1
    have hn := (ComputableInPolyTime.fst encUnary (encPair encUnary (encList encUnary))).comp hp
    have hl3 := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary (encList encUnary))).comp hp)
    have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
    exact ComputableInPolyTime.unary_beq
      (computableInPolyTime_listGetDNat.comp (hl3.prod (hq'.prod h2n))) hx
  exact ComputableInPolyTime.bool_and'
    (computableInPolyTime_unary_lt' hX h2K)
    (computableInPolyTime_anyRange (pred := predAl)
      (ComputableInPolyTime.id' (encIn := encPair eAlivePar encUnary)) hN hpred)

private abbrev eStepIn : ((RawNBW × ℕ) × ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encRawNBW encUnary) (encPair encUnary encUnary)

private theorem computableInPolyTime_rawPitermanStep :
    ComputableInPolyTime
      (fun p : (RawNBW × ℕ) × ℕ × ℕ => rawPitermanStep p.1.1 p.1.2 p.2.1 p.2.2)
      eStepIn encUnary := by
  have hRM := ComputableInPolyTime.fst (encPair encRawNBW encUnary) (encPair encUnary encUnary)
  have hIA := ComputableInPolyTime.snd (encPair encRawNBW encUnary) (encPair encUnary encUnary)
  have hR := (ComputableInPolyTime.fst encRawNBW encUnary).comp hRM
  have hM := (ComputableInPolyTime.snd encRawNBW encUnary).comp hRM
  have hIdx := (ComputableInPolyTime.fst encUnary encUnary).comp hIA
  have hA := (ComputableInPolyTime.snd encUnary encUnary).comp hIA
  have hN := (ComputableInPolyTime.fst encUnary
    (encPair encBits (encPair (encList (encList encBits)) encBits))).comp
    (computableInPolyTime_rawNBW_toRep.comp hR)
  have h2N := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN
  have h2N2 := ComputableInPolyTime.unary_add' h2N (ComputableInPolyTime.const 2)
  have hN1 := ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)
  have hTr := computableInPolyTime_rawUnpackTree.comp (hN.prod hIdx)
  have hK := (ComputableInPolyTime.fst encUnary
    (encPair (encList encUnary) (encList encUnary))).comp hTr
  have h2K := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hK
  have h2K1 := ComputableInPolyTime.unary_add' h2K (ComputableInPolyTime.const 1)
  have hPar1 := computableInPolyTime_rawPar1List.comp (hN.prod hTr)
  have hLoc2Cell : ComputableInPolyTime
      (fun q : (RawNBW × TreeRep × List ℕ × ℕ) × ℕ =>
        rawLoc2 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair encRawNBW (encPair eTree (encPair (encList encUnary) encUnary))) encUnary)
      encUnary := by
    let eL := encPair encRawNBW (encPair eTree (encPair (encList encUnary) encUnary))
    have hp := ComputableInPolyTime.fst eL encUnary
    have hq' := ComputableInPolyTime.snd eL encUnary
    have hr := (ComputableInPolyTime.fst encRawNBW
      (encPair eTree (encPair (encList encUnary) encUnary))).comp hp
    have hr1 := (ComputableInPolyTime.snd encRawNBW
      (encPair eTree (encPair (encList encUnary) encUnary))).comp hp
    have htr := (ComputableInPolyTime.fst eTree (encPair (encList encUnary) encUnary)).comp hr1
    have hr2 := (ComputableInPolyTime.snd eTree (encPair (encList encUnary) encUnary)).comp hr1
    have hp1 := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hr2
    have ha := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hr2
    exact computableInPolyTime_rawLoc2.comp (hr.prod (htr.prod (hp1.prod (ha.prod hq'))))
  have hLoc2 := ComputableInPolyTime.mapWith hLoc2Cell
    (hR.prod (hTr.prod (hPar1.prod hA))) (ComputableInPolyTime.range.comp hN)
  have hGreen := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith (encB := encBool) computableInPolyTime_rawGreen
      (hN.prod (hK.prod (hPar1.prod hLoc2))) (ComputableInPolyTime.range.comp h2K))
  have hLoc3 := ComputableInPolyTime.mapWith computableInPolyTime_rawLoc3
    (hN.prod (hK.prod (hPar1.prod (hLoc2.prod hGreen)))) (ComputableInPolyTime.range.comp hN)
  have hAlive := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith (encB := encBool) computableInPolyTime_rawAlive
      (hN.prod (hK.prod hLoc3)) (ComputableInPolyTime.range.comp h2K))
  have hRankCell : ComputableInPolyTime
      (fun q : List Bool × ℕ => ((List.range q.2).filter (fun y => q.1.getD y false)).length)
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_countRange (pred := fun (l : List Bool) y => l.getD y false)
      (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary)
      (ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.fst encBits encUnary)
        (ComputableInPolyTime.snd encBits encUnary) false)
  have hRank := ComputableInPolyTime.mapWith hRankCell hAlive
    (ComputableInPolyTime.range.comp h2K1)
  have hK' := ComputableInPolyTime.listGetDWithInput hRank h2K 0
  have hE := computableInPolyTime_findRange
    (pred := fun (l : List Bool) v => !(l.getD v false)) hAlive hK hN
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.fst encBits encUnary)
        (ComputableInPolyTime.snd encBits encUnary) false))
  have hF := computableInPolyTime_findRange
    (pred := fun (p : List Bool × List Bool) v => p.1.getD v false && p.2.getD v false)
    (hAlive.prod hGreen) hK hN
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.fst encBits encBits).comp
          (ComputableInPolyTime.fst (encPair encBits encBits) encUnary))
        (ComputableInPolyTime.snd (encPair encBits encBits) encUnary) false)
      (ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.snd encBits encBits).comp
          (ComputableInPolyTime.fst (encPair encBits encBits) encUnary))
        (ComputableInPolyTime.snd (encPair encBits encBits) encUnary) false))
  have hPrio' := computableInPolyTime_unary_min'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hE)
      (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hF)
      (ComputableInPolyTime.const 2))
  let eParCell := encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList encUnary) (encPair encBits (encList encUnary)))))
  have hPar'Cell : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List ℕ × List Bool × List ℕ) × ℕ =>
        if 0 < q.2 && q.2 < q.1.2.1 then
          let x := ((List.range q.1.2.2.1).find?
            (fun y => q.1.2.2.2.2.1.getD y false && (q.1.2.2.2.2.2.getD y 0 == q.2))).getD
            (2 * q.1.1)
          q.1.2.2.2.2.2.getD (q.1.2.2.2.1.getD x (2 * q.1.1)) q.1.2.1
        else q.1.1)
      (encPair eParCell encUnary) encUnary := by
    have hp := ComputableInPolyTime.fst eParCell encUnary
    have hv' := ComputableInPolyTime.snd eParCell encUnary
    have hn := (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair encUnary
        (encPair (encList encUnary) (encPair encBits (encList encUnary)))))).comp hp
    have hr1 := (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair encUnary
        (encPair (encList encUnary) (encPair encBits (encList encUnary)))))).comp hp
    have hk' := (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair (encList encUnary) (encPair encBits (encList encUnary))))).comp hr1
    have hr2 := (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair (encList encUnary) (encPair encBits (encList encUnary))))).comp hr1
    have h2k := (ComputableInPolyTime.fst encUnary
      (encPair (encList encUnary) (encPair encBits (encList encUnary)))).comp hr2
    have hr3 := (ComputableInPolyTime.snd encUnary
      (encPair (encList encUnary) (encPair encBits (encList encUnary)))).comp hr2
    have hp1 := (ComputableInPolyTime.fst (encList encUnary)
      (encPair encBits (encList encUnary))).comp hr3
    have hr4 := (ComputableInPolyTime.snd (encList encUnary)
      (encPair encBits (encList encUnary))).comp hr3
    have hal := (ComputableInPolyTime.fst encBits (encList encUnary)).comp hr4
    have hrk := (ComputableInPolyTime.snd encBits (encList encUnary)).comp hr4
    have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
    let eInvP := encPair encBits (encPair (encList encUnary) encUnary)
    let predInv : (List Bool × List ℕ × ℕ) → ℕ → Bool := fun z y =>
      z.1.getD y false && (z.2.1.getD y 0 == z.2.2)
    have hinvPred : ComputableInPolyTime
        (fun z : (List Bool × List ℕ × ℕ) × ℕ => predInv z.1 z.2)
        (encPair eInvP encUnary) encBool := by
      have zp := ComputableInPolyTime.fst eInvP encUnary
      have zy := ComputableInPolyTime.snd eInvP encUnary
      have zal := (ComputableInPolyTime.fst encBits (encPair (encList encUnary) encUnary)).comp zp
      have zr := (ComputableInPolyTime.snd encBits (encPair (encList encUnary) encUnary)).comp zp
      have zrk := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp zr
      have zv := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp zr
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput zal zy false)
        (ComputableInPolyTime.unary_beq (ComputableInPolyTime.listGetDWithInput zrk zy 0) zv)
    have hx := computableInPolyTime_findRange (pred := predInv) (hal.prod (hrk.prod hv'))
      h2k h2n hinvPred
    have hpx := computableInPolyTime_listGetDNat.comp (hp1.prod (hx.prod h2n))
    have hrkpx := computableInPolyTime_listGetDNat.comp (hrk.prod (hpx.prod hk'))
    exact ComputableInPolyTime.ite (encMid := encUnary)
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_unary_lt' (ComputableInPolyTime.const 0) hv')
        (computableInPolyTime_unary_lt' hv' hk'))
      hrkpx hn
  have hPar' := ComputableInPolyTime.mapWith hPar'Cell
    (hN.prod (hK'.prod (h2K.prod (hPar1.prod (hAlive.prod hRank)))))
    (ComputableInPolyTime.range.comp hN)
  let eLocCell := encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList encUnary) (encList encUnary))))
  have hLoc'Cell : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ) × ℕ =>
        let v := q.1.2.2.2.1.getD q.2 (2 * q.1.1)
        if v < q.1.2.2.1 then q.1.2.2.2.2.getD v q.1.2.1 else q.1.1)
      (encPair eLocCell encUnary) encUnary := by
    have hp := ComputableInPolyTime.fst eLocCell encUnary
    have hq' := ComputableInPolyTime.snd eLocCell encUnary
    have hn := (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary))))).comp hp
    have hr1 := (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary))))).comp hp
    have hk' := (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hr1
    have hr2 := (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hr1
    have h2k := (ComputableInPolyTime.fst encUnary
      (encPair (encList encUnary) (encList encUnary))).comp hr2
    have hls := (ComputableInPolyTime.snd encUnary
      (encPair (encList encUnary) (encList encUnary))).comp hr2
    have hl3 := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hls
    have hrk := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hls
    have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
    have hv := computableInPolyTime_listGetDNat.comp (hl3.prod (hq'.prod h2n))
    exact computableInPolyTime_congr
      (computableInPolyTime_ite_lt hv h2k
        (computableInPolyTime_listGetDNat.comp (hrk.prod (hv.prod hk'))) hn)
      fun _ => rfl
  have hLoc' := ComputableInPolyTime.mapWith hLoc'Cell
    (hN.prod (hK'.prod (h2K.prod (hLoc3.prod hRank))))
    (ComputableInPolyTime.range.comp hN)
  have hDigits := (ComputableInPolyTime.cons encUnary).comp
    (hK'.prod ((ComputableInPolyTime.listAppend encUnary).comp (hPar'.prod hLoc')))
  have hPacked := computableInPolyTime_packDigitsBounded.comp ((hN1.prod hM).prod hDigits)
  exact computableInPolyTime_congr
    (computableInPolyTime_unary_min'
      (ComputableInPolyTime.unary_add' hPrio' (ComputableInPolyTime.unary_mul' h2N2 hPacked)) hM)
    fun _ => rfl

private theorem computableInPolyTime_rawPitermanInit :
    ComputableInPolyTime (fun p : RawNBW × ℕ => rawPitermanInit p.1 p.2)
      (encPair encRawNBW encUnary) encUnary := by
  have hR := ComputableInPolyTime.fst encRawNBW encUnary
  have hM := ComputableInPolyTime.snd encRawNBW encUnary
  have hRep := computableInPolyTime_rawNBW_toRep.comp hR
  have hN := (ComputableInPolyTime.fst encUnary
    (encPair encBits (encPair (encList (encList encBits)) encBits))).comp hRep
  have hInit := (ComputableInPolyTime.fst encBits
    (encPair (encList (encList encBits)) encBits)).comp
    ((ComputableInPolyTime.snd encUnary
      (encPair encBits (encPair (encList (encList encBits)) encBits))).comp hRep)
  have h2N1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN)
    (ComputableInPolyTime.const 1)
  have h2N2 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN)
    (ComputableInPolyTime.const 2)
  have hN1 := ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)
  have hHas := computableInPolyTime_anyRange
    (pred := fun (l : List Bool) q => l.getD q false) hInit hN
    (ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary) false)
  have hK0 := ComputableInPolyTime.ite (encMid := encUnary) hHas
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have hPar0 := computableInPolyTime_replicateUnary.comp (hN.prod hN)
  have hLoc0Cell : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => if q.1.1.getD q.2 false then 0 else q.1.2)
      (encPair (encPair encBits encUnary) encUnary) encUnary := by
    have hp := ComputableInPolyTime.fst (encPair encBits encUnary) encUnary
    have hq := ComputableInPolyTime.snd (encPair encBits encUnary) encUnary
    have hi := (ComputableInPolyTime.fst encBits encUnary).comp hp
    have hn := (ComputableInPolyTime.snd encBits encUnary).comp hp
    exact ComputableInPolyTime.ite (encMid := encUnary)
      (ComputableInPolyTime.bitsGetDWithInput hi hq false)
      (ComputableInPolyTime.const 0) hn
  have hLoc0 := ComputableInPolyTime.mapWith hLoc0Cell (hInit.prod hN)
    (ComputableInPolyTime.range.comp hN)
  have hDigits := (ComputableInPolyTime.cons encUnary).comp
    (hK0.prod ((ComputableInPolyTime.listAppend encUnary).comp (hPar0.prod hLoc0)))
  have hPacked := computableInPolyTime_packDigitsBounded.comp ((hN1.prod hM).prod hDigits)
  exact computableInPolyTime_congr
    (computableInPolyTime_unary_min'
      (ComputableInPolyTime.unary_add' h2N1 (ComputableInPolyTime.unary_mul' h2N2 hPacked)) hM)
    fun _ => rfl

/-- Polynomial-time computability of `rawNBWToRawDPW` in `(A, R)` and unary budget `M`. -/
theorem computableInPolyTime_rawNBWToRawDPW :
    ComputableInPolyTime
      (fun p : (ℕ × RawNBW) × ℕ => rawNBWToRawDPW p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRawNBW) encUnary) encRawDPW := by
  let eAR := encPair encUnary encRawNBW
  have hAR := ComputableInPolyTime.fst eAR encUnary
  have hM := ComputableInPolyTime.snd eAR encUnary
  have hA := (ComputableInPolyTime.fst encUnary encRawNBW).comp hAR
  have hR := (ComputableInPolyTime.snd encUnary encRawNBW).comp hAR
  have hN := (ComputableInPolyTime.fst encUnary
    (encPair encBits (encPair (encList (encList encBits)) encBits))).comp
    (computableInPolyTime_rawNBW_toRep.comp hR)
  have hN1 := ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)
  have h2N1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN)
    (ComputableInPolyTime.const 1)
  have h2N2 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN)
    (ComputableInPolyTime.const 2)
  have hNumS := computableInPolyTime_unary_min'
    (ComputableInPolyTime.unary_mul' h2N2
      (computableInPolyTime_powBounded.comp ((hN1.prod h2N1).prod hM))) hM
  have hInit := computableInPolyTime_rawPitermanInit.comp (hR.prod hM)
  have hRowCell : ComputableInPolyTime
      (fun q : ((RawNBW × ℕ) × ℕ) × ℕ => rawPitermanStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encRawNBW encUnary) encUnary) encUnary) encUnary := by
    let eQ := encPair (encPair encRawNBW encUnary) encUnary
    have hq1 := ComputableInPolyTime.fst eQ encUnary
    have ha := ComputableInPolyTime.snd eQ encUnary
    have hrm := (ComputableInPolyTime.fst (encPair encRawNBW encUnary) encUnary).comp hq1
    have hidx := (ComputableInPolyTime.snd (encPair encRawNBW encUnary) encUnary).comp hq1
    exact computableInPolyTime_congr
      (computableInPolyTime_rawPitermanStep.comp (hrm.prod (hidx.prod ha))) fun _ => rfl
  have hMatRow : ComputableInPolyTime
      (fun q : ((RawNBW × ℕ) × ℕ) × ℕ =>
        (List.range q.1.2).map fun a => rawPitermanStep q.1.1.1 q.1.1.2 q.2 a)
      (encPair (encPair (encPair encRawNBW encUnary) encUnary) encUnary) (encList encUnary) := by
    let eQ := encPair (encPair encRawNBW encUnary) encUnary
    have hq1 := ComputableInPolyTime.fst eQ encUnary
    have hidx := ComputableInPolyTime.snd eQ encUnary
    have hrm := (ComputableInPolyTime.fst (encPair encRawNBW encUnary) encUnary).comp hq1
    have ha := (ComputableInPolyTime.snd (encPair encRawNBW encUnary) encUnary).comp hq1
    exact computableInPolyTime_congr
      (ComputableInPolyTime.mapWith hRowCell (hrm.prod hidx)
        (ComputableInPolyTime.range.comp ha)) fun _ => rfl
  have hStep := ComputableInPolyTime.mapWith hMatRow ((hR.prod hM).prod hA)
    (ComputableInPolyTime.range.comp hNumS)
  have hPrioCell : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 % q.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.snd encUnary encUnary) (ComputableInPolyTime.fst encUnary encUnary)
  have hPrio := ComputableInPolyTime.mapWith hPrioCell h2N2
    (ComputableInPolyTime.range.comp hNumS)
  apply computableInPolyTime_rawDPW_ofRep
  exact computableInPolyTime_congr (hNumS.prod (hInit.prod (hStep.prod hPrio)))
    fun ⟨⟨A, R⟩, M⟩ => rfl

end

end Papers.arxiv_2307_05076
