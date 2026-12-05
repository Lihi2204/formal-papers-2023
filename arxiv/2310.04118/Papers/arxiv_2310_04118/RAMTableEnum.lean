module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.RAMTableOps

import Mathlib.Tactic.Linarith

/-!
# Verified Constant-Delay Single-Table `URAM` Enumerator and `finRange` Helpers

This module provides:
1. `dlEnumInit`, `dlEnumNext`, `dlEnum_spec`: a read-only (zero memory writes) constant-delay
   `URAM` enumerator for any `keyAr = 0` `DLTable`, enumerating all non-zero entries without
   duplicates in `valAr + 4` steps per output.
2. Shared `List.finRange` and `List.foldl` helpers used by `RAMIterators`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Single-Table Constant-Delay Enumerator (`keyAr = 0` `DLTable`) -/

/-- Initialize single-table cursor for a `keyAr = 0` `DLTable` at bank `B`:
stores `head[0]` in `nidReg`, using scratch register `s0`. Writes NO memory. -/
@[expose] public def dlEnumInit (B nidReg s0 : ℕ) : URAMStmt :=
  .seq (.instr (.nConst s0 0)) (.instr (.nLoad nidReg (B + 2) s0))

/-- Advance single-table cursor for a `keyAr = 0` `DLTable` at bank `B`:
if `nidReg = 0` sets `doneReg := 1`; else sets `doneReg := 0`, reads coordinates & weight into
`(outRegs, outKReg)`, and advances `nidReg := next[nidReg]`. Writes NO memory. -/
@[expose] public def dlEnumNext (B : ℕ) {valAr : ℕ} (nidReg doneReg : ℕ)
    (outRegs : Fin valAr → ℕ) (outKReg : ℕ) : URAMStmt :=
  .ifnz nidReg
    (URAMStmt.seqList [
      .instr (.nConst doneReg 0),
      dlReadNodeProg B nidReg outRegs outKReg,
      .instr (.nLoad nidReg (B + 4) nidReg)
    ])
    (.instr (.nConst doneReg 1))

public theorem dlEnumInit_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B nidReg s0 : ℕ) : (dlEnumInit B nidReg s0).Valid ops := ⟨trivial, trivial⟩

public theorem dlEnumNext_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B : ℕ) {valAr : ℕ} (nidReg doneReg : ℕ) (outRegs : Fin valAr → ℕ) (outKReg : ℕ) :
    (dlEnumNext B nidReg doneReg outRegs outKReg).Valid ops :=
  ⟨URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact dlReadNodeProg_valid ops _ _ _ _
    · trivial, trivial⟩

/-- Full specification of `dlEnumInit` + `dlEnumNext`: enumerates every `(v, M Fin.elim0 v)`
with `M Fin.elim0 v ≠ 0`, without duplicates, with delay `valAr + 4`. -/
public theorem dlEnum_spec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {B valAr : ℕ} {M : (Fin 0 → ℕ+) → (Fin valAr → ℕ+) → K}
    {nidReg doneReg : ℕ} {outRegs : Fin valAr → ℕ} {outKReg s0 : ℕ}
    (hinj : Function.Injective outRegs)
    (hnid_done : nidReg ≠ doneReg)
    (hnid_out : ∀ j, outRegs j ≠ nidReg)
    (hdone_out : ∀ j, outRegs j ≠ doneReg)
    {σ : URAMState K} (hinv : DLRep B 0 valAr M σ) :
    ∃ σ₀ outs,
      URAMExec ops (dlEnumInit B nidReg s0) σ σ₀ 2 ∧
      EnumTrace ops (dlEnumNext B nidReg doneReg outRegs outKReg) doneReg outRegs outKReg
        (valAr + 4) σ₀ outs ∧
      outs.Nodup ∧
      ∀ p : (Fin valAr → ℕ+) × K, p ∈ outs ↔ p.2 = M Fin.elim0 p.1 ∧ p.2 ≠ 0 := by
  let k0 : Fin 0 → ℕ+ := Fin.elim0
  let σ₁ := (URAMInstr.nConst s0 0).step ops σ
  let σ₀ := (URAMInstr.nLoad nidReg (B + 2) s0).step ops σ₁
  have hex₀ : URAMExec ops (dlEnumInit B nidReg s0) σ σ₀ 2 := .seq (.instr _ _) (.instr _ _)
  have hhead₀ : σ₀.nReg nidReg = σ.nMem (B + 2) (encodePNatTuple k0) := by
    simp [σ₀, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, encodePNatTuple_eq]
  let L := hinv.buckets k0
  have hlink := hinv.linked k0
  have htrace : ∀ (suff pref : List ℕ), L = pref ++ suff →
      ∀ (τ : URAMState K),
        τ.nMem = σ.nMem → τ.kMem = σ.kMem →
        τ.nReg nidReg = listHeadOrZero suff →
        EnumTrace ops (dlEnumNext B nidReg doneReg outRegs outKReg) doneReg outRegs outKReg
          (valAr + 4) τ (suff.map fun u => (hinv.valOf u, M k0 (hinv.valOf u))) := by
    intro suff
    induction suff with
    | nil =>
      intro pref _ τ _ _ hnid0
      let τ' := (URAMInstr.nConst doneReg 1).step ops τ
      exact .stop (.ifnz_false hnid0 (.instr _ _)) (by omega)
        (by simp [URAMInstr.step_eq, URAMState.setNReg_eq])
    | cons u rest ih =>
      intro pref hEq τ hnm hkm hreg
      have hu_mem : u ∈ L := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
      have hu_pos : 0 < u := hlink.pos u hu_mem
      have hreg_u : τ.nReg nidReg = u := hreg
      have hne0 : τ.nReg nidReg ≠ 0 := by rw [hreg_u]; omega
      let τ₁ := (URAMInstr.nConst doneReg 0).step ops τ
      let hinv₁ : DLRep B 0 valAr M τ₁ := hinv.frame fun b _ _ =>
        ⟨congrFun hnm.symm b, congrFun hkm.symm b⟩
      have hreg₁ : τ₁.nReg nidReg = u := by
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hnid_done, hreg_u]
      have hu_mem₁ : u ∈ hinv₁.buckets k0 := hu_mem
      rcases dlReadNodeProg_exec ops hinj hnid_out hinv₁ hu_mem₁ hreg₁ (kDst := outKReg) with
        ⟨τ₂, hex₂, hk₂, hout₂, hnm₂, hkm₂, hpres₂, _⟩
      let τ₃ := (URAMInstr.nLoad nidReg (B + 4) nidReg).step ops τ₂
      have hnid₂ : τ₂.nReg nidReg = u :=
        (hpres₂ nidReg (fun j => (hnid_out j).symm)).trans hreg₁
      have hdone₂ : τ₂.nReg doneReg = 0 := by
        rw [hpres₂ doneReg (fun j => (hdone_out j).symm)]
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
      have hdone₃ : τ₃.nReg doneReg = 0 := by
        simp [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hnid_done.symm,
          hdone₂]
      have hout₃ : ∀ j, τ₃.nReg (outRegs j) = (hinv.valOf u j).val := fun j => by
        simp [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne (hnid_out j),
          hout₂ j]
        rfl
      have hk₃ : τ₃.kReg outKReg = M k0 (hinv.valOf u) := hk₂
      have hnext_u : σ.nMem (B + 4) u = listHeadOrZero rest := by
        have hEq' : hinv.buckets k0 = pref ++ u :: rest := hEq
        cases rest with
        | nil =>
          have hlast := hlink.next_last (by rw [hEq']; simp)
          have heq : (hinv.buckets k0)[(hinv.buckets k0).length - 1]'(by rw [hEq']; simp) = u := by
            have aux : ∀ l : List ℕ, l = pref ++ [u] →
                ∀ h : l.length - 1 < l.length, l[l.length - 1]'h = u := by
              rintro _ rfl _; rw [List.getElem_append_right (by simp)]; simp
            exact aux (hinv.buckets k0) hEq' _
          rwa [heq] at hlast
        | cons w ws =>
          have hadj := (hlink.adj pref.length (by rw [hEq']; simp)).1
          have he1 : (hinv.buckets k0)[pref.length]'(by rw [hEq']; simp) = u := by
            have aux : ∀ l : List ℕ, l = pref ++ u :: w :: ws →
                ∀ h : pref.length < l.length, l[pref.length]'h = u := by
              rintro _ rfl _; simp
            exact aux (hinv.buckets k0) hEq' _
          have he2 : (hinv.buckets k0)[pref.length + 1]'(by rw [hEq']; simp) = w := by
            have aux : ∀ l : List ℕ, l = pref ++ u :: w :: ws →
                ∀ h : pref.length + 1 < l.length, l[pref.length + 1]'h = w := by
              rintro _ rfl _; rw [List.getElem_append_right (by omega)]; simp
            exact aux (hinv.buckets k0) hEq' _
          rwa [he1, he2] at hadj
      have hnid₃ : τ₃.nReg nidReg = listHeadOrZero rest := by
        have h1 : τ₃.nReg nidReg = τ₂.nMem (B + 4) (τ₂.nReg nidReg) := by
          simp [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq]
        rw [h1, hnm₂, show τ₁.nMem = τ.nMem from rfl, hnm, hnid₂, hnext_u]
      have hrest := ih (pref ++ [u]) (by simpa [List.append_assoc] using hEq) τ₃
        (hnm₂.trans hnm) (hkm₂.trans hkm) hnid₃
      have hpos : ∀ j, 0 < τ₃.nReg (outRegs j) := fun j => by
        rw [hout₃ j]; exact (hinv.valOf u j).pos
      have hexStep : URAMExec ops (dlEnumNext B nidReg doneReg outRegs outKReg) τ τ₃
          (1 + (valAr + 1 + 1) + 1) :=
        .ifnz_true hne0 (.seq (.instr _ _) (.seq hex₂ (.instr _ _)))
      have hemit := EnumTrace.emit hexStep (by omega) hdone₃ hpos hrest
      have hfn : (fun j => (⟨τ₃.nReg (outRegs j), hpos j⟩ : ℕ+)) = hinv.valOf u :=
        funext fun j => PNat.eq (hout₃ j)
      rw [List.map_cons, ← hk₃, ← hfn]
      exact hemit
  let outs := L.map fun u => (hinv.valOf u, M k0 (hinv.valOf u))
  refine ⟨σ₀, outs, hex₀, htrace L [] rfl σ₀ rfl rfl (hhead₀.trans hlink.head_eq), ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hlink.nodup
    intro u₁ hu₁ u₂ hu₂ heq
    have hv : hinv.valOf u₁ = hinv.valOf u₂ := congrArg Prod.fst heq
    have h1 := (hinv.node_sound k0 u₁ hu₁).2.2.2
    have h2 := (hinv.node_sound k0 u₂ hu₂).2.2.2
    rw [← h1, ← h2, hv]
  · intro ⟨v, kv⟩
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨rfl, (hinv.node_sound k0 u hu).1⟩
    · rintro ⟨hkv, hne⟩
      dsimp only at hkv hne
      subst hkv
      rcases hinv.lookup_nonzero k0 v hne with ⟨u, hu, rfl, _⟩
      exact List.mem_map.mpr ⟨u, hu, rfl⟩

/-! ## 2. Shared `List.foldl` and `List.finRange` Helpers -/

public theorem foldl_mul_pull {α K : Type*} [CommSemiring K] (l : List α) (f : α → K) (a : K) :
    l.foldl (fun acc j => acc * f j) a = a * l.foldl (fun acc j => acc * f j) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, one_mul]; rw [ih (a * f x), ih (f x), mul_assoc]

public theorem finRange_filter_ge_step (n k : ℕ) (hk : k < n) :
    (List.finRange n).filter (fun j : Fin n => k ≤ j.val) =
      ⟨k, hk⟩ :: (List.finRange n).filter (fun j : Fin n => k + 1 ≤ j.val) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [List.finRange_succ, List.filter_cons, List.filter_cons]
    cases k with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_le, decide_true, ↓reduceIte,
        show ¬(0 + 1 ≤ 0) by omega, decide_false, Bool.false_eq_true, List.filter_map,
        Function.comp_def, Fin.val_succ, Nat.succ_le_succ_iff]
      rfl
    | succ k' =>
      have h1 : ¬(k' + 1 ≤ 0) := by omega
      have h2 : ¬(k' + 1 + 1 ≤ 0) := by omega
      simp only [Fin.val_zero, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_map, Function.comp_def, Fin.val_succ, Nat.succ_le_succ_iff]
      have hmap := congrArg (List.map Fin.succ) (ih k' (by omega))
      simpa [List.map_cons] using hmap

public theorem finRange_filter_le_step (n k : ℕ) (hk : k + 1 < n) :
    (List.finRange n).filter (fun i : Fin n => i.val ≤ k + 1) =
      (List.finRange n).filter (fun i : Fin n => i.val ≤ k) ++ [⟨k + 1, hk⟩] := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [List.finRange_succ, List.filter_cons, List.filter_cons]
    simp only [Fin.val_zero, Nat.zero_le, decide_true, ↓reduceIte, List.cons_append]
    congr 1
    rw [List.filter_map, List.filter_map]
    cases k with
    | zero =>
      cases n with
      | zero => omega
      | succ n' =>
        rw [List.finRange_succ, List.filter_cons, List.filter_cons]
        simp only [Function.comp_def, Fin.val_zero, Fin.val_succ,
          show (1 : ℕ) ≤ 1 by omega, show ¬((1 : ℕ) ≤ 0) by omega,
          decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_map, List.map_cons]
        have h0 :
            (List.finRange n').filter (fun x : Fin n' => decide (x.val + 1 + 1 ≤ 1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x _; simp
        have h1 :
            (List.finRange n').filter (fun x : Fin n' => decide (x.val + 1 + 1 ≤ 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x _; simp
        rw [h0, h1]
        rfl
    | succ k' =>
      simp only [Function.comp_def, Fin.val_succ, Nat.succ_le_succ_iff]
      have hmap := congrArg (List.map Fin.succ) (ih k' (by omega))
      simpa [List.map_append] using hmap

public theorem finRange_filter_le_zero (n : ℕ) (hn : 0 < n) :
    (List.finRange n).filter (fun i : Fin n => i.val ≤ 0) = [⟨0, hn⟩] := by
  cases n with
  | zero => omega
  | succ n' =>
    rw [List.finRange_succ, List.filter_cons, List.filter_map]
    simp only [Fin.val_zero, Nat.zero_le, decide_true, ↓reduceIte, Function.comp_def, Fin.val_succ]
    have hemp : (List.finRange n').filter (fun x : Fin n' => decide (x.val + 1 ≤ 0)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x _; simp
    rw [hemp]; rfl

/-! ## Full-Reduced Multi-Level Bucket-Tree Cursor (`CursorPlan`) -/

/-- Specification of one level in a fixed-depth bucket-tree cursor over `nVars` variable registers
`0, ..., nVars - 1`. -/
public structure CursorLevel (nVars : ℕ) where
  /-- Base memory bank of the `DLTable` at this level. -/
  bank : ℕ
  /-- Number of key coordinates for bucket lookup at this level. -/
  keyAr : ℕ
  /-- Number of value coordinates yielded by this level. -/
  valAr : ℕ
  /-- Variable register indices supplying the lookup key. -/
  keyVars : Fin keyAr → Fin nVars
  /-- Variable register indices populated by this level's value tuple. -/
  valVars : Fin valAr → Fin nVars
  valVars_inj : Function.Injective valVars

/-- A fixed-depth `m`-level bucket-tree cursor layout:
- Variable registers: `0, ..., nVars - 1`
- Per-level node-ID registers: `nidReg i = nVars + i`
- Per-level weight `kReg`s: `kReg i = i`
- Output registers: `outReg j = nVars + m + j` (for `j : Fin outAr`), `outKReg = m`
- Control registers: `doneReg = nVars + m + outAr`, `hasNextReg = nVars + m + outAr + 1`
- Scratch registers: starting at `scratchBase = nVars + m + outAr + 2`. -/
public structure CursorPlan (nVars m outAr : ℕ) where
  /-- Per-level table layout for each depth `i : Fin m`. -/
  level : Fin m → CursorLevel nVars
  /-- Variable register indices projected to the output tuple. -/
  headVars : Fin outAr → Fin nVars
  key_earlier : ∀ (i : Fin m) (r : Fin (level i).keyAr),
    ∃ (j : Fin m) (_ : j.val < i.val) (q : Fin (level j).valAr),
      (level j).valVars q = (level i).keyVars r
  val_disjoint : ∀ (i j : Fin m) (p : Fin (level i).valAr) (q : Fin (level j).valAr),
    (level i).valVars p = (level j).valVars q → i = j
  val_cover : ∀ v : Fin nVars, ∃ (i : Fin m) (p : Fin (level i).valAr), (level i).valVars p = v

namespace CursorPlan

variable {nVars m outAr : ℕ}

/-- Node-ID `ℕ`-register for cursor level `i`. -/
@[expose] public def nidReg (_ : CursorPlan nVars m outAr) (i : Fin m) : ℕ := nVars + i.val
/-- Output coordinate `ℕ`-register for head position `j`. -/
@[expose] public def outReg (_ : CursorPlan nVars m outAr) (j : Fin outAr) : ℕ :=
  nVars + m + j.val
/-- `ℕ`-register flag set to `1` once enumeration finishes. -/
@[expose] public def doneReg (_ : CursorPlan nVars m outAr) : ℕ := nVars + m + outAr
/-- `ℕ`-register flag indicating a buffered tuple ready to emit. -/
@[expose] public def hasNextReg (_ : CursorPlan nVars m outAr) : ℕ := nVars + m + outAr + 1
/-- Base scratch `ℕ`-register index. -/
@[expose] public def scratchBase (_ : CursorPlan nVars m outAr) : ℕ := nVars + m + outAr + 2
/-- Output weight `K`-register index. -/
@[expose] public def outKReg (_ : CursorPlan nVars m outAr) : ℕ := m

/-- Key `ℕ`-register indices for cursor level `i`. -/
@[expose] public def keyRegs (P : CursorPlan nVars m outAr) (i : Fin m) :
    Fin (P.level i).keyAr → ℕ :=
  fun r => ((P.level i).keyVars r).val

/-- Value `ℕ`-register indices for cursor level `i`. -/
@[expose] public def valRegs (P : CursorPlan nVars m outAr) (i : Fin m) :
    Fin (P.level i).valAr → ℕ :=
  fun q => ((P.level i).valVars q).val

/-- Reset levels `idx, ..., m - 1` along the leftmost bucket path. Writes NO memory. -/
@[expose] public def resetFrom (P : CursorPlan nVars m outAr) (idx : ℕ) : URAMStmt :=
  if h : idx < m then
    let i : Fin m := ⟨idx, h⟩
    URAMStmt.seqList [
      dlHeadProg (P.level i).bank (P.keyRegs i) (P.nidReg i) P.scratchBase,
      .ifnz (P.nidReg i)
        (.seq (dlReadNodeProg (P.level i).bank (P.nidReg i) (P.valRegs i) i.val)
          (resetFrom P (idx + 1)))
        (.instr (.nConst P.hasNextReg 0))
    ]
  else
    .instr (.nConst P.hasNextReg 1)
termination_by m - idx

/-- Advance level `idx` to its next node, resetting levels `> idx`, or backtrack to `idx - 1`. -/
@[expose] public def advanceFrom (P : CursorPlan nVars m outAr) : ℕ → URAMStmt
  | 0 =>
    if h : 0 < m then
      let i : Fin m := ⟨0, h⟩
      .seq (.instr (.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)))
        (.ifnz (P.nidReg i)
          (.seq (dlReadNodeProg (P.level i).bank (P.nidReg i) (P.valRegs i) i.val)
            (P.resetFrom 1))
          (.instr (.nConst P.hasNextReg 0)))
    else
      .instr (.nConst P.hasNextReg 0)
  | idx + 1 =>
    if h : idx + 1 < m then
      let i : Fin m := ⟨idx + 1, h⟩
      .seq (.instr (.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)))
        (.ifnz (P.nidReg i)
          (.seq (dlReadNodeProg (P.level i).bank (P.nidReg i) (P.valRegs i) i.val)
            (P.resetFrom (idx + 2)))
          (advanceFrom P idx))
    else
      advanceFrom P idx

/-- Copy current head coordinates into `outReg` and multiply all level weights into `outKReg`. -/
@[expose] public def emitCurrent (P : CursorPlan nVars m outAr) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst P.doneReg 0),
    URAMStmt.seqList ((List.finRange outAr).map fun j =>
      .instr (.nCopy (P.outReg j) (P.headVars j).val)),
    .instr (.kOne P.outKReg),
    URAMStmt.seqList ((List.finRange m).map fun i =>
      .instr (.kMul P.outKReg P.outKReg i.val))
  ]

/-- Cursor initialization program: positions the cursor at the leftmost full path. -/
@[expose] public def initProg (P : CursorPlan nVars m outAr) : URAMStmt := P.resetFrom 0

/-- Cursor next-tuple program: emits the current tuple and advances to the next path. -/
@[expose] public def nextProg (P : CursorPlan nVars m outAr) : URAMStmt :=
  .ifnz P.hasNextReg
    (.seq P.emitCurrent
      (if m = 0 then .instr (.nConst P.hasNextReg 0) else P.advanceFrom (m - 1)))
    (.instr (.nConst P.doneReg 1))

public theorem resetFrom_valid {K : Type*} [CommSemiring K] (P : CursorPlan nVars m outAr)
    (ops : URAMOps K) (idx : ℕ) :
    (P.resetFrom idx).Valid ops := by
  unfold resetFrom
  split_ifs with h
  · refine URAMStmt.seqList_valid ops fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact dlHeadProg_valid ops _ _ _ _
    · exact ⟨⟨dlReadNodeProg_valid ops _ _ _ _, resetFrom_valid P ops (idx + 1)⟩, trivial⟩
  · trivial
termination_by m - idx

public theorem advanceFrom_valid {K : Type*} [CommSemiring K] (P : CursorPlan nVars m outAr)
    (ops : URAMOps K) (idx : ℕ) :
    (P.advanceFrom idx).Valid ops := by
  induction idx with
  | zero =>
    unfold advanceFrom; split_ifs
    · exact ⟨trivial, ⟨⟨dlReadNodeProg_valid ops _ _ _ _, P.resetFrom_valid ops 1⟩, trivial⟩⟩
    · trivial
  | succ k ih =>
    unfold advanceFrom; split_ifs
    · exact ⟨trivial, ⟨⟨dlReadNodeProg_valid ops _ _ _ _, P.resetFrom_valid ops (k + 2)⟩, ih⟩⟩
    · exact ih

public theorem initProg_valid {K : Type*} [CommSemiring K] (P : CursorPlan nVars m outAr)
    (ops : URAMOps K) :
    P.initProg.Valid ops := P.resetFrom_valid ops 0

public theorem nextProg_valid {K : Type*} [CommSemiring K] (P : CursorPlan nVars m outAr)
    (ops : URAMOps K) :
    P.nextProg.Valid ops := by
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · refine URAMStmt.seqList_valid ops fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · trivial
    · exact URAMStmt.seqList_valid ops fun t ht => by
        rcases List.mem_map.mp ht with ⟨_, _, rfl⟩; trivial
    · trivial
    · exact URAMStmt.seqList_valid ops fun t ht => by
        rcases List.mem_map.mp ht with ⟨_, _, rfl⟩; trivial
  · split_ifs
    · trivial
    · exact P.advanceFrom_valid ops (m - 1)

/-- Maximum per-level cost constant for `resetFrom` / `advanceFrom`. -/
@[expose] public def levelStepBound (P : CursorPlan nVars m outAr) : ℕ :=
  (List.finRange m).foldl (fun acc i => acc + 7 * (P.level i).keyAr + (P.level i).valAr + 10) 10

/-- Full-reduction condition: every partial valuation matching levels `< i` (`i > 0`) extends to
at least one non-zero entry at level `i`. -/
@[expose] public def FullReduced {K : Type*} [Zero K] (P : CursorPlan nVars m outAr)
    (M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K) : Prop :=
  ∀ (i : Fin m) (ν : Fin nVars → ℕ+),
    (∀ j : Fin m, j.val < i.val →
      M j (fun r => ν ((P.level j).keyVars r)) (fun q => ν ((P.level j).valVars q)) ≠ 0) →
    (i.val > 0 → ∃ v, M i (fun r => ν ((P.level i).keyVars r)) v ≠ 0)

public theorem nidReg_eq (P : CursorPlan nVars m outAr) (i : Fin m) :
    P.nidReg i = nVars + i.val := rfl
public theorem outReg_eq (P : CursorPlan nVars m outAr) (j : Fin outAr) :
    P.outReg j = nVars + m + j.val := rfl
public theorem doneReg_eq (P : CursorPlan nVars m outAr) :
    P.doneReg = nVars + m + outAr := rfl
public theorem hasNextReg_eq (P : CursorPlan nVars m outAr) :
    P.hasNextReg = nVars + m + outAr + 1 := rfl
public theorem scratchBase_eq (P : CursorPlan nVars m outAr) :
    P.scratchBase = nVars + m + outAr + 2 := rfl
public theorem outKReg_eq (P : CursorPlan nVars m outAr) : P.outKReg = m := rfl
public theorem keyRegs_eq (P : CursorPlan nVars m outAr) (i : Fin m) :
    P.keyRegs i = fun r => ((P.level i).keyVars r).val := rfl
public theorem nextProg_eq (P : CursorPlan nVars m outAr) :
    P.nextProg = .ifnz P.hasNextReg
      (.seq P.emitCurrent
        (if m = 0 then .instr (.nConst P.hasNextReg 0) else P.advanceFrom (m - 1)))
      (.instr (.nConst P.doneReg 1)) := rfl
public theorem resetFrom_eq (P : CursorPlan nVars m outAr) (idx : ℕ) :
    P.resetFrom idx =
      if h : idx < m then
        let i : Fin m := ⟨idx, h⟩
        URAMStmt.seqList [
          dlHeadProg (P.level i).bank (P.keyRegs i) (P.nidReg i) P.scratchBase,
          .ifnz (P.nidReg i)
            (.seq (dlReadNodeProg (P.level i).bank (P.nidReg i) (P.valRegs i) i.val)
              (P.resetFrom (idx + 1)))
            (.instr (.nConst P.hasNextReg 0))
        ]
      else .instr (.nConst P.hasNextReg 1) := by
  rw [resetFrom]
public theorem advanceFrom_zero (P : CursorPlan nVars m outAr) :
    P.advanceFrom 0 =
      if h : 0 < m then
        let i : Fin m := ⟨0, h⟩
        .seq (.instr (.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)))
          (.ifnz (P.nidReg i)
            (.seq (dlReadNodeProg (P.level i).bank (P.nidReg i) (P.valRegs i) i.val)
              (P.resetFrom 1))
            (.instr (.nConst P.hasNextReg 0)))
      else .instr (.nConst P.hasNextReg 0) := rfl
public theorem advanceFrom_succ (P : CursorPlan nVars m outAr) (idx : ℕ) :
    P.advanceFrom (idx + 1) =
      if h : idx + 1 < m then
        let i : Fin m := ⟨idx + 1, h⟩
        .seq (.instr (.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)))
          (.ifnz (P.nidReg i)
            (.seq (dlReadNodeProg (P.level i).bank (P.nidReg i) (P.valRegs i) i.val)
              (P.resetFrom (idx + 2)))
            (P.advanceFrom idx))
      else P.advanceFrom idx := rfl

end CursorPlan

end

end Papers.arxiv_2310_04118
