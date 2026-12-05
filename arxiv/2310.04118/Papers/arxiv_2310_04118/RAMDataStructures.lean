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

public import Papers.arxiv_2310_04118.Complexity

import Mathlib.Tactic.Linarith

/-!
# Verified `URAM` Data Structures: Tuple Encoders, Doubly-Linked Lists, and Read/Scan Primitives

This module builds the foundational `URAM` data structures and read/traversal primitives used
across the upper-bound and lower-bound constructions for free-connex and q-hierarchical queries:

1. **Shift & Frame Combinators**: `URAMStmt.writesNBank_shift`, `URAMStmt.writesKBank_shift`,
   `EnumTrace.mono`, `EnumTrace.shift`, and `URAMStmt.seqList` bank-write lemmas.
2. **Tuple Encoder (`progEncodeTuple`)**: `7 * k + 1`-step `URAM` routine computing `encodeTuple`
   of `k` natural-number registers without touching memory.
3. **Doubly-Linked List Invariant (`DLLinked`)**: `dlLinked_nil`, `dlLinked_frame`,
   `dlLinked_prepend`, and `dlLinked_unlink`.
4. **Doubly-Linked Bucketed Table (`DLRep` / `DLInv`)**: zero-initialized multi-bank hash-free
   table mapping `(Fin keyAr → ℕ+) × (Fin valAr → ℕ+) → K` via Cantor-paired addressing, together
   with verified `O(keyAr + valAr)`-step read primitives (`dlLookupProg`, `dlHeadProg`,
   `dlReadNodeProg`) and bucket traversal loop (`dlForEachLoop`). Mutating operations (`dlSetProg`,
   `dlAddProg`) live in `RAMTableOps.lean`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. `URAM` Shift, Frame, and `EnumTrace` Combinators -/

public theorem URAMInstr.writesNBank_shift (shiftR shiftB : ℕ) (i : URAMInstr) (b : ℕ) :
    b ∈ (i.shift shiftR shiftB).writesNBank ↔ ∃ b₀ ∈ i.writesNBank, b = b₀ + shiftB := by
  cases i <;> simp [URAMInstr.shift_eq, URAMInstr.writesNBank_eq]

public theorem URAMInstr.writesKBank_shift (shiftR shiftB : ℕ) (i : URAMInstr) (b : ℕ) :
    b ∈ (i.shift shiftR shiftB).writesKBank ↔ ∃ b₀ ∈ i.writesKBank, b = b₀ + shiftB := by
  cases i <;> simp [URAMInstr.shift_eq, URAMInstr.writesKBank_eq]

public theorem URAMStmt.writesNBank_shift (shiftR shiftB : ℕ) (s : URAMStmt) (b : ℕ) :
    b ∈ (s.shift shiftR shiftB).writesNBank ↔ ∃ b₀ ∈ s.writesNBank, b = b₀ + shiftB := by
  induction s with
  | skip => simp
  | instr i => exact URAMInstr.writesNBank_shift shiftR shiftB i b
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [URAMStmt.shift_seq, URAMStmt.writesNBank_seq, Finset.mem_union, ih₁, ih₂]
    exact ⟨fun h => h.elim (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inl hb, heq⟩)
        (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inr hb, heq⟩),
      fun ⟨b₀, hb, heq⟩ => hb.elim (fun h1 => Or.inl ⟨b₀, h1, heq⟩)
        (fun h2 => Or.inr ⟨b₀, h2, heq⟩)⟩
  | ifnz _ s₁ s₂ ih₁ ih₂ =>
    simp only [URAMStmt.shift_ifnz, URAMStmt.writesNBank_ifnz, Finset.mem_union, ih₁, ih₂]
    exact ⟨fun h => h.elim (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inl hb, heq⟩)
        (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inr hb, heq⟩),
      fun ⟨b₀, hb, heq⟩ => hb.elim (fun h1 => Or.inl ⟨b₀, h1, heq⟩)
        (fun h2 => Or.inr ⟨b₀, h2, heq⟩)⟩
  | whileNz _ body ih => exact ih

public theorem URAMStmt.writesKBank_shift (shiftR shiftB : ℕ) (s : URAMStmt) (b : ℕ) :
    b ∈ (s.shift shiftR shiftB).writesKBank ↔ ∃ b₀ ∈ s.writesKBank, b = b₀ + shiftB := by
  induction s with
  | skip => simp
  | instr i => exact URAMInstr.writesKBank_shift shiftR shiftB i b
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [URAMStmt.shift_seq, URAMStmt.writesKBank_seq, Finset.mem_union, ih₁, ih₂]
    exact ⟨fun h => h.elim (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inl hb, heq⟩)
        (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inr hb, heq⟩),
      fun ⟨b₀, hb, heq⟩ => hb.elim (fun h1 => Or.inl ⟨b₀, h1, heq⟩)
        (fun h2 => Or.inr ⟨b₀, h2, heq⟩)⟩
  | ifnz _ s₁ s₂ ih₁ ih₂ =>
    simp only [URAMStmt.shift_ifnz, URAMStmt.writesKBank_ifnz, Finset.mem_union, ih₁, ih₂]
    exact ⟨fun h => h.elim (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inl hb, heq⟩)
        (fun ⟨b₀, hb, heq⟩ => ⟨b₀, Or.inr hb, heq⟩),
      fun ⟨b₀, hb, heq⟩ => hb.elim (fun h1 => Or.inl ⟨b₀, h1, heq⟩)
        (fun h2 => Or.inr ⟨b₀, h2, heq⟩)⟩
  | whileNz _ body ih => exact ih

public theorem URAMStmt.writesNBank_seqList {ss : List URAMStmt} {b : ℕ}
    (hb : b ∈ (URAMStmt.seqList ss).writesNBank) :
    ∃ s ∈ ss, b ∈ s.writesNBank := by
  induction ss with
  | nil => simp at hb
  | cons s rest ih =>
    cases rest with
    | nil => exact ⟨s, List.mem_cons_self, hb⟩
    | cons s' rs =>
      simp only [URAMStmt.seqList_cons_cons, URAMStmt.writesNBank_seq, Finset.mem_union] at hb
      rcases hb with h1 | h2
      · exact ⟨s, List.mem_cons_self, h1⟩
      · rcases ih h2 with ⟨t, ht, hbt⟩
        exact ⟨t, List.mem_cons_of_mem s ht, hbt⟩

public theorem URAMStmt.writesKBank_seqList {ss : List URAMStmt} {b : ℕ}
    (hb : b ∈ (URAMStmt.seqList ss).writesKBank) :
    ∃ s ∈ ss, b ∈ s.writesKBank := by
  induction ss with
  | nil => simp at hb
  | cons s rest ih =>
    cases rest with
    | nil => exact ⟨s, List.mem_cons_self, hb⟩
    | cons s' rs =>
      simp only [URAMStmt.seqList_cons_cons, URAMStmt.writesKBank_seq, Finset.mem_union] at hb
      rcases hb with h1 | h2
      · exact ⟨s, List.mem_cons_self, h1⟩
      · rcases ih h2 with ⟨t, ht, hbt⟩
        exact ⟨t, List.mem_cons_of_mem s ht, hbt⟩

/-- Monotonicity of `EnumTrace` in the delay bound. -/
public theorem EnumTrace.mono {K : Type*} [CommSemiring K] {ops : URAMOps K} {outAr : ℕ}
    {next : URAMStmt} {doneReg : ℕ} {outRegs : Fin outAr → ℕ} {outKReg d₁ d₂ : ℕ}
    {σ : URAMState K} {outs : List ((Fin outAr → ℕ+) × K)}
    (hd : d₁ ≤ d₂) (h : EnumTrace ops next doneReg outRegs outKReg d₁ σ outs) :
    EnumTrace ops next doneReg outRegs outKReg d₂ σ outs := by
  induction h with
  | stop hex ht hdone => exact .stop hex (le_trans ht hd) hdone
  | emit hex ht hnot hpos _ ih => exact .emit hex (le_trans ht hd) hnot hpos ih

/-- Shifting an `EnumTrace` by `(shiftR, shiftB)` over a spliced background state `σ`. -/
public theorem EnumTrace.shift {K : Type*} [CommSemiring K] {ops : URAMOps K} {outAr : ℕ}
    (shiftR shiftB : ℕ) {next : URAMStmt} {doneReg : ℕ} {outRegs : Fin outAr → ℕ}
    {outKReg delayBound : ℕ} {τ : URAMState K} {outs : List ((Fin outAr → ℕ+) × K)}
    (h : EnumTrace ops next doneReg outRegs outKReg delayBound τ outs) (σ : URAMState K) :
    EnumTrace ops (next.shift shiftR shiftB) (doneReg + shiftR) (fun j => outRegs j + shiftR)
      (outKReg + shiftR) delayBound (σ.spliceShift shiftR shiftB τ) outs := by
  have hnReg : ∀ (τ' : URAMState K) r,
      (σ.spliceShift shiftR shiftB τ').nReg (r + shiftR) = τ'.nReg r := fun τ' r => by
    simp [URAMState.spliceShift_eq, show ¬ r + shiftR < shiftR by omega]
  have hkReg : ∀ (τ' : URAMState K) r,
      (σ.spliceShift shiftR shiftB τ').kReg (r + shiftR) = τ'.kReg r := fun τ' r => by
    simp [URAMState.spliceShift_eq, show ¬ r + shiftR < shiftR by omega]
  induction h with
  | stop hex ht hdone =>
    refine .stop (hex.shift shiftR shiftB σ) ht ?_
    rw [hnReg]; exact hdone
  | @emit _ τ' _ _ hex ht hnot hpos _ ih =>
    have hpos' : ∀ j : Fin outAr,
        0 < (σ.spliceShift shiftR shiftB τ').nReg (outRegs j + shiftR) := fun j => by
      rw [hnReg]; exact hpos j
    have heq : (fun j : Fin outAr =>
        (⟨(σ.spliceShift shiftR shiftB τ').nReg (outRegs j + shiftR), hpos' j⟩ : ℕ+)) =
        (fun j => ⟨τ'.nReg (outRegs j), hpos j⟩) := by
      funext j; exact PNat.eq (hnReg τ' (outRegs j))
    have htr := EnumTrace.emit (hex.shift shiftR shiftB σ) ht
      (by rw [hnReg]; exact hnot) hpos' ih
    rwa [heq, hkReg] at htr

/-! ## 2. `URAM` Tuple Encoder (`progEncodeTuple`) -/

/-- Compute `encodeTuple (fun j => nReg (regs j))` into `dst` using scratch registers `t₁, t₂`. -/
@[expose] public def progEncodeTuple : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ → ℕ → ℕ → URAMStmt
  | 0, _, dst, _, _ => .instr (.nConst dst 0)
  | _ + 1, regs, dst, t₁, t₂ =>
    .seq (progEncodeTuple (fun i => regs i.succ) dst t₁ t₂)
      (progCantorPair dst (regs 0) dst t₁ t₂)

public theorem progEncodeTuple_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {k : ℕ} (regs : Fin k → ℕ) (dst t₁ t₂ : ℕ) :
    (progEncodeTuple regs dst t₁ t₂).Valid ops := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih _, progCantorPair_valid ops _ _ _ _ _⟩

public theorem progEncodeTuple_writesNBank {k : ℕ} (regs : Fin k → ℕ) (dst t₁ t₂ : ℕ) :
    (progEncodeTuple regs dst t₁ t₂).writesNBank = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [progEncodeTuple, ih, progCantorPair_eq,
      URAMInstr.writesNBank_eq]

public theorem progEncodeTuple_writesKBank {k : ℕ} (regs : Fin k → ℕ) (dst t₁ t₂ : ℕ) :
    (progEncodeTuple regs dst t₁ t₂).writesKBank = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [progEncodeTuple, ih, progCantorPair_eq,
      URAMInstr.writesKBank_eq]

/-- Exact specification of `progEncodeTuple`: runs in `7 * k + 1` steps, writes `encodeTuple` into
`dst`, and preserves all memory and all registers outside `{dst, t₁, t₂}`. -/
public theorem progEncodeTuple_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {k : ℕ} (regs : Fin k → ℕ) {dst t₁ t₂ : ℕ}
    (h12 : t₁ ≠ t₂) (h1d : t₁ ≠ dst) (h2d : t₂ ≠ dst)
    (hdisj : ∀ j : Fin k, regs j ≠ dst ∧ regs j ≠ t₁ ∧ regs j ≠ t₂)
    (σ : URAMState K) :
    ∃ σ', URAMExec ops (progEncodeTuple regs dst t₁ t₂) σ σ' (7 * k + 1) ∧
      σ'.nReg dst = encodeTuple (fun j => σ.nReg (regs j)) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      ∀ r, r ≠ dst → r ≠ t₁ → r ≠ t₂ → σ'.nReg r = σ.nReg r := by
  induction k with
  | zero =>
    refine ⟨(URAMInstr.nConst dst 0).step ops σ, .instr _ _, ?_, rfl, rfl, rfl, ?_⟩
    · simp [URAMInstr.step_eq, URAMState.setNReg_eq]
    · intro r hrd _ _; simp [URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hrd]
  | succ k ih =>
    rcases ih (fun i => regs i.succ) (fun i => hdisj i.succ) with
      ⟨σ₁, hex₁, hdst₁, hnm₁, hkm₁, hkr₁, hreg₁⟩
    rcases progCantorPair_exec ops h12 h1d h2d σ₁ (dst := dst) (r₁ := regs 0) with
      ⟨σ₂, hex₂, hdst₂, hnm₂, hkm₂, hkr₂, hreg₂⟩
    have hstep : 7 * k + 1 + 7 = 7 * (k + 1) + 1 := by omega
    refine ⟨σ₂, hstep ▸ URAMExec.seq hex₁ hex₂, ?_, hnm₂.trans hnm₁, hkm₂.trans hkm₁,
      hkr₂.trans hkr₁, fun r h1 h2 h3 => (hreg₂ r h1 h2 h3).trans (hreg₁ r h1 h2 h3)⟩
    rw [hdst₂, hdst₁, hreg₁ (regs 0) (hdisj 0).1 (hdisj 0).2.1 (hdisj 0).2.2]
    rfl

/-! ## 3. Doubly-Linked List Invariant (`DLLinked`) -/

/-- Head element of a `List ℕ`, or `0` if empty (used as null pointer in `DLTable`). -/
@[expose] public def listHeadOrZero : List ℕ → ℕ
  | [] => 0
  | u :: _ => u

/-- `DLLinked head prev next L`: `L` is a duplicate-free list of positive node IDs linked by
`head`, `prev`, and `next`. -/
public structure DLLinked (head : ℕ) (prev next : ℕ → ℕ) (L : List ℕ) : Prop where
  nodup : L.Nodup
  pos : ∀ u ∈ L, 0 < u
  head_eq : head = listHeadOrZero L
  prev_head : ∀ h : 0 < L.length, prev (L[0]'h) = 0
  next_last : ∀ h : 0 < L.length, next (L[L.length - 1]'(by omega)) = 0
  adj : ∀ (i : ℕ) (hi : i + 1 < L.length),
    next (L[i]'(by omega)) = L[i + 1]'hi ∧
    prev (L[i + 1]'hi) = L[i]'(by omega)

public theorem dlLinked_nil (prev next : ℕ → ℕ) : DLLinked 0 prev next [] where
  nodup := List.nodup_nil
  pos _ h := nomatch h
  head_eq := rfl
  prev_head h := absurd h (Nat.not_lt_zero _)
  next_last h := absurd h (Nat.not_lt_zero _)
  adj _ h := absurd h (Nat.not_lt_zero _)

public theorem dlLinked_head_eq_zero_iff {head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : DLLinked head prev next L) : head = 0 ↔ L = [] := by
  cases L with
  | nil => simp [h.head_eq, listHeadOrZero]
  | cons u rest =>
    have hu : 0 < u := h.pos u List.mem_cons_self
    simp [h.head_eq, listHeadOrZero]; omega

/-- Preserving `DLLinked` when modifying `prev` and `next` outside `L`. -/
public theorem dlLinked_frame {head : ℕ} {prev prev' next next' : ℕ → ℕ} {L : List ℕ}
    (h : DLLinked head prev next L)
    (hp : ∀ u ∈ L, prev' u = prev u) (hn : ∀ u ∈ L, next' u = next u) :
    DLLinked head prev' next' L where
  nodup := h.nodup
  pos := h.pos
  head_eq := h.head_eq
  prev_head hl := by rw [hp _ (List.getElem_mem hl)]; exact h.prev_head hl
  next_last hl := by rw [hn _ (List.getElem_mem _)]; exact h.next_last hl
  adj i hi := by
    rw [hn _ (List.getElem_mem _), hp _ (List.getElem_mem hi)]
    exact h.adj i hi

/-- Prepending a fresh positive node `u ∉ L` to a doubly-linked list. -/
public theorem dlLinked_prepend {head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : DLLinked head prev next L) {u : ℕ} (hu : 0 < u) (hnot : u ∉ L) :
    DLLinked u
      (if head ≠ 0 then Function.update (Function.update prev u 0) head u
        else Function.update prev u 0)
      (Function.update next u head)
      (u :: L) := by
  cases L with
  | nil =>
    have hh : head = 0 := h.head_eq
    subst hh
    refine ⟨by simp, ?_, rfl, ?_, ?_, ?_⟩
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hu
    · intro _; simp
    · intro _; simp
    · intro i hi; simp at hi
  | cons w rest =>
    have hh : head = w := h.head_eq
    subst head
    have hw : 0 < w := h.pos w List.mem_cons_self
    have hne : w ≠ 0 := by omega
    have huw : u ≠ w := fun heq => hnot (heq ▸ List.mem_cons_self)
    rw [ite_eq_left hne]
    refine ⟨List.nodup_cons.mpr ⟨hnot, h.nodup⟩, ?_, rfl, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · exact h.pos x hx'
    · intro _
      simp only [List.getElem_cons_zero]
      rw [Function.update_of_ne huw, Function.update_self]
    · intro _
      have hlast : (u :: w :: rest)[(u :: w :: rest).length - 1]'(by simp) =
          (w :: rest)[(w :: rest).length - 1]'(by simp) := by simp
      rw [hlast]
      have hmem : (w :: rest)[(w :: rest).length - 1]'(by simp) ∈ w :: rest := List.getElem_mem _
      have hne_u : (w :: rest)[(w :: rest).length - 1]'(by simp) ≠ u := fun heq =>
        hnot (heq ▸ hmem)
      rw [Function.update_of_ne hne_u]
      exact h.next_last (by simp)
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ,
          Function.update_self, and_self]
      | succ j =>
        have hj : j + 1 < (w :: rest).length := by simp at hi ⊢; omega
        have hm₁ : (w :: rest)[j]'(by omega) ∈ w :: rest := List.getElem_mem _
        have hm₂ : rest[j]'(by simp at hj; omega) ∈ w :: rest :=
          List.mem_cons_of_mem w (List.getElem_mem _)
        have hne1 : (w :: rest)[j]'(by omega) ≠ u := fun heq => hnot (heq ▸ hm₁)
        have hne2 : rest[j]'(by simp at hj; omega) ≠ u := fun heq => hnot (heq ▸ hm₂)
        have hne2w : rest[j]'(by simp at hj; omega) ≠ w := by
          have hnd := List.nodup_iff_injective_getElem.mp h.nodup
          intro heq
          have : (⟨j + 1, hj⟩ : Fin (w :: rest).length) = ⟨0, by simp⟩ := hnd (by simpa using heq)
          simp at this
        simp only [List.getElem_cons_succ]
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2w, Function.update_of_ne hne2]
        exact h.adj j hj

/-- Unlinking an existing node `u` from `L = L₁ ++ u :: L₂`. -/
public theorem dlLinked_unlink {head : ℕ} {prev next : ℕ → ℕ} {L₁ L₂ : List ℕ} {u : ℕ}
    (h : DLLinked head prev next (L₁ ++ u :: L₂)) :
    let p := prev u
    let nx := next u
    let head' := if p = 0 then nx else head
    let next' := if p = 0 then next else Function.update next p nx
    let prev' := if nx = 0 then prev else Function.update prev nx p
    DLLinked head' prev' next' (L₁ ++ L₂) := by
  intro p nx head' next' prev'
  have hnd : (L₁ ++ u :: L₂).Nodup := h.nodup
  have hnd' : (L₁ ++ L₂).Nodup := by
    rw [List.nodup_append] at hnd ⊢
    rcases hnd with ⟨h1, h2, hdisj⟩
    refine ⟨h1, (List.nodup_cons.mp h2).2,
      fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem u hb)⟩
  have hpos' : ∀ x ∈ L₁ ++ L₂, 0 < x := fun x hx =>
    h.pos x (by
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem u h2))
  have hu_idx : (L₁ ++ u :: L₂)[L₁.length]'(by simp) = u := by simp
  have hp_cases : (L₁ = [] ∧ p = 0) ∨
      ∃ (h1 : 0 < L₁.length), p = L₁[L₁.length - 1]'(by omega) ∧ 0 < p := by
    cases L₁ with
    | nil =>
      left; refine ⟨rfl, ?_⟩
      simpa [p] using h.prev_head (by simp)
    | cons a as =>
      right
      have h1 : 0 < (a :: as).length := by simp
      have hadj := (h.adj ((a :: as).length - 1) (by simp)).2
      have heq1 : ((a :: as) ++ u :: L₂)[(a :: as).length - 1 + 1]'(by simp) = u := by
        rw [List.getElem_append_right (by simp)]; simp
      have heq2 : ((a :: as) ++ u :: L₂)[(a :: as).length - 1]'(by simp) =
          (a :: as)[(a :: as).length - 1]'(by simp) := List.getElem_append_left (by simp)
      rw [heq1, heq2] at hadj
      refine ⟨h1, hadj, ?_⟩
      rw [show p = (a :: as)[(a :: as).length - 1]'(by simp) from hadj]
      exact h.pos _ (List.mem_append_left _ (List.getElem_mem _))
  have hnx_cases : (L₂ = [] ∧ nx = 0) ∨
      ∃ (h2 : 0 < L₂.length), nx = L₂[0]'h2 ∧ 0 < nx := by
    cases L₂ with
    | nil =>
      left; refine ⟨rfl, ?_⟩
      have hlast := h.next_last (by simp)
      have heq : (L₁ ++ [u])[(L₁ ++ [u]).length - 1]'(by simp) = u := by
        rw [List.getElem_append_right (by simp)]; simp
      simpa [nx, heq] using hlast
    | cons b bs =>
      right
      have hadj := (h.adj L₁.length (by simp)).1
      have heq2 : (L₁ ++ u :: b :: bs)[L₁.length + 1]'(by simp) = b := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [hu_idx, heq2] at hadj
      refine ⟨by simp, hadj, ?_⟩
      rw [show nx = b from hadj]
      exact h.pos b (List.mem_append_right _ (List.mem_cons_of_mem u List.mem_cons_self))
  have hnot_in_L1 : ∀ h2 : 0 < L₂.length, ∀ i (hi : i < L₁.length), L₁[i]'hi ≠ L₂[0]'h2 := by
    intro h2 i hi heq
    have hdisj := (List.nodup_append.mp hnd).2.2
    exact hdisj _ (List.getElem_mem hi) _ (List.mem_cons_of_mem u (List.getElem_mem h2)) heq
  have hnot_in_L2 : ∀ h1 : 0 < L₁.length, ∀ j (hj : j < L₂.length),
      L₂[j]'hj ≠ L₁[L₁.length - 1]'(by omega) := by
    intro h1 j hj heq
    have hdisj := (List.nodup_append.mp hnd).2.2
    exact hdisj _ (List.getElem_mem _) _ (List.mem_cons_of_mem u (List.getElem_mem hj)) heq.symm
  refine ⟨hnd', hpos', ?_, ?_, ?_, ?_⟩
  · -- head_eq
    rcases hp_cases with ⟨rfl, hp0⟩ | ⟨h1, _, hppos⟩
    · simp only [head', hp0, ↓reduceIte, List.nil_append]
      rcases hnx_cases with ⟨rfl, hnx0⟩ | ⟨h2, hnx, _⟩
      · exact hnx0
      · cases L₂ with
        | nil => simp at h2
        | cons b bs => exact hnx
    · have hpne : p ≠ 0 := by omega
      simp only [head', hpne, ↓reduceIte]
      cases L₁ with
      | nil => simp at h1
      | cons a as => simpa [listHeadOrZero] using h.head_eq
  · -- prev_head
    intro hl
    rcases hp_cases with ⟨rfl, hp0⟩ | ⟨h1, _, _⟩
    · rcases hnx_cases with ⟨rfl, _⟩ | ⟨h2, hnx, hnxpos⟩
      · simp at hl
      · have hnxne : nx ≠ 0 := by omega
        simp only [prev', hnxne, ↓reduceIte, List.nil_append]
        have h0 : L₂[0]'(by simpa using hl) = nx := hnx.symm
        rw [h0, Function.update_self, hp0]
    · cases L₁ with
      | nil => simp at h1
      | cons a as =>
        have h0 : (a :: as ++ L₂)[0]'(by simp) = a := rfl
        rw [h0]
        have hpa : prev a = 0 := by simpa using h.prev_head (by simp)
        rcases hnx_cases with ⟨_, hnx0⟩ | ⟨h2, hnx, hnxpos⟩
        · simp [prev', hnx0, hpa]
        · have hnxne : nx ≠ 0 := by omega
          have hanx : a ≠ nx := by
            rw [hnx]; exact hnot_in_L1 h2 0 (by simp)
          simp [prev', hnxne, Function.update_of_ne hanx, hpa]
  · -- next_last
    intro hl
    rcases hnx_cases with ⟨rfl, hnx0⟩ | ⟨h2, _, _⟩
    · rcases hp_cases with ⟨rfl, _⟩ | ⟨h1, hp, hppos⟩
      · simp at hl
      · have hpne : p ≠ 0 := by omega
        simp only [next', hpne, ↓reduceIte, List.append_nil]
        have hlast : L₁[L₁.length - 1]'(by omega) = p := hp.symm
        rw [hlast, Function.update_self, hnx0]
    · cases L₂ with
      | nil => simp at h2
      | cons b bs =>
        have hlast_eq : (L₁ ++ b :: bs)[(L₁ ++ b :: bs).length - 1]'(by omega) =
            (b :: bs)[(b :: bs).length - 1]'(by simp) := by
          rw [List.getElem_append_right (by simp)]
          congr 1; simp
        rw [hlast_eq]
        have hnlast : next ((b :: bs)[(b :: bs).length - 1]'(by simp)) = 0 := by
          have hnl := h.next_last (by simp)
          have heq : (L₁ ++ u :: b :: bs)[(L₁ ++ u :: b :: bs).length - 1]'(by simp) =
              (b :: bs)[(b :: bs).length - 1]'(by simp) := by
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_append, List.length_cons]
            have aux : ∀ m (hm : m < bs.length + 2), m = bs.length + 1 →
                (u :: b :: bs)[m]'hm = (b :: bs)[bs.length]'(by simp) := by
              rintro _ _ rfl; rfl
            exact aux _ _ (by omega)
          simpa [heq] using hnl
        rcases hp_cases with ⟨_, hp0⟩ | ⟨h1, hp, hppos⟩
        · simp only [next', hp0, ↓reduceIte]; exact hnlast
        · have hpne : p ≠ 0 := by omega
          have hne_p : (b :: bs)[(b :: bs).length - 1]'(by simp) ≠ p := by
            rw [hp]; exact hnot_in_L2 h1 ((b :: bs).length - 1) (by simp)
          simp only [next', hpne, ↓reduceIte]
          rw [Function.update_of_ne hne_p]
          exact hnlast
  · -- adj
    intro i hi
    by_cases hlt1 : i + 1 < L₁.length
    · have he1 : (L₁ ++ L₂)[i]'(by omega) = L₁[i]'(by omega) := List.getElem_append_left (by omega)
      have he2 : (L₁ ++ L₂)[i + 1]'hi = L₁[i + 1]'hlt1 := List.getElem_append_left hlt1
      rw [he1, he2]
      have hadj := h.adj i (by simp; omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_left hlt1] at hadj
      have hne_p : L₁[i]'(by omega) ≠ p := by
        rcases hp_cases with ⟨hnil, _⟩ | ⟨h1, hp, _⟩
        · simp [hnil] at hlt1
        · rw [hp]
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp (List.nodup_append.mp hnd).1
          have hfin : (⟨i, by omega⟩ : Fin L₁.length) = ⟨L₁.length - 1, by omega⟩ := hinj heq
          simp at hfin; omega
      have hne_nx : L₁[i + 1]'hlt1 ≠ nx := by
        rcases hnx_cases with ⟨_, hnx0⟩ | ⟨h2, hnx, _⟩
        · rw [hnx0]; exact Nat.ne_of_gt (h.pos _ (List.mem_append_left _ (List.getElem_mem hlt1)))
        · rw [hnx]; exact hnot_in_L1 h2 (i + 1) hlt1
      constructor
      · by_cases hp0 : p = 0
        · simp [next', hp0, hadj.1]
        · simp [next', hp0, Function.update_of_ne hne_p, hadj.1]
      · by_cases hnx0 : nx = 0
        · simp [prev', hnx0, hadj.2]
        · simp [prev', hnx0, Function.update_of_ne hne_nx, hadj.2]
    · by_cases heq1 : i + 1 = L₁.length
      · have h1 : 0 < L₁.length := by omega
        have h2 : 0 < L₂.length := by simp at hi; omega
        have hp_eq : p = L₁[i]'(by omega) := by
          rcases hp_cases with ⟨hnil, _⟩ | ⟨_, hp, _⟩
          · simp [hnil] at h1
          · rw [hp]; congr 1; omega
        have hnx_eq : nx = L₂[0]'h2 := by
          rcases hnx_cases with ⟨hnil, _⟩ | ⟨_, hnx, _⟩
          · simp [hnil] at h2
          · exact hnx
        have hpne : p ≠ 0 := by
          rw [hp_eq]; exact Nat.ne_of_gt (h.pos _ (List.mem_append_left _ (List.getElem_mem _)))
        have hnxne : nx ≠ 0 := by
          rw [hnx_eq]
          exact Nat.ne_of_gt (h.pos _ (List.mem_append_right _ (List.mem_cons_of_mem u
            (List.getElem_mem h2))))
        have he1 : (L₁ ++ L₂)[i]'(by omega) = p := by
          rw [List.getElem_append_left (by omega), hp_eq]
        have he2 : (L₁ ++ L₂)[i + 1]'hi = nx := by
          rw [List.getElem_append_right (by omega), hnx_eq]
          congr 1; omega
        rw [he1, he2]
        simp [next', prev', hpne, hnxne]
      · have hge : L₁.length ≤ i := by omega
        have hj : i - L₁.length + 1 < L₂.length := by simp at hi; omega
        have he1 : (L₁ ++ L₂)[i]'(by omega) = L₂[i - L₁.length]'(by omega) :=
          List.getElem_append_right hge
        have he2 : (L₁ ++ L₂)[i + 1]'hi = L₂[i - L₁.length + 1]'hj := by
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [he1, he2]
        have hadj := h.adj (i + 1) (by simp at hi ⊢; omega)
        have ha1 : (L₁ ++ u :: L₂)[i + 1]'(by simp at hi ⊢; omega) =
            L₂[i - L₁.length]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          have hsub : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
        have ha2 : (L₁ ++ u :: L₂)[i + 1 + 1]'(by simp at hi ⊢; omega) =
            L₂[i - L₁.length + 1]'hj := by
          rw [List.getElem_append_right (by omega)]
          have hsub : i + 1 + 1 - L₁.length = (i - L₁.length + 1) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
        rw [ha1, ha2] at hadj
        have hne_p : L₂[i - L₁.length]'(by omega) ≠ p := by
          rcases hp_cases with ⟨_, hp0⟩ | ⟨h1, hp, _⟩
          · rw [hp0]
            exact Nat.ne_of_gt (h.pos _ (List.mem_append_right _ (List.mem_cons_of_mem u
              (List.getElem_mem _))))
          · rw [hp]; exact hnot_in_L2 h1 (i - L₁.length) (by omega)
        have hne_nx : L₂[i - L₁.length + 1]'hj ≠ nx := by
          rcases hnx_cases with ⟨hnil, _⟩ | ⟨h2, hnx, _⟩
          · simp [hnil] at hj
          · rw [hnx]
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp
              (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
            have hfin : (⟨i - L₁.length + 1, hj⟩ : Fin L₂.length) = ⟨0, h2⟩ := hinj heq
            simp at hfin
        constructor
        · by_cases hp0 : p = 0
          · simp [next', hp0, hadj.1]
          · simp [next', hp0, Function.update_of_ne hne_p, hadj.1]
        · by_cases hnx0 : nx = 0
          · simp [prev', hnx0, hadj.2]
          · simp [prev', hnx0, Function.update_of_ne hne_nx, hadj.2]

/-! ## 4. Doubly-Linked Bucketed Table (`DLRep` / `DLInv`) -/

/-- Number of contiguous memory banks occupied by a `DLTable` of value arity `valAr`.
Layout starting at base bank `B`:
- `B + 0`: `alloc` counter at address `0`
- `B + 1`: `nodeOfPair` indexed by `cantorPair (encodePNatTuple k) (encodePNatTuple v)`
- `B + 2`: `head` indexed by `encodePNatTuple k`
- `B + 3`: `prev` indexed by `nid`
- `B + 4`: `next` indexed by `nid`
- `B + 5 + j` (`j : Fin valAr`): `coord j` indexed by `nid`
- `kMem B`: semiring weight `K` indexed by `nid` -/
@[expose] public def dlWidth (valAr : ℕ) : ℕ := 5 + valAr

/-- Witness representation (`Type`-valued) for a `DLTable` at base bank `B` storing
`M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K`. -/
public structure DLRep {K : Type*} [Zero K] (B keyAr valAr : ℕ)
    (M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K) (σ : URAMState K) where
  /-- List of allocated node IDs stored in the doubly-linked bucket for each key. -/
  buckets : (Fin keyAr → ℕ+) → List ℕ
  /-- Value tuple decoded from each allocated node ID. -/
  valOf : ℕ → (Fin valAr → ℕ+)
  linked : ∀ k, DLLinked (σ.nMem (B + 2) (encodePNatTuple k))
    (σ.nMem (B + 3)) (σ.nMem (B + 4)) (buckets k)
  le_alloc : ∀ k u, u ∈ buckets k → u ≤ σ.nMem B 0
  disjoint_keys : ∀ k₁ k₂ u, u ∈ buckets k₁ → u ∈ buckets k₂ → k₁ = k₂
  node_sound : ∀ k u, u ∈ buckets k →
    M k (valOf u) ≠ 0 ∧
    σ.kMem B u = M k (valOf u) ∧
    (∀ j : Fin valAr, σ.nMem (B + 5 + j.val) u = (valOf u j).val) ∧
    σ.nMem (B + 1) (cantorPair (encodePNatTuple k) (encodePNatTuple (valOf u))) = u
  lookup_nonzero : ∀ k v, M k v ≠ 0 →
    ∃ u ∈ buckets k, valOf u = v ∧
      σ.nMem (B + 1) (cantorPair (encodePNatTuple k) (encodePNatTuple v)) = u
  lookup_zero : ∀ k v, M k v = 0 →
    σ.nMem (B + 1) (cantorPair (encodePNatTuple k) (encodePNatTuple v)) = 0

/-- `Prop`-valued representation invariant for a `DLTable`. -/
@[expose] public def DLInv {K : Type*} [Zero K] (B keyAr valAr : ℕ)
    (M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K) (σ : URAMState K) : Prop :=
  Nonempty (DLRep B keyAr valAr M σ)

/-- An all-zero bank slice `[B, B + dlWidth valAr)` represents the empty map. -/
public def dlRep_empty {K : Type*} [Zero K] (B keyAr valAr : ℕ) {σ : URAMState K}
    (h0 : ∀ b, B ≤ b → b < B + dlWidth valAr → ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) :
    DLRep B keyAr valAr (fun _ _ => 0) σ where
  buckets := fun _ => []
  valOf := fun _ _ => 1
  linked k := by
    have hh := (h0 (B + 2) (by omega) (by unfold dlWidth; omega) (encodePNatTuple k)).1
    rw [hh]; exact dlLinked_nil _ _
  le_alloc _ _ h := nomatch h
  disjoint_keys _ _ _ h := nomatch h
  node_sound _ _ h := nomatch h
  lookup_nonzero _ _ h := absurd rfl h
  lookup_zero k v _ := (h0 (B + 1) (by omega) (by unfold dlWidth; omega) _).1

public theorem dlInv_empty {K : Type*} [Zero K] (B keyAr valAr : ℕ) {σ : URAMState K}
    (h0 : ∀ b, B ≤ b → b < B + dlWidth valAr → ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) :
    DLInv B keyAr valAr (fun _ _ => 0) σ := ⟨dlRep_empty B keyAr valAr h0⟩

/-- Frame lemma: `DLRep` depends only on banks `[B, B + dlWidth valAr)`. -/
@[expose] public def DLRep.frame {K : Type*} [Zero K] {B keyAr valAr : ℕ}
    {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K} {σ₁ σ₂ : URAMState K}
    (h : DLRep B keyAr valAr M σ₁)
    (heq : ∀ b, B ≤ b → b < B + dlWidth valAr →
      σ₁.nMem b = σ₂.nMem b ∧ σ₁.kMem b = σ₂.kMem b) :
    DLRep B keyAr valAr M σ₂ where
  buckets := h.buckets
  valOf := h.valOf
  linked k := by
    rw [← (heq (B + 2) (by omega) (by unfold dlWidth; omega)).1,
        ← (heq (B + 3) (by omega) (by unfold dlWidth; omega)).1,
        ← (heq (B + 4) (by omega) (by unfold dlWidth; omega)).1]
    exact h.linked k
  le_alloc k u hu := by
    rw [← (heq B (by omega) (by unfold dlWidth; omega)).1]
    exact h.le_alloc k u hu
  disjoint_keys := h.disjoint_keys
  node_sound k u hu := by
    rcases h.node_sound k u hu with ⟨hne, hk, hcoord, hpair⟩
    refine ⟨hne, ?_, ?_, ?_⟩
    · rw [← (heq B (by omega) (by unfold dlWidth; omega)).2]; exact hk
    · intro j
      rw [← (heq (B + 5 + j.val) (by omega) (by unfold dlWidth; omega)).1]
      exact hcoord j
    · rw [← (heq (B + 1) (by omega) (by unfold dlWidth; omega)).1]; exact hpair
  lookup_nonzero k v hv := by
    rw [← (heq (B + 1) (by omega) (by unfold dlWidth; omega)).1]
    exact h.lookup_nonzero k v hv
  lookup_zero k v hv := by
    rw [← (heq (B + 1) (by omega) (by unfold dlWidth; omega)).1]
    exact h.lookup_zero k v hv

public theorem DLInv.frame {K : Type*} [Zero K] {B keyAr valAr : ℕ}
    {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K} {σ₁ σ₂ : URAMState K}
    (h : DLInv B keyAr valAr M σ₁)
    (heq : ∀ b, B ≤ b → b < B + dlWidth valAr →
      σ₁.nMem b = σ₂.nMem b ∧ σ₁.kMem b = σ₂.kMem b) :
    DLInv B keyAr valAr M σ₂ :=
  h.elim fun r => ⟨r.frame heq⟩

/-- `buckets k` maps bijectively via `valOf` onto `{v | M k v ≠ 0}` without duplicates. -/
public theorem DLRep.buckets_map_nodup {K : Type*} [Zero K] {B keyAr valAr : ℕ}
    {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K} {σ : URAMState K}
    (h : DLRep B keyAr valAr M σ) (k : Fin keyAr → ℕ+) :
    ((h.buckets k).map h.valOf).Nodup := by
  refine List.Nodup.map_on ?_ (h.linked k).nodup
  intro u₁ hu₁ u₂ hu₂ heq
  have h1 := (h.node_sound k u₁ hu₁).2.2.2
  have h2 := (h.node_sound k u₂ hu₂).2.2.2
  rw [← h1, ← h2, heq]

public theorem DLRep.mem_buckets_map_iff {K : Type*} [Zero K] {B keyAr valAr : ℕ}
    {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K} {σ : URAMState K}
    (h : DLRep B keyAr valAr M σ) (k : Fin keyAr → ℕ+) (v : Fin valAr → ℕ+) :
    v ∈ (h.buckets k).map h.valOf ↔ M k v ≠ 0 := by
  constructor
  · intro hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact (h.node_sound k u hu).1
  · intro hne
    rcases h.lookup_nonzero k v hne with ⟨u, hu, rfl, _⟩
    exact List.mem_map.mpr ⟨u, hu, rfl⟩

/-! ### 4.1 Lookup, Head, and Read Programs -/

/-- `dlLookupProg B keyRegs valRegs kDst s0`:
Reads `M k v` into `kReg kDst` using scratch registers `s0, ..., s0 + 4`. Writes NO memory. -/
@[expose] public def dlLookupProg (B : ℕ) {keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kDst s0 : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    progEncodeTuple keyRegs s0 (s0 + 3) (s0 + 4),
    progEncodeTuple valRegs (s0 + 1) (s0 + 3) (s0 + 4),
    progCantorPair (s0 + 2) s0 (s0 + 1) (s0 + 3) (s0 + 4),
    .instr (.nLoad (s0 + 2) (B + 1) (s0 + 2)),
    .ifnz (s0 + 2) (.instr (.kLoad kDst B (s0 + 2))) (.instr (.kZero kDst))
  ]

public theorem dlLookupProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B : ℕ) {keyAr valAr : ℕ} (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ)
    (kDst s0 : ℕ) : (dlLookupProg B keyRegs valRegs kDst s0).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact progEncodeTuple_valid ops _ _ _ _
    · exact progEncodeTuple_valid ops _ _ _ _
    · exact progCantorPair_valid ops _ _ _ _ _
    · trivial
    · exact ⟨trivial, trivial⟩

public theorem dlLookupProg_writesNBank (B : ℕ) {keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kDst s0 : ℕ) :
    (dlLookupProg B keyRegs valRegs kDst s0).writesNBank = ∅ := by
  ext b; simp only [Finset.notMem_empty, iff_false]
  intro hb
  rcases URAMStmt.writesNBank_seqList hb with ⟨s, hs, hbs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · rw [progEncodeTuple_writesNBank] at hbs; exact Finset.notMem_empty _ hbs
  · rw [progEncodeTuple_writesNBank] at hbs; exact Finset.notMem_empty _ hbs
  · simp [progCantorPair_eq,
    URAMInstr.writesNBank_eq] at hbs
  · simp [URAMInstr.writesNBank_eq] at hbs
  · simp [URAMInstr.writesNBank_eq] at hbs

public theorem dlLookupProg_writesKBank (B : ℕ) {keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kDst s0 : ℕ) :
    (dlLookupProg B keyRegs valRegs kDst s0).writesKBank = ∅ := by
  ext b; simp only [Finset.notMem_empty, iff_false]
  intro hb
  rcases URAMStmt.writesKBank_seqList hb with ⟨s, hs, hbs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · rw [progEncodeTuple_writesKBank] at hbs; exact Finset.notMem_empty _ hbs
  · rw [progEncodeTuple_writesKBank] at hbs; exact Finset.notMem_empty _ hbs
  · simp [progCantorPair_eq,
    URAMInstr.writesKBank_eq] at hbs
  · simp [URAMInstr.writesKBank_eq] at hbs
  · simp [URAMInstr.writesKBank_eq] at hbs

/-- Exact specification of `dlLookupProg`: computes `M k v` into `kDst` in
`7 * (keyAr + valAr) + 12` steps without touching memory or registers outside
`[s0, s0 + 5)` (nReg) and `{kDst}` (kReg). -/
public theorem dlLookupProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {B keyAr valAr : ℕ} {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K}
    {keyRegs : Fin keyAr → ℕ} {valRegs : Fin valAr → ℕ} {kDst s0 : ℕ}
    (hkeyDisj : ∀ j, keyRegs j < s0) (hvalDisj : ∀ j, valRegs j < s0)
    {σ : URAMState K} (hinv : DLRep B keyAr valAr M σ)
    {k : Fin keyAr → ℕ+} {v : Fin valAr → ℕ+}
    (hk : ∀ j, σ.nReg (keyRegs j) = (k j).val)
    (hv : ∀ j, σ.nReg (valRegs j) = (v j).val) :
    ∃ σ', URAMExec ops (dlLookupProg B keyRegs valRegs kDst s0) σ σ'
        (7 * (keyAr + valAr) + 12) ∧
      σ'.kReg kDst = M k v ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
      (∀ r, r < s0 → σ'.nReg r = σ.nReg r) ∧
      (∀ r, r ≠ kDst → σ'.kReg r = σ.kReg r) := by
  rcases progEncodeTuple_exec ops keyRegs (dst := s0) (t₁ := s0 + 3) (t₂ := s0 + 4)
      (by omega) (by omega) (by omega)
      (fun j => ⟨by have := hkeyDisj j; omega, by have := hkeyDisj j; omega,
        by have := hkeyDisj j; omega⟩) σ with
    ⟨σ₁, hex₁, hk₁, hnm₁, hkm₁, hkr₁, hreg₁⟩
  rcases progEncodeTuple_exec ops valRegs (dst := s0 + 1) (t₁ := s0 + 3) (t₂ := s0 + 4)
      (by omega) (by omega) (by omega)
      (fun j => ⟨by have := hvalDisj j; omega, by have := hvalDisj j; omega,
        by have := hvalDisj j; omega⟩) σ₁ with
    ⟨σ₂, hex₂, hv₂, hnm₂, hkm₂, hkr₂, hreg₂⟩
  rcases progCantorPair_exec ops (dst := s0 + 2) (r₁ := s0) (r₂ := s0 + 1)
      (t₁ := s0 + 3) (t₂ := s0 + 4) (by omega) (by omega) (by omega) σ₂ with
    ⟨σ₃, hex₃, hp₃, hnm₃, hkm₃, hkr₃, hreg₃⟩
  let σ₄ := (URAMInstr.nLoad (s0 + 2) (B + 1) (s0 + 2)).step ops σ₃
  have hka : σ₂.nReg s0 = encodePNatTuple k := by
    rw [hreg₂ s0 (by omega) (by omega) (by omega), hk₁]
    exact congrArg encodeTuple (funext hk)
  have hva : σ₂.nReg (s0 + 1) = encodePNatTuple v := by
    rw [hv₂]; exact congrArg encodeTuple (funext fun j => by
      rw [hreg₁ (valRegs j) (by have := hvalDisj j; omega) (by have := hvalDisj j; omega)
        (by have := hvalDisj j; omega), hv j])
  have hpair : σ₃.nReg (s0 + 2) = cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
    rw [hp₃, hka, hva]
  have hnid : σ₄.nReg (s0 + 2) =
      σ.nMem (B + 1) (cantorPair (encodePNatTuple k) (encodePNatTuple v)) := by
    simp only [σ₄, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hnm₃, hnm₂, hnm₁,
      hpair]
  have hpre : ∀ r, r < s0 → σ₄.nReg r = σ.nReg r := fun r hr => by
    have h4 : σ₄.nReg r = σ₃.nReg r := by
      simp [σ₄, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show r ≠ s0 + 2 by omega)]
    rw [h4, hreg₃ r (by omega) (by omega) (by omega),
      hreg₂ r (by omega) (by omega) (by omega), hreg₁ r (by omega) (by omega) (by omega)]
  have hstep_eq : 7 * keyAr + 1 + (7 * valAr + 1 + (7 + (1 + (1 + 1)))) =
      7 * (keyAr + valAr) + 12 := by omega
  have hkr4 : σ₄.kReg = σ.kReg := hkr₃.trans (hkr₂.trans hkr₁)
  by_cases hM : M k v = 0
  · have hnid0 : σ₄.nReg (s0 + 2) = 0 := by rw [hnid]; exact hinv.lookup_zero k v hM
    let σ₅ := (URAMInstr.kZero kDst).step ops σ₄
    refine ⟨σ₅, hstep_eq ▸ .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq (.instr _ _)
      (.ifnz_false hnid0 (.instr _ _))))), ?_, hnm₃.trans (hnm₂.trans hnm₁),
      hkm₃.trans (hkm₂.trans hkm₁), hpre, ?_⟩
    · simp [σ₅, URAMInstr.step_eq, URAMState.setKReg_eq, hM]
    · intro r hr
      simp [σ₅, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_of_ne hr, hkr4]
  · rcases hinv.lookup_nonzero k v hM with ⟨u, hu, rfl, hlu⟩
    have hnid_u : σ₄.nReg (s0 + 2) = u := by rw [hnid, hlu]
    have hne0 : σ₄.nReg (s0 + 2) ≠ 0 := by
      rw [hnid_u]; exact Nat.ne_of_gt ((hinv.linked k).pos u hu)
    let σ₅ := (URAMInstr.kLoad kDst B (s0 + 2)).step ops σ₄
    refine ⟨σ₅, hstep_eq ▸ .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq (.instr _ _)
      (.ifnz_true hne0 (.instr _ _))))), ?_, hnm₃.trans (hnm₂.trans hnm₁),
      hkm₃.trans (hkm₂.trans hkm₁), hpre, ?_⟩
    · simp only [σ₅, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self, hnid_u]
      have hkm4 : σ₄.kMem = σ.kMem := hkm₃.trans (hkm₂.trans hkm₁)
      rw [hkm4, (hinv.node_sound k u hu).2.1]
    · intro r hr
      simp [σ₅, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_of_ne hr, hkr4]

/-- `dlHeadProg B keyRegs dst s0`: computes head node ID of bucket `k` into `dst`
(`0` iff bucket is empty). Writes NO memory. -/
@[expose] public def dlHeadProg (B : ℕ) {keyAr : ℕ} (keyRegs : Fin keyAr → ℕ)
    (dst s0 : ℕ) : URAMStmt :=
  .seq (progEncodeTuple keyRegs s0 (s0 + 1) (s0 + 2))
    (.instr (.nLoad dst (B + 2) s0))

public theorem dlHeadProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B : ℕ) {keyAr : ℕ} (keyRegs : Fin keyAr → ℕ) (dst s0 : ℕ) :
    (dlHeadProg B keyRegs dst s0).Valid ops :=
  ⟨progEncodeTuple_valid ops _ _ _ _, trivial⟩

public theorem dlHeadProg_writesNBank (B : ℕ) {keyAr : ℕ} (keyRegs : Fin keyAr → ℕ)
    (dst s0 : ℕ) : (dlHeadProg B keyRegs dst s0).writesNBank = ∅ := by
  simp [dlHeadProg, progEncodeTuple_writesNBank, URAMInstr.writesNBank_eq]

public theorem dlHeadProg_writesKBank (B : ℕ) {keyAr : ℕ} (keyRegs : Fin keyAr → ℕ)
    (dst s0 : ℕ) : (dlHeadProg B keyRegs dst s0).writesKBank = ∅ := by
  simp [dlHeadProg, progEncodeTuple_writesKBank, URAMInstr.writesKBank_eq]

public theorem dlHeadProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {B keyAr valAr : ℕ} {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K}
    {keyRegs : Fin keyAr → ℕ} {dst s0 : ℕ}
    (hkeyDisj : ∀ j, keyRegs j < s0)
    {σ : URAMState K} (hinv : DLRep B keyAr valAr M σ)
    {k : Fin keyAr → ℕ+} (hk : ∀ j, σ.nReg (keyRegs j) = (k j).val) :
    ∃ σ', URAMExec ops (dlHeadProg B keyRegs dst s0) σ σ' (7 * keyAr + 2) ∧
      σ'.nReg dst = σ.nMem (B + 2) (encodePNatTuple k) ∧
      (σ'.nReg dst = 0 ↔ hinv.buckets k = []) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r, r < s0 → r ≠ dst → σ'.nReg r = σ.nReg r) := by
  rcases progEncodeTuple_exec ops keyRegs (dst := s0) (t₁ := s0 + 1) (t₂ := s0 + 2)
      (by omega) (by omega) (by omega)
      (fun j => ⟨by have := hkeyDisj j; omega, by have := hkeyDisj j; omega,
        by have := hkeyDisj j; omega⟩) σ with
    ⟨σ₁, hex₁, hk₁, hnm₁, hkm₁, hkr₁, hreg₁⟩
  let σ₂ := (URAMInstr.nLoad dst (B + 2) s0).step ops σ₁
  have hka : σ₁.nReg s0 = encodePNatTuple k := by
    rw [hk₁]; exact congrArg encodeTuple (funext hk)
  have hstep : 7 * keyAr + 1 + 1 = 7 * keyAr + 2 := by omega
  refine ⟨σ₂, hstep ▸ .seq hex₁ (.instr _ _), ?_, ?_, hnm₁, hkm₁, hkr₁, ?_⟩
  · simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, hnm₁, hka]
  · simp only [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hnm₁, hka]
    exact dlLinked_head_eq_zero_iff (hinv.linked k)
  · intro r hr hrd
    have h2 : σ₂.nReg r = σ₁.nReg r := by
      simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hrd]
    rw [h2, hreg₁ r (by omega) (by omega) (by omega)]

/-- Read coordinates from banks `B + 5 + j` at index `nidReg` into `valRegs`, and weight from
`kMem B` into `kDst`. -/
@[expose] public def dlReadNodeProg (B : ℕ) {valAr : ℕ} (nidReg : ℕ)
    (valRegs : Fin valAr → ℕ) (kDst : ℕ) : URAMStmt :=
  .seq (.instr (.kLoad kDst B nidReg))
    (URAMStmt.seqList ((List.finRange valAr).map fun j =>
      .instr (.nLoad (valRegs j) (B + 5 + j.val) nidReg)))

public theorem dlReadNodeProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B : ℕ) {valAr : ℕ} (nidReg : ℕ) (valRegs : Fin valAr → ℕ) (kDst : ℕ) :
    (dlReadNodeProg B nidReg valRegs kDst).Valid ops :=
  ⟨trivial, URAMStmt.seqList_valid ops fun s hs => by
    rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; trivial⟩

public theorem dlReadNodeProg_writesNBank (B : ℕ) {valAr : ℕ} (nidReg : ℕ)
    (valRegs : Fin valAr → ℕ) (kDst : ℕ) :
    (dlReadNodeProg B nidReg valRegs kDst).writesNBank = ∅ := by
  ext b; simp only [Finset.notMem_empty, iff_false]
  intro hb
  simp only [dlReadNodeProg, URAMStmt.writesNBank_seq, URAMStmt.writesNBank_instr,
    URAMInstr.writesNBank_eq, Finset.empty_union] at hb
  rcases URAMStmt.writesNBank_seqList hb with ⟨s, hs, hbs⟩
  rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
  simp [URAMInstr.writesNBank_eq] at hbs

public theorem dlReadNodeProg_writesKBank (B : ℕ) {valAr : ℕ} (nidReg : ℕ)
    (valRegs : Fin valAr → ℕ) (kDst : ℕ) :
    (dlReadNodeProg B nidReg valRegs kDst).writesKBank = ∅ := by
  ext b; simp only [Finset.notMem_empty, iff_false]
  intro hb
  simp only [dlReadNodeProg, URAMStmt.writesKBank_seq, URAMStmt.writesKBank_instr,
    URAMInstr.writesKBank_eq, Finset.empty_union] at hb
  rcases URAMStmt.writesKBank_seqList hb with ⟨s, hs, hbs⟩
  rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
  simp [URAMInstr.writesKBank_eq] at hbs

/-- Helper executing a list of `nLoad` instructions from a fixed index register `nidReg`. -/
private theorem exec_nLoad_list {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (nidReg : ℕ) (items : List (ℕ × ℕ)) (hnd : (items.map Prod.fst).Nodup)
    (hnid : ∀ p ∈ items, p.1 ≠ nidReg) (σ : URAMState K) :
    ∃ σ', URAMExec ops (URAMStmt.seqList (items.map fun p => .instr (.nLoad p.1 p.2 nidReg)))
        σ σ' items.length ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ p ∈ items, σ'.nReg p.1 = σ.nMem p.2 (σ.nReg nidReg)) ∧
      (∀ r, (∀ p ∈ items, r ≠ p.1) → σ'.nReg r = σ.nReg r) := by
  induction items generalizing σ with
  | nil => exact ⟨σ, .skip σ, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | cons p rest ih =>
    rcases p with ⟨dst, bank⟩
    have hnd' : dst ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := List.nodup_cons.mp hnd
    have hne_nid : dst ≠ nidReg := hnid (dst, bank) List.mem_cons_self
    let σ₁ := (URAMInstr.nLoad dst bank nidReg).step ops σ
    have hnid₁ : σ₁.nReg nidReg = σ.nReg nidReg := by
      simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hne_nid.symm]
    cases rest with
    | nil =>
      refine ⟨σ₁, .instr _ _, rfl, rfl, rfl, ?_, ?_⟩
      · intro q hq; simp only [List.mem_singleton] at hq; subst hq
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
      · intro r hr
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (hr (dst, bank) List.mem_cons_self)]
    | cons p₂ rs =>
      rcases ih hnd'.2 (fun q hq => hnid q (List.mem_cons_of_mem _ hq)) σ₁ with
        ⟨σ₂, hex₂, hnm₂, hkm₂, hkr₂, hload₂, hpres₂⟩
      have hlen : 1 + (p₂ :: rs).length = ((dst, bank) :: p₂ :: rs).length := by simp; omega
      refine ⟨σ₂, ?_, hnm₂, hkm₂, hkr₂, ?_, ?_⟩
      · change URAMExec ops (.seq (.instr (.nLoad dst bank nidReg))
          (URAMStmt.seqList ((p₂ :: rs).map fun q => .instr (.nLoad q.1 q.2 nidReg)))) σ σ₂ _
        rw [← hlen]; exact .seq (.instr _ _) hex₂
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · have hnot : ∀ q' ∈ p₂ :: rs, dst ≠ q'.1 := fun q' hq' heq =>
            hnd'.1 (List.mem_map.mpr ⟨q', hq', heq.symm⟩)
          rw [hpres₂ dst hnot]
          simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
        · rw [hload₂ q hqr, hnid₁]; rfl
      · intro r hr
        rw [hpres₂ r (fun q hq => hr q (List.mem_cons_of_mem _ hq))]
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (hr (dst, bank) List.mem_cons_self)]

/-- Exact specification of `dlReadNodeProg`: loads coordinates and weight of node `u ∈ buckets k`
in `valAr + 1` steps. -/
public theorem dlReadNodeProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {B keyAr valAr : ℕ} {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K}
    {nidReg : ℕ} {valRegs : Fin valAr → ℕ} {kDst : ℕ}
    (hinj : Function.Injective valRegs) (hnid : ∀ j, valRegs j ≠ nidReg)
    {σ : URAMState K} (hinv : DLRep B keyAr valAr M σ)
    {k : Fin keyAr → ℕ+} {u : ℕ} (hu : u ∈ hinv.buckets k) (hreg : σ.nReg nidReg = u) :
    ∃ σ', URAMExec ops (dlReadNodeProg B nidReg valRegs kDst) σ σ' (valAr + 1) ∧
      σ'.kReg kDst = M k (hinv.valOf u) ∧
      (∀ j : Fin valAr, σ'.nReg (valRegs j) = (hinv.valOf u j).val) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
      (∀ r, (∀ j, r ≠ valRegs j) → σ'.nReg r = σ.nReg r) ∧
      (∀ r, r ≠ kDst → σ'.kReg r = σ.kReg r) := by
  let σ₁ := (URAMInstr.kLoad kDst B nidReg).step ops σ
  let items := (List.finRange valAr).map fun j => (valRegs j, B + 5 + j.val)
  have hnd : (items.map Prod.fst).Nodup := by
    rw [List.map_map]
    exact List.Nodup.map hinj (List.nodup_finRange valAr)
  have hmap_eq : items.map (fun p => URAMStmt.instr (.nLoad p.1 p.2 nidReg)) =
      (List.finRange valAr).map
        (fun j => URAMStmt.instr (.nLoad (valRegs j) (B + 5 + j.val) nidReg)) := by
    simp [items, List.map_map]
  rcases exec_nLoad_list ops nidReg items hnd
      (fun p hp => by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact hnid j) σ₁ with
    ⟨σ₂, hex₂, hnm₂, hkm₂, hkr₂, hload₂, hpres₂⟩
  have hlen : 1 + items.length = valAr + 1 := by simp [items]; omega
  refine ⟨σ₂, hlen ▸ URAMExec.seq (.instr _ _) (hmap_eq ▸ hex₂), ?_, ?_, hnm₂, hkm₂, ?_, ?_⟩
  · rw [hkr₂]; simp [σ₁, URAMInstr.step_eq, URAMState.setKReg_eq, hreg,
    (hinv.node_sound k u hu).2.1]
  · intro j
    have hm : (valRegs j, B + 5 + j.val) ∈ items :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    rw [hload₂ _ hm]
    simpa [σ₁, URAMInstr.step_eq, URAMState.setKReg_eq, hreg] using (hinv.node_sound k u hu).2.2.1 j
  · intro r hr
    exact hpres₂ r (fun p hp => by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact hr j)
  · intro r hr
    rw [hkr₂]; simp [σ₁, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_of_ne hr]

/-! ### 4.2 Bucket Traversal Loop (`dlForEachLoop`) -/

/-- Generic `while` loop traversing a `DLTable` bucket starting from node ID in `nidReg`. -/
@[expose] public def dlForEachLoop (B nidReg : ℕ) (body : URAMStmt) : URAMStmt :=
  .whileNz nidReg (.seq body (.instr (.nLoad nidReg (B + 4) nidReg)))

public theorem dlForEachLoop_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B nidReg : ℕ) {body : URAMStmt} (h : body.Valid ops) :
    (dlForEachLoop B nidReg body).Valid ops := ⟨h, trivial⟩

/-- Generic execution lemma for `dlForEachLoop`: starting from the head of a doubly-linked list `L`
in `nidReg`, if `body` preserves `nidReg` and bank `B + 4` and advances invariant `P` in `≤ C`
steps per node, the loop terminates in `≤ (C + 2) * L.length + 1` steps establishing `P L`. -/
public theorem dlForEachLoop_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {B nidReg C : ℕ} {body : URAMStmt} {head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (hlink : DLLinked head prev next L)
    (P : List ℕ → URAMState K → Prop)
    (hP_reg : ∀ pref σ v, P pref σ → P pref (σ.setNReg nidReg v))
    (hbody : ∀ (pref : List ℕ) (u : ℕ) (suff : List ℕ) (σ : URAMState K),
      L = pref ++ u :: suff →
      σ.nReg nidReg = u → σ.nMem (B + 4) = next → P pref σ →
      ∃ σ' t, URAMExec ops body σ σ' t ∧ t ≤ C ∧
        σ'.nReg nidReg = u ∧ σ'.nMem (B + 4) = next ∧ P (pref ++ [u]) σ')
    {σ₀ : URAMState K} (hreg₀ : σ₀.nReg nidReg = head)
    (hnext₀ : σ₀.nMem (B + 4) = next) (hP₀ : P [] σ₀) :
    ∃ σ' t, URAMExec ops (dlForEachLoop B nidReg body) σ₀ σ' t ∧
      t ≤ (C + 2) * L.length + 1 ∧ P L σ' := by
  have haux : ∀ (suff pref : List ℕ), L = pref ++ suff →
      ∀ (σ : URAMState K),
        σ.nReg nidReg = listHeadOrZero suff →
        σ.nMem (B + 4) = next → P pref σ →
        ∃ σ' t, URAMExec ops (dlForEachLoop B nidReg body) σ σ' t ∧
          t ≤ (C + 2) * suff.length + 1 ∧ P (pref ++ suff) σ' := by
    intro suff
    induction suff with
    | nil =>
      intro pref _ σ hreg _ hP
      refine ⟨σ, 1, .while_false hreg, by simp, ?_⟩
      simpa using hP
    | cons u rest ih =>
      intro pref hEq σ hreg hnx hP
      have hu_mem : u ∈ L := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
      have hu_pos : 0 < u := hlink.pos u hu_mem
      have hreg_u : σ.nReg nidReg = u := hreg
      have hne0 : σ.nReg nidReg ≠ 0 := by rw [hreg_u]; omega
      rcases hbody pref u rest σ hEq hreg_u hnx hP with ⟨σ₁, t₁, hex₁, ht₁, hreg₁, hnx₁, hP₁⟩
      let σ₂ := (URAMInstr.nLoad nidReg (B + 4) nidReg).step ops σ₁
      have hnext_u : next u = listHeadOrZero rest := by
        cases rest with
        | nil =>
          have hlast := hlink.next_last (by rw [hEq]; simp)
          have heq : L[L.length - 1]'(by rw [hEq]; simp) = u := by
            have aux : ∀ l : List ℕ, l = pref ++ [u] →
                ∀ h : l.length - 1 < l.length, l[l.length - 1]'h = u := by
              rintro _ rfl _; rw [List.getElem_append_right (by simp)]; simp
            exact aux L hEq _
          rwa [heq] at hlast
        | cons w ws =>
          have hadj := (hlink.adj pref.length (by rw [hEq]; simp)).1
          have he1 : L[pref.length]'(by rw [hEq]; simp) = u := by
            have aux : ∀ l : List ℕ, l = pref ++ u :: w :: ws →
                ∀ h : pref.length < l.length, l[pref.length]'h = u := by
              rintro _ rfl _; simp
            exact aux L hEq _
          have he2 : L[pref.length + 1]'(by rw [hEq]; simp) = w := by
            have aux : ∀ l : List ℕ, l = pref ++ u :: w :: ws →
                ∀ h : pref.length + 1 < l.length, l[pref.length + 1]'h = w := by
              rintro _ rfl _; rw [List.getElem_append_right (by omega)]; simp
            exact aux L hEq _
          rwa [he1, he2] at hadj
      have hreg₂ : σ₂.nReg nidReg = listHeadOrZero rest := by
        simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, hnx₁, hreg₁, hnext_u]
      have hP₂ : P (pref ++ [u]) σ₂ := hP_reg (pref ++ [u]) σ₁ _ hP₁
      have hEq' : L = (pref ++ [u]) ++ rest := by simpa [List.append_assoc] using hEq
      have hP_eq : (pref ++ [u]) ++ rest = pref ++ u :: rest := by simp
      rcases ih (pref ++ [u]) hEq' σ₂ hreg₂ hnx₁ hP₂ with ⟨σ₃, t₂, hex₂, ht₂, hP₃⟩
      refine ⟨σ₃, (t₁ + 1) + t₂ + 1,
        .while_true hne0 (.seq hex₁ (.instr _ _)) hex₂, ?_, hP_eq ▸ hP₃⟩
      simp only [List.length_cons]
      linarith
  have h0 := haux L [] rfl σ₀ (hreg₀.trans hlink.head_eq) hnext₀ hP₀
  simpa using h0

public theorem dlWidth_eq (valAr : ℕ) : dlWidth valAr = 5 + valAr := rfl

end

end Papers.arxiv_2310_04118
