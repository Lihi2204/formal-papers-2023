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

public import Papers.arxiv_2310_04118.RAMDataStructures

import Mathlib.Tactic.Linarith

/-!
# Verified Mutating Operations on Doubly-Linked Bucket Tables (`dlSetProg`, `dlAddProg`)

This module proves the full correctness, bank-frame preservation, and `O(keyAr + valAr)` step
bounds for `dlSetProg` (insert / in-place update / unlink-delete) and `dlAddProg` (additive
aggregation into a `DLTable`) over every `URAMOps K`.
-/

namespace Papers.arxiv_2310_04118

public section

/-- Write coordinates from `valRegs` into banks `B + 5 + j` at index `nidReg`. -/
@[expose] public def dlStoreCoords (B : ℕ) {valAr : ℕ} (nidReg : ℕ)
    (valRegs : Fin valAr → ℕ) : URAMStmt :=
  URAMStmt.seqList ((List.finRange valAr).map fun j =>
    .instr (.nStore (B + 5 + j.val) nidReg (valRegs j)))

/-- Helper executing a list of `nStore` instructions to distinct banks `B + 5 + j`. -/
private theorem exec_nStore_coords {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B : ℕ) {valAr : ℕ} (nidReg : ℕ) (valRegs : Fin valAr → ℕ) (σ : URAMState K) :
    ∃ σ', URAMExec ops (dlStoreCoords B nidReg valRegs) σ σ' valAr ∧
      σ'.nReg = σ.nReg ∧ σ'.kReg = σ.kReg ∧ σ'.kMem = σ.kMem ∧
      (∀ j : Fin valAr, σ'.nMem (B + 5 + j.val) (σ.nReg nidReg) = σ.nReg (valRegs j)) ∧
      (∀ b a, (∀ j : Fin valAr, ¬(b = B + 5 + j.val ∧ a = σ.nReg nidReg)) →
        σ'.nMem b a = σ.nMem b a) := by
  have hgen : ∀ (js : List (Fin valAr)), js.Nodup → ∀ σ₀ : URAMState K,
      ∃ σ', URAMExec ops (URAMStmt.seqList (js.map fun j =>
          .instr (.nStore (B + 5 + j.val) nidReg (valRegs j)))) σ₀ σ' js.length ∧
        σ'.nReg = σ₀.nReg ∧ σ'.kReg = σ₀.kReg ∧ σ'.kMem = σ₀.kMem ∧
        (∀ j ∈ js, σ'.nMem (B + 5 + j.val) (σ₀.nReg nidReg) = σ₀.nReg (valRegs j)) ∧
        (∀ b a, (∀ j ∈ js, ¬(b = B + 5 + j.val ∧ a = σ₀.nReg nidReg)) →
          σ'.nMem b a = σ₀.nMem b a) := by
    intro js hnd
    induction js with
    | nil => intro σ₀; exact ⟨σ₀, .skip σ₀, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ _ => rfl⟩
    | cons j rest ih =>
      intro σ₀
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let σ₁ := (URAMInstr.nStore (B + 5 + j.val) nidReg (valRegs j)).step ops σ₀
      cases rest with
      | nil =>
        refine ⟨σ₁, .instr _ _, rfl, rfl, rfl, ?_, ?_⟩
        · intro j' hj'; simp only [List.mem_singleton] at hj'; subst hj'
          simp [σ₁, URAMInstr.step_eq, URAMState.setNMem_eq]
        · intro b a hba
          have hne := hba j List.mem_cons_self
          simp only [σ₁, URAMInstr.step_eq, URAMState.setNMem_eq]
          by_cases hb : b = B + 5 + j.val
          · subst hb
            have ha : a ≠ σ₀.nReg nidReg := fun h => hne ⟨rfl, h⟩
            simp [Function.update_of_ne ha]
          · simp [Function.update_of_ne hb]
      | cons j₂ rs =>
        rcases ih hnd' σ₁ with ⟨σ₂, hex₂, hnr₂, hkr₂, hkm₂, hst₂, hfr₂⟩
        have hlen : 1 + (j₂ :: rs).length = (j :: j₂ :: rs).length := by simp; omega
        refine ⟨σ₂, ?_, hnr₂, hkr₂, hkm₂, ?_, ?_⟩
        · change URAMExec ops (.seq (.instr (.nStore (B + 5 + j.val) nidReg (valRegs j)))
            (URAMStmt.seqList ((j₂ :: rs).map fun j' =>
              .instr (.nStore (B + 5 + j'.val) nidReg (valRegs j'))))) σ₀ σ₂ _
          rw [← hlen]; exact .seq (.instr _ _) hex₂
        · intro j' hj'
          rcases List.mem_cons.mp hj' with hj_eq | hjr
          · subst hj_eq
            rw [hfr₂ (B + 5 + j'.val) (σ₀.nReg nidReg) (fun j'' hj'' ⟨hb, _⟩ =>
              hnot (by have : j' = j'' := Fin.ext (by omega); subst this; exact hj''))]
            simp [σ₁, URAMInstr.step_eq, URAMState.setNMem_eq]
          · exact hst₂ j' hjr
        · intro b a hba
          rw [hfr₂ b a (fun j'' hj'' => hba j'' (List.mem_cons_of_mem j hj''))]
          have hne := hba j List.mem_cons_self
          simp only [σ₁, URAMInstr.step_eq, URAMState.setNMem_eq]
          by_cases hb : b = B + 5 + j.val
          · subst hb
            have ha : a ≠ σ₀.nReg nidReg := fun h => hne ⟨rfl, h⟩
            simp [Function.update_of_ne ha]
          · simp [Function.update_of_ne hb]
  rcases hgen (List.finRange valAr) (List.nodup_finRange valAr) σ with
    ⟨σ', hex, hnr, hkr, hkm, hst, hfr⟩
  rw [List.length_finRange] at hex
  exact ⟨σ', hex, hnr, hkr, hkm, fun j => hst j (List.mem_finRange j),
    fun b a hba => hfr b a fun j _ => hba j⟩

/-- `dlSetProg B keyRegs valRegs kSrc s0`: sets `M k v := kReg kSrc` (inserting, updating, or
unlinking & deleting if `kReg kSrc = 0`), using scratch registers `s0, ..., s0 + 7`.
Writes ONLY banks `[B, B + dlWidth valAr)`. -/
@[expose] public def dlSetProg (B : ℕ) {keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kSrc s0 : ℕ) : URAMStmt :=
  let delBranch : URAMStmt :=
    .ifnz (s0 + 3) (URAMStmt.seqList [
      .instr (.nConst (s0 + 6) 0),
      .instr (.nStore (B + 1) (s0 + 2) (s0 + 6)),
      .instr (.nLoad (s0 + 4) (B + 3) (s0 + 3)),
      .instr (.nLoad (s0 + 5) (B + 4) (s0 + 3)),
      .ifnz (s0 + 4)
        (.instr (.nStore (B + 4) (s0 + 4) (s0 + 5)))
        (.instr (.nStore (B + 2) s0 (s0 + 5))),
      .ifnz (s0 + 5)
        (.instr (.nStore (B + 3) (s0 + 5) (s0 + 4)))
        .skip
    ]) .skip
  let insNewBranch : URAMStmt := URAMStmt.seqList [
    .instr (.nConst (s0 + 6) 0),
    .instr (.nLoad (s0 + 3) B (s0 + 6)),
    .instr (.nConst (s0 + 7) 1),
    .instr (.nBin .add (s0 + 3) (s0 + 3) (s0 + 7)),
    .instr (.nStore B (s0 + 6) (s0 + 3)),
    .instr (.nStore (B + 1) (s0 + 2) (s0 + 3)),
    .instr (.kStore B (s0 + 3) kSrc),
    dlStoreCoords B (s0 + 3) valRegs,
    .instr (.nLoad (s0 + 4) (B + 2) s0),
    .instr (.nStore (B + 3) (s0 + 3) (s0 + 6)),
    .instr (.nStore (B + 4) (s0 + 3) (s0 + 4)),
    .instr (.nStore (B + 2) s0 (s0 + 3)),
    .ifnz (s0 + 4)
      (.instr (.nStore (B + 3) (s0 + 4) (s0 + 3)))
      .skip
  ]
  URAMStmt.seqList [
    progEncodeTuple keyRegs s0 (s0 + 6) (s0 + 7),
    progEncodeTuple valRegs (s0 + 1) (s0 + 6) (s0 + 7),
    progCantorPair (s0 + 2) s0 (s0 + 1) (s0 + 6) (s0 + 7),
    .instr (.nLoad (s0 + 3) (B + 1) (s0 + 2)),
    .instr (.kIsZero (s0 + 4) kSrc),
    .ifnz (s0 + 4) delBranch
      (.ifnz (s0 + 3) (.instr (.kStore B (s0 + 3) kSrc)) insNewBranch)
  ]

public theorem dlSetProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B : ℕ) {keyAr valAr : ℕ} (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ)
    (kSrc s0 : ℕ) : (dlSetProg B keyRegs valRegs kSrc s0).Valid ops := by
  refine URAMStmt.seqList_valid ops fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact progEncodeTuple_valid ops _ _ _ _
  · exact progEncodeTuple_valid ops _ _ _ _
  · exact progCantorPair_valid ops _ _ _ _ _
  · trivial
  · trivial
  · refine ⟨⟨URAMStmt.seqList_valid ops fun t ht => ?_, trivial⟩,
      ⟨trivial, URAMStmt.seqList_valid ops fun t ht => ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> repeat constructor
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact trivial
      · exact URAMStmt.seqList_valid ops fun u hu => by
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; trivial
      · exact ⟨trivial, trivial⟩

public theorem dlSetProg_writesNBank {B keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kSrc s0 : ℕ)
    {b : ℕ} (hb : b ∈ (dlSetProg B keyRegs valRegs kSrc s0).writesNBank) :
    B ≤ b ∧ b < B + dlWidth valAr := by
  rcases URAMStmt.writesNBank_seqList hb with ⟨s, hs, hbs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [progEncodeTuple_writesNBank] at hbs; exact absurd hbs (Finset.notMem_empty _)
  · rw [progEncodeTuple_writesNBank] at hbs; exact absurd hbs (Finset.notMem_empty _)
  · simp [progCantorPair_eq,
    URAMInstr.writesNBank_eq] at hbs
  · simp [URAMInstr.writesNBank_eq] at hbs
  · simp [URAMInstr.writesNBank_eq] at hbs
  · simp only [URAMStmt.writesNBank_ifnz, URAMStmt.writesNBank_skip, Finset.mem_union] at hbs
    rcases hbs with hdel | hins
    · rcases hdel with hdel | hskip
      · rcases URAMStmt.writesNBank_seqList hdel with ⟨t, ht, hbt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [URAMInstr.writesNBank_eq] at hbt
        all_goals simp only [dlWidth_eq]; omega
      · exact absurd hskip (Finset.notMem_empty _)
    · rcases hins with hupd | hnew
      · simp [URAMInstr.writesNBank_eq] at hupd
      · rcases URAMStmt.writesNBank_seqList hnew with ⟨t, ht, hbt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [URAMInstr.writesNBank_eq] at hbt
        · simp [URAMInstr.writesNBank_eq] at hbt
        · simp [URAMInstr.writesNBank_eq] at hbt
        · simp [URAMInstr.writesNBank_eq] at hbt
        · simp [URAMInstr.writesNBank_eq] at hbt; simp only [dlWidth_eq]; omega
        · simp [URAMInstr.writesNBank_eq] at hbt; simp only [dlWidth_eq]; omega
        · simp [URAMInstr.writesNBank_eq] at hbt
        · rcases URAMStmt.writesNBank_seqList hbt with ⟨u, hu, hbu⟩
          rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
          simp [URAMInstr.writesNBank_eq] at hbu
          simp only [dlWidth_eq]; omega
        · simp [URAMInstr.writesNBank_eq] at hbt
        · simp [URAMInstr.writesNBank_eq] at hbt; simp only [dlWidth_eq]; omega
        · simp [URAMInstr.writesNBank_eq] at hbt; simp only [dlWidth_eq]; omega
        · simp [URAMInstr.writesNBank_eq] at hbt; simp only [dlWidth_eq]; omega
        · simp [URAMInstr.writesNBank_eq] at hbt; simp only [dlWidth_eq]; omega

public theorem dlSetProg_writesKBank {B keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kSrc s0 : ℕ)
    {b : ℕ} (hb : b ∈ (dlSetProg B keyRegs valRegs kSrc s0).writesKBank) :
    b = B := by
  rcases URAMStmt.writesKBank_seqList hb with ⟨s, hs, hbs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [progEncodeTuple_writesKBank] at hbs; exact absurd hbs (Finset.notMem_empty _)
  · rw [progEncodeTuple_writesKBank] at hbs; exact absurd hbs (Finset.notMem_empty _)
  · simp [progCantorPair_eq,
    URAMInstr.writesKBank_eq] at hbs
  · simp [URAMInstr.writesKBank_eq] at hbs
  · simp [URAMInstr.writesKBank_eq] at hbs
  · simp only [URAMStmt.writesKBank_ifnz, URAMStmt.writesKBank_skip, Finset.mem_union] at hbs
    rcases hbs with hdel | hins
    · rcases hdel with hdel | hskip
      · rcases URAMStmt.writesKBank_seqList hdel with ⟨t, ht, hbt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [URAMInstr.writesKBank_eq] at hbt
      · exact absurd hskip (Finset.notMem_empty _)
    · rcases hins with hupd | hnew
      · simp only [URAMStmt.writesKBank_instr, URAMInstr.writesKBank_eq,
          Finset.mem_singleton] at hupd
        exact hupd
      · rcases URAMStmt.writesKBank_seqList hnew with ⟨t, ht, hbt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp only [URAMStmt.writesKBank_instr, URAMInstr.writesKBank_eq,
            Finset.mem_singleton] at hbt
          exact hbt
        · rcases URAMStmt.writesKBank_seqList hbt with ⟨u, hu, hbu⟩
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
          simp [URAMInstr.writesKBank_eq] at hbu
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt
        · simp [URAMInstr.writesKBank_eq] at hbt

/-- Exact specification of `dlSetProg`: updates `M k v := σ.kReg kSrc` in
`≤ 7 * keyAr + 8 * valAr + 30` steps, preserving `DLInv`, all registers `< s0`, all `kReg`,
and all banks outside `[B, B + dlWidth valAr)`. -/
public theorem dlSetProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {B keyAr valAr : ℕ} {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K}
    {keyRegs : Fin keyAr → ℕ} {valRegs : Fin valAr → ℕ} {kSrc s0 : ℕ}
    (hkeyDisj : ∀ j, keyRegs j < s0) (hvalDisj : ∀ j, valRegs j < s0)
    {σ : URAMState K} (hinv : DLRep B keyAr valAr M σ)
    {k : Fin keyAr → ℕ+} {v : Fin valAr → ℕ+}
    (hk : ∀ j, σ.nReg (keyRegs j) = (k j).val)
    (hv : ∀ j, σ.nReg (valRegs j) = (v j).val) :
    let M' := Function.update M k (Function.update (M k) v (σ.kReg kSrc))
    ∃ σ' t, URAMExec ops (dlSetProg B keyRegs valRegs kSrc s0) σ σ' t ∧
      t ≤ 7 * keyAr + 8 * valAr + 30 ∧
      DLInv B keyAr valAr M' σ' ∧
      σ'.kReg = σ.kReg ∧
      (∀ r, r < s0 → σ'.nReg r = σ.nReg r) ∧
      (∀ b, b < B ∨ B + dlWidth valAr ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  intro M'
  rcases progEncodeTuple_exec ops keyRegs (dst := s0) (t₁ := s0 + 6) (t₂ := s0 + 7)
      (by omega) (by omega) (by omega)
      (fun j => ⟨by have := hkeyDisj j; omega, by have := hkeyDisj j; omega,
        by have := hkeyDisj j; omega⟩) σ with
    ⟨σ₁, hex₁, hk₁, hnm₁, hkm₁, hkr₁, hreg₁⟩
  rcases progEncodeTuple_exec ops valRegs (dst := s0 + 1) (t₁ := s0 + 6) (t₂ := s0 + 7)
      (by omega) (by omega) (by omega)
      (fun j => ⟨by have := hvalDisj j; omega, by have := hvalDisj j; omega,
        by have := hvalDisj j; omega⟩) σ₁ with
    ⟨σ₂, hex₂, hv₂, hnm₂, hkm₂, hkr₂, hreg₂⟩
  rcases progCantorPair_exec ops (dst := s0 + 2) (r₁ := s0) (r₂ := s0 + 1)
      (t₁ := s0 + 6) (t₂ := s0 + 7) (by omega) (by omega) (by omega) σ₂ with
    ⟨σ₃, hex₃, hp₃, hnm₃, hkm₃, hkr₃, hreg₃⟩
  let σ₄ := (URAMInstr.nLoad (s0 + 3) (B + 1) (s0 + 2)).step ops σ₃
  let σ₅ := (URAMInstr.kIsZero (s0 + 4) kSrc).step ops σ₄
  have hnm₅ : σ₅.nMem = σ.nMem := hnm₃.trans (hnm₂.trans hnm₁)
  have hkm₅ : σ₅.kMem = σ.kMem := hkm₃.trans (hkm₂.trans hkm₁)
  have hkr₅ : σ₅.kReg = σ.kReg := hkr₃.trans (hkr₂.trans hkr₁)
  have hka : σ₅.nReg s0 = encodePNatTuple k := by
    have h45 : σ₅.nReg s0 = σ₃.nReg s0 := by
      simp [σ₅, σ₄, URAMInstr.step_eq, URAMState.setNReg_eq]
    rw [h45, hreg₃ s0 (by omega) (by omega) (by omega),
      hreg₂ s0 (by omega) (by omega) (by omega), hk₁]
    exact congrArg encodeTuple (funext hk)
  have hva : σ₂.nReg (s0 + 1) = encodePNatTuple v := by
    rw [hv₂]; exact congrArg encodeTuple (funext fun j => by
      rw [hreg₁ (valRegs j) (by have := hvalDisj j; omega) (by have := hvalDisj j; omega)
        (by have := hvalDisj j; omega), hv j])
  have hpa : σ₅.nReg (s0 + 2) = cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
    have h45 : σ₅.nReg (s0 + 2) = σ₃.nReg (s0 + 2) := by
      simp [σ₅, σ₄, URAMInstr.step_eq, URAMState.setNReg_eq]
    have hka2 : σ₂.nReg s0 = encodePNatTuple k := by
      rw [hreg₂ s0 (by omega) (by omega) (by omega), hk₁]
      exact congrArg encodeTuple (funext hk)
    rw [h45, hp₃, hka2, hva]
  have hnid : σ₅.nReg (s0 + 3) =
      σ.nMem (B + 1) (cantorPair (encodePNatTuple k) (encodePNatTuple v)) := by
    have h5 : σ₅.nReg (s0 + 3) = σ₄.nReg (s0 + 3) := by
      simp [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq]
    have hka2 : σ₂.nReg s0 = encodePNatTuple k := by
      rw [hreg₂ s0 (by omega) (by omega) (by omega), hk₁]
      exact congrArg encodeTuple (funext hk)
    rw [h5]
    simp only [σ₄, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hnm₃, hnm₂, hnm₁,
      hp₃, hka2, hva]
  have hpre₅ : ∀ r, r < s0 → σ₅.nReg r = σ.nReg r := fun r hr => by
    have h45 : σ₅.nReg r = σ₃.nReg r := by
      simp [σ₅, σ₄, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show r ≠ s0 + 4 by omega),
        Function.update_of_ne (show r ≠ s0 + 3 by omega)]
    rw [h45, hreg₃ r (by omega) (by omega) (by omega),
      hreg₂ r (by omega) (by omega) (by omega), hreg₁ r (by omega) (by omega) (by omega)]
  have hframe_of_exec : ∀ {σ' t},
      URAMExec ops (dlSetProg B keyRegs valRegs kSrc s0) σ σ' t →
      ∀ b, b < B ∨ B + dlWidth valAr ≤ b → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b := by
    intro σ' t hex b hb
    constructor
    · exact hex.nMem_preserved fun hmem => by
        have := dlSetProg_writesNBank keyRegs valRegs kSrc s0 hmem; omega
    · exact hex.kMem_preserved fun hmem => by
        have := dlSetProg_writesKBank keyRegs valRegs kSrc s0 hmem; simp only [dlWidth_eq] at hb;
          omega
  have hM'_eq : ∀ k' v', M' k' v' = if k' = k ∧ v' = v then σ.kReg kSrc else M k' v' := by
    intro k' v'
    by_cases hk' : k' = k
    · subst hk'
      by_cases hv' : v' = v
      · subst hv'; simp [M']
      · simp [M', hv']
    · simp [M', hk']
  have hkr4 : σ₄.kReg = σ.kReg := hkr₃.trans (hkr₂.trans hkr₁)
  by_cases hkz : σ.kReg kSrc = 0
  · -- Case 1: Delete (`kSrc = 0`)
    have hisz : σ₅.nReg (s0 + 4) ≠ 0 := by
      classical
      have h1 : σ₅.nReg (s0 + 4) = if σ₄.kReg kSrc = 0 then 1 else 0 := by
        simp [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq]
      rw [h1, hkr4, ite_eq_left hkz]; omega
    by_cases hM0 : M k v = 0
    · -- Subcase 1a: Already absent (`nid = 0`), no-op!
      have hnid0 : σ₅.nReg (s0 + 3) = 0 := by rw [hnid]; exact hinv.lookup_zero k v hM0
      have hex : URAMExec ops (dlSetProg B keyRegs valRegs kSrc s0) σ σ₅
          (7 * keyAr + 1 + (7 * valAr + 1 + (7 + (1 + (1 + (0 + 1 + 1)))))) :=
        .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq (.instr _ _) (.seq (.instr _ _)
          (.ifnz_true hisz (.ifnz_false hnid0 (.skip _)))))))
      have hMeq : M' = M := by
        funext k' v'; rw [hM'_eq]
        split_ifs with hkv
        · rcases hkv with ⟨rfl, rfl⟩; rw [hkz, hM0]
        · rfl
      refine ⟨σ₅, _, hex, by omega, ?_, hkr₅, hpre₅, hframe_of_exec hex⟩
      rw [hMeq]
      exact ⟨hinv.frame fun b _ _ => ⟨congrFun hnm₅.symm b, congrFun hkm₅.symm b⟩⟩
    · -- Subcase 1b: Present (`u ∈ buckets k`), unlink `u`!
      rcases hinv.lookup_nonzero k v hM0 with ⟨u, hu, hvu, hlu⟩
      have hnid_u : σ₅.nReg (s0 + 3) = u := by rw [hnid, hlu]
      have hu_pos : 0 < u := (hinv.linked k).pos u hu
      have hnid_ne : σ₅.nReg (s0 + 3) ≠ 0 := by rw [hnid_u]; omega
      rcases List.append_of_mem hu with ⟨L₁, L₂, hL⟩
      let τ₁ := (URAMInstr.nConst (s0 + 6) 0).step ops σ₅
      let τ₂ := (URAMInstr.nStore (B + 1) (s0 + 2) (s0 + 6)).step ops τ₁
      let τ₃ := (URAMInstr.nLoad (s0 + 4) (B + 3) (s0 + 3)).step ops τ₂
      let τ₄ := (URAMInstr.nLoad (s0 + 5) (B + 4) (s0 + 3)).step ops τ₃
      have hp_val : τ₄.nReg (s0 + 4) = σ.nMem (B + 3) u := by
        simp only [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_self, Function.update_of_ne (show s0 + 4 ≠ s0 + 5 by omega),
          Function.update_of_ne (show s0 + 3 ≠ s0 + 6 by omega),
          Function.update_of_ne (show B + 3 ≠ B + 1 by omega), hnm₅, hnid_u]
      have hnx_val : τ₄.nReg (s0 + 5) = σ.nMem (B + 4) u := by
        simp only [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_self,
          Function.update_of_ne (show s0 + 3 ≠ s0 + 4 by omega),
          Function.update_of_ne (show s0 + 3 ≠ s0 + 6 by omega),
          Function.update_of_ne (show B + 4 ≠ B + 1 by omega), hnm₅, hnid_u]
      have hs0_τ₄ : τ₄.nReg s0 = encodePNatTuple k := by
        simp only [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_of_ne (show s0 ≠ s0 + 5 by omega),
          Function.update_of_ne (show s0 ≠ s0 + 4 by omega),
          Function.update_of_ne (show s0 ≠ s0 + 6 by omega), hka]
      let p := σ.nMem (B + 3) u
      let nx := σ.nMem (B + 4) u
      let τ₅ := if p = 0 then τ₄.setNMem (B + 2) (encodePNatTuple k) nx
                else τ₄.setNMem (B + 4) p nx
      have hex₅ : URAMExec ops
          (.ifnz (s0 + 4) (.instr (.nStore (B + 4) (s0 + 4) (s0 + 5)))
            (.instr (.nStore (B + 2) s0 (s0 + 5)))) τ₄ τ₅ 2 := by
        by_cases hp0 : p = 0
        · have hreg0 : τ₄.nReg (s0 + 4) = 0 := by rw [hp_val]; exact hp0
          have hτ₅ : τ₅ = (URAMInstr.nStore (B + 2) s0 (s0 + 5)).step ops τ₄ := by
            simp [τ₅, hp0, URAMInstr.step_eq, hs0_τ₄, hnx_val, nx]
          rw [hτ₅]; exact .ifnz_false hreg0 (.instr _ _)
        · have hregne : τ₄.nReg (s0 + 4) ≠ 0 := by rw [hp_val]; exact hp0
          have hτ₅ : τ₅ = (URAMInstr.nStore (B + 4) (s0 + 4) (s0 + 5)).step ops τ₄ := by
            simp [τ₅, hp0, URAMInstr.step_eq, hp_val, hnx_val, p, nx]
          rw [hτ₅]; exact .ifnz_true hregne (.instr _ _)
      have hτ₅_nReg : τ₅.nReg = τ₄.nReg := by unfold τ₅; split_ifs <;> rfl
      let τ₆ := if nx = 0 then τ₅ else τ₅.setNMem (B + 3) nx p
      have hex₆ : ∃ t₆ ≤ 2, URAMExec ops
          (.ifnz (s0 + 5) (.instr (.nStore (B + 3) (s0 + 5) (s0 + 4))) .skip) τ₅ τ₆ t₆ := by
        by_cases hnx0 : nx = 0
        · have hreg0 : τ₅.nReg (s0 + 5) = 0 := by rw [hτ₅_nReg, hnx_val]; exact hnx0
          have hτ₆ : τ₆ = τ₅ := by simp [τ₆, hnx0]
          rw [hτ₆]; exact ⟨1, by omega, .ifnz_false hreg0 (.skip _)⟩
        · have hregne : τ₅.nReg (s0 + 5) ≠ 0 := by rw [hτ₅_nReg, hnx_val]; exact hnx0
          have hτ₆ : τ₆ = (URAMInstr.nStore (B + 3) (s0 + 5) (s0 + 4)).step ops τ₅ := by
            simp [τ₆, hnx0, URAMInstr.step_eq, hτ₅_nReg, hp_val, hnx_val, p, nx]
          rw [hτ₆]; exact ⟨2, by omega, .ifnz_true hregne (.instr _ _)⟩
      rcases hex₆ with ⟨t₆, ht₆, hex₆⟩
      have hex : URAMExec ops (dlSetProg B keyRegs valRegs kSrc s0) σ τ₆
          (7 * keyAr + 1 + (7 * valAr + 1 +
            (7 + (1 + (1 + ((1 + (1 + (1 + (1 + (2 + t₆))))) + 1 + 1)))))) :=
        .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq (.instr _ _) (.seq (.instr _ _)
          (.ifnz_true hisz (.ifnz_true hnid_ne
            (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) (.seq hex₅ hex₆)))))))))))
      have hτ₆_kMem : τ₆.kMem = σ.kMem := by
        have h1 : τ₆.kMem = τ₅.kMem := by unfold τ₆; split_ifs <;> rfl
        have h2 : τ₅.kMem = τ₄.kMem := by unfold τ₅; split_ifs <;> rfl
        rw [h1, h2]; exact hkm₅
      have hτ₆_kReg : τ₆.kReg = σ.kReg := by
        have h1 : τ₆.kReg = τ₅.kReg := by unfold τ₆; split_ifs <;> rfl
        have h2 : τ₅.kReg = τ₄.kReg := by unfold τ₅; split_ifs <;> rfl
        rw [h1, h2]; exact hkr₅
      have hτ₆_nReg : ∀ r, r < s0 → τ₆.nReg r = σ.nReg r := fun r hr => by
        have h1 : τ₆.nReg r = τ₅.nReg r := by unfold τ₆; split_ifs <;> rfl
        rw [h1, hτ₅_nReg]
        have h4 : τ₄.nReg r = σ₅.nReg r := by
          simp [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            Function.update_of_ne (show r ≠ s0 + 5 by omega),
            Function.update_of_ne (show r ≠ s0 + 4 by omega),
            Function.update_of_ne (show r ≠ s0 + 6 by omega)]
        rw [h4, hpre₅ r hr]
      have hτ₂_nMem : τ₂.nMem = Function.update σ.nMem (B + 1)
          (Function.update (σ.nMem (B + 1))
            (cantorPair (encodePNatTuple k) (encodePNatTuple v)) 0) := by
        simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, hnm₅, hpa]
      have hτ₄_nMem : τ₄.nMem = τ₂.nMem := rfl
      have hB0 : τ₆.nMem B = σ.nMem B := by
        have h1 : τ₆.nMem B = τ₅.nMem B := by
          unfold τ₆; split_ifs
          · rfl
          · simp [URAMState.setNMem_eq]
        have h2 : τ₅.nMem B = τ₄.nMem B := by
          unfold τ₅; split_ifs <;> simp [URAMState.setNMem_eq]
        rw [h1, h2, hτ₄_nMem, hτ₂_nMem, Function.update_of_ne (show B ≠ B + 1 by omega)]
      have hB1 : τ₆.nMem (B + 1) =
          Function.update (σ.nMem (B + 1))
            (cantorPair (encodePNatTuple k) (encodePNatTuple v)) 0 := by
        have h1 : τ₆.nMem (B + 1) = τ₅.nMem (B + 1) := by
          unfold τ₆; split_ifs
          · rfl
          · simp [URAMState.setNMem_eq]
        have h2 : τ₅.nMem (B + 1) = τ₄.nMem (B + 1) := by
          unfold τ₅; split_ifs <;> simp [URAMState.setNMem_eq]
        rw [h1, h2, hτ₄_nMem, hτ₂_nMem, Function.update_self]
      have hB2 : τ₆.nMem (B + 2) =
          if p = 0 then Function.update (σ.nMem (B + 2)) (encodePNatTuple k) nx
          else σ.nMem (B + 2) := by
        have h1 : τ₆.nMem (B + 2) = τ₅.nMem (B + 2) := by
          unfold τ₆; split_ifs
          · rfl
          · simp [URAMState.setNMem_eq]
        rw [h1]; unfold τ₅; split_ifs with hp0
        · simp [URAMState.setNMem_eq, hτ₄_nMem, hτ₂_nMem]
        · simp [URAMState.setNMem_eq, hτ₄_nMem, hτ₂_nMem]
      have hB3 : τ₆.nMem (B + 3) =
          if nx = 0 then σ.nMem (B + 3) else Function.update (σ.nMem (B + 3)) nx p := by
        have h5 : τ₅.nMem (B + 3) = σ.nMem (B + 3) := by
          unfold τ₅; split_ifs <;> simp [URAMState.setNMem_eq, hτ₄_nMem, hτ₂_nMem]
        unfold τ₆; split_ifs with hnx0
        · exact h5
        · simp [URAMState.setNMem_eq, h5]
      have hB4 : τ₆.nMem (B + 4) =
          if p = 0 then σ.nMem (B + 4) else Function.update (σ.nMem (B + 4)) p nx := by
        have h1 : τ₆.nMem (B + 4) = τ₅.nMem (B + 4) := by
          unfold τ₆; split_ifs
          · rfl
          · simp [URAMState.setNMem_eq]
        rw [h1]; unfold τ₅; split_ifs with hp0
        · simp [URAMState.setNMem_eq, hτ₄_nMem, hτ₂_nMem]
        · simp [URAMState.setNMem_eq, hτ₄_nMem, hτ₂_nMem]
      have hBcoord : ∀ j : Fin valAr,
          τ₆.nMem (B + 5 + j.val) = σ.nMem (B + 5 + j.val) := fun j => by
        have h1 : τ₆.nMem (B + 5 + j.val) = τ₅.nMem (B + 5 + j.val) := by
          unfold τ₆; split_ifs
          · rfl
          · simp [URAMState.setNMem_eq, Function.update_of_ne (show B + 5 + j.val ≠ B + 3 by omega)]
        have h2 : τ₅.nMem (B + 5 + j.val) = τ₄.nMem (B + 5 + j.val) := by
          unfold τ₅; split_ifs
          · simp [URAMState.setNMem_eq, Function.update_of_ne (show B + 5 + j.val ≠ B + 2 by omega)]
          · simp [URAMState.setNMem_eq, Function.update_of_ne (show B + 5 + j.val ≠ B + 4 by omega)]
        rw [h1, h2, hτ₄_nMem, hτ₂_nMem,
          Function.update_of_ne (show B + 5 + j.val ≠ B + 1 by omega)]
      have hp_mem : p ≠ 0 → p ∈ hinv.buckets k := by
        intro hpne
        have hlk := hinv.linked k
        rw [hL] at hlk
        cases L₁ with
        | nil =>
          have h0 := hlk.prev_head (by simp)
          exact absurd (by simpa [p] using h0) hpne
        | cons a as =>
          have hadj := (hlk.adj ((a :: as).length - 1) (by simp)).2
          have heq1 : ((a :: as) ++ u :: L₂)[(a :: as).length - 1 + 1]'(by simp) = u := by
            rw [List.getElem_append_right (by simp)]; simp
          rw [heq1] at hadj
          rw [hL]; change p ∈ (a :: as) ++ u :: L₂
          rw [show p = ((a :: as) ++ u :: L₂)[(a :: as).length - 1]'(by simp) from hadj]
          exact List.getElem_mem _
      have hnx_mem : nx ≠ 0 → nx ∈ hinv.buckets k := by
        intro hnxne
        have hlk := hinv.linked k
        rw [hL] at hlk
        cases L₂ with
        | nil =>
          have hlast := hlk.next_last (by simp)
          have heq : (L₁ ++ [u])[(L₁ ++ [u]).length - 1]'(by simp) = u := by
            rw [List.getElem_append_right (by simp)]; simp
          exact absurd (by simpa [nx, heq] using hlast) hnxne
        | cons b bs =>
          have hadj := (hlk.adj L₁.length (by simp)).1
          have heq1 : (L₁ ++ u :: b :: bs)[L₁.length]'(by simp) = u := by simp
          rw [heq1] at hadj
          rw [hL]; change nx ∈ L₁ ++ u :: b :: bs
          rw [show nx = (L₁ ++ u :: b :: bs)[L₁.length + 1]'(by simp) from hadj]
          exact List.getElem_mem _
      let buckets' := Function.update hinv.buckets k (L₁ ++ L₂)
      have hsub : ∀ k' w, w ∈ buckets' k' → w ∈ hinv.buckets k' := by
        intro k' w hw
        by_cases hk' : k' = k
        · subst hk'; simp only [buckets', Function.update_self] at hw
          rw [hL]
          rcases List.mem_append.mp hw with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem u h2)
        · simpa [buckets', Function.update_of_ne hk'] using hw
      have hne_u : ∀ k' w, w ∈ buckets' k' → w ≠ u := by
        intro k' w hw heq
        subst heq
        by_cases hk' : k' = k
        · subst hk'; simp only [buckets', Function.update_self] at hw
          have hnd := (hinv.linked k').nodup
          rw [hL, List.nodup_append] at hnd
          rcases List.mem_append.mp hw with h1 | h2
          · exact hnd.2.2 w h1 w List.mem_cons_self rfl
          · exact (List.nodup_cons.mp hnd.2.1).1 h2
        · exact hk' (hinv.disjoint_keys k' k w (hsub k' w hw) hu)
      refine ⟨τ₆, _, hex, by omega, ⟨{
        buckets := buckets'
        valOf := hinv.valOf
        linked := fun k' => ?_
        le_alloc := fun k' w hw => by rw [hB0]; exact hinv.le_alloc k' w (hsub k' w hw)
        disjoint_keys := fun k₁ k₂ w h1 h2 =>
          hinv.disjoint_keys k₁ k₂ w (hsub k₁ w h1) (hsub k₂ w h2)
        node_sound := fun k' w hw => ?_
        lookup_nonzero := fun k' v' hv' => ?_
        lookup_zero := fun k' v' hv' => ?_
      }⟩, hτ₆_kReg, hτ₆_nReg, hframe_of_exec hex⟩
      · by_cases hk' : k' = k
        · subst hk'
          simp only [buckets', Function.update_self, hB2, hB3, hB4]
          have hlk := hinv.linked k'
          rw [hL] at hlk
          have hunl := dlLinked_unlink hlk
          have hh' : (if p = 0 then Function.update (σ.nMem (B + 2)) (encodePNatTuple k') nx
              else σ.nMem (B + 2)) (encodePNatTuple k') =
              if p = 0 then nx else σ.nMem (B + 2) (encodePNatTuple k') := by
            split_ifs <;> simp
          rw [hh']
          exact hunl
        · simp only [buckets', Function.update_of_ne hk', hB2, hB3, hB4]
          have hne_enc : encodePNatTuple k' ≠ encodePNatTuple k := fun h =>
            hk' (encodePNatTuple_injective keyAr h)
          have hh' : (if p = 0 then Function.update (σ.nMem (B + 2)) (encodePNatTuple k) nx
              else σ.nMem (B + 2)) (encodePNatTuple k') = σ.nMem (B + 2) (encodePNatTuple k') := by
            split_ifs <;> simp [Function.update_of_ne hne_enc]
          rw [hh']
          refine dlLinked_frame (hinv.linked k') (fun w hw => ?_) (fun w hw => ?_)
          · split_ifs with hnx0
            · rfl
            · have hne : w ≠ nx := fun heq =>
                hk' (hinv.disjoint_keys k' k w hw (heq ▸ hnx_mem hnx0))
              exact Function.update_of_ne hne _ _
          · split_ifs with hp0
            · rfl
            · have hne : w ≠ p := fun heq =>
                hk' (hinv.disjoint_keys k' k w hw (heq ▸ hp_mem hp0))
              exact Function.update_of_ne hne _ _
      · have hw' := hsub k' w hw
        have hne := hne_u k' w hw
        rcases hinv.node_sound k' w hw' with ⟨hMne, hkval, hcoord, hpair⟩
        have hnotkv : ¬(k' = k ∧ hinv.valOf w = v) := by
          rintro ⟨rfl, hvw⟩
          have h1 : w = u := by rw [← hpair, hvw, hlu]
          exact hne h1
        have hpair_ne : cantorPair (encodePNatTuple k') (encodePNatTuple (hinv.valOf w)) ≠
            cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
          intro heq
          have hp := cantorPair_injective (a₁ := (_, _)) (a₂ := (_, _)) heq
          exact hnotkv ⟨encodePNatTuple_injective keyAr (congrArg Prod.fst hp),
            encodePNatTuple_injective valAr (congrArg Prod.snd hp)⟩
        rw [hM'_eq, ite_eq_right hnotkv, hτ₆_kMem, hB1, Function.update_of_ne hpair_ne]
        refine ⟨hMne, hkval, fun j => by rw [hBcoord j]; exact hcoord j, hpair⟩
      · rw [hM'_eq] at hv'
        have hnotkv : ¬(k' = k ∧ v' = v) := by
          intro hkv; rw [ite_eq_left hkv, hkz] at hv'; exact hv' rfl
        rw [ite_eq_right hnotkv] at hv'
        rcases hinv.lookup_nonzero k' v' hv' with ⟨w, hw, hvw, hlu'⟩
        have hpair_ne : cantorPair (encodePNatTuple k') (encodePNatTuple v') ≠
            cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
          intro heq
          have hp := cantorPair_injective (a₁ := (_, _)) (a₂ := (_, _)) heq
          exact hnotkv ⟨encodePNatTuple_injective keyAr (congrArg Prod.fst hp),
            encodePNatTuple_injective valAr (congrArg Prod.snd hp)⟩
        have hw_mem : w ∈ buckets' k' := by
          by_cases hk' : k' = k
          · subst hk'; simp only [buckets', Function.update_self]
            have hwne : w ≠ u := fun heq => hnotkv ⟨rfl, by rw [← hvw, heq, hvu]⟩
            rw [hL] at hw
            rcases List.mem_append.mp hw with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact absurd rfl hwne
              · exact List.mem_append_right _ h2'
          · simpa [buckets', Function.update_of_ne hk'] using hw
        rw [hB1, Function.update_of_ne hpair_ne]
        exact ⟨w, hw_mem, hvw, hlu'⟩
      · rw [hM'_eq] at hv'
        by_cases hkv : k' = k ∧ v' = v
        · rcases hkv with ⟨rfl, rfl⟩
          rw [hB1, Function.update_self]
        · rw [ite_eq_right hkv] at hv'
          have hpair_ne : cantorPair (encodePNatTuple k') (encodePNatTuple v') ≠
              cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
            intro heq
            have hp := cantorPair_injective (a₁ := (_, _)) (a₂ := (_, _)) heq
            exact hkv ⟨encodePNatTuple_injective keyAr (congrArg Prod.fst hp),
              encodePNatTuple_injective valAr (congrArg Prod.snd hp)⟩
          rw [hB1, Function.update_of_ne hpair_ne]
          exact hinv.lookup_zero k' v' hv'
  · -- Case 2: Insert or Update (`kSrc ≠ 0`)
    have hisz : σ₅.nReg (s0 + 4) = 0 := by
      classical
      have h1 : σ₅.nReg (s0 + 4) = if σ₄.kReg kSrc = 0 then 1 else 0 := by
        simp [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq]
      rw [h1, hkr4, ite_eq_right hkz]
    by_cases hM0 : M k v = 0
    · -- Subcase 2a: Fresh insert (`nid = 0`), allocate `u := alloc + 1` and prepend!
      have hnid0 : σ₅.nReg (s0 + 3) = 0 := by rw [hnid]; exact hinv.lookup_zero k v hM0
      let u := σ.nMem B 0 + 1
      have hu_pos : 0 < u := by omega
      have hu_fresh : ∀ k', u ∉ hinv.buckets k' := fun k' hu => by
        have := hinv.le_alloc k' u hu; omega
      let τ₁ := (URAMInstr.nConst (s0 + 6) 0).step ops σ₅
      let τ₂ := (URAMInstr.nLoad (s0 + 3) B (s0 + 6)).step ops τ₁
      let τ₃ := (URAMInstr.nConst (s0 + 7) 1).step ops τ₂
      let τ₄ := (URAMInstr.nBin .add (s0 + 3) (s0 + 3) (s0 + 7)).step ops τ₃
      let τ₅ := (URAMInstr.nStore B (s0 + 6) (s0 + 3)).step ops τ₄
      let τ₆ := (URAMInstr.nStore (B + 1) (s0 + 2) (s0 + 3)).step ops τ₅
      let τ₇ := (URAMInstr.kStore B (s0 + 3) kSrc).step ops τ₆
      have hτ₇_nid : τ₇.nReg (s0 + 3) = u := by
        simp [τ₇, τ₆, τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          URAMState.setKMem_eq, NBinOp.eval_eq, hnm₅, u]
      have hτ₇_s0 : τ₇.nReg s0 = encodePNatTuple k := by
        simp [τ₇, τ₆, τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          URAMState.setKMem_eq, hka]
      have hτ₇_s6 : τ₇.nReg (s0 + 6) = 0 := by
        simp [τ₇, τ₆, τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          URAMState.setKMem_eq]
      have hτ₇_pre : ∀ r, r < s0 → τ₇.nReg r = σ.nReg r := fun r hr => by
        have h : τ₇.nReg r = σ₅.nReg r := by
          simp [τ₇, τ₆, τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq,
            URAMState.setKMem_eq,
            Function.update_of_ne (show r ≠ s0 + 3 by omega),
            Function.update_of_ne (show r ≠ s0 + 7 by omega),
            Function.update_of_ne (show r ≠ s0 + 6 by omega)]
        rw [h, hpre₅ r hr]
      have hτ₇_nMem : τ₇.nMem =
          Function.update (Function.update σ.nMem B (Function.update (σ.nMem B) 0 u))
            (B + 1) (Function.update (σ.nMem (B + 1))
              (cantorPair (encodePNatTuple k) (encodePNatTuple v)) u) := by
        have hs2 : τ₅.nReg (s0 + 2) = cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
          simp [τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            hpa]
        have hs6 : τ₄.nReg (s0 + 6) = 0 := hτ₇_s6
        have hs3 : τ₄.nReg (s0 + 3) = u := hτ₇_nid
        have hs3' : τ₅.nReg (s0 + 3) = u := hτ₇_nid
        have h4 : τ₄.nMem = σ.nMem := hnm₅
        have h5 : τ₅.nMem = Function.update σ.nMem B (Function.update (σ.nMem B) 0 u) := by
          simp only [τ₅, URAMInstr.step_eq, URAMState.setNMem_eq, h4, hs6, hs3]
        change τ₆.nMem = _
        simp only [τ₆, URAMInstr.step_eq, URAMState.setNMem_eq, h5, hs2, hs3',
          Function.update_of_ne (show B + 1 ≠ B by omega)]
      have hτ₇_kMem : τ₇.kMem =
          Function.update σ.kMem B (Function.update (σ.kMem B) u (σ.kReg kSrc)) := by
        have h6km : τ₆.kMem = σ.kMem := hkm₅
        have h6kr : τ₆.kReg = σ.kReg := hkr₅
        have h6nid : τ₆.nReg (s0 + 3) = u := hτ₇_nid
        simp only [τ₇, URAMInstr.step_eq, URAMState.setKMem_eq, h6km, h6kr, h6nid]
      rcases exec_nStore_coords ops B (s0 + 3) valRegs τ₇ with
        ⟨τ₈, hex₈, hnr₈, hkr₈, hkm₈, hcoord₈, hfr₈⟩
      let h_old := σ.nMem (B + 2) (encodePNatTuple k)
      let τ₉ := (URAMInstr.nLoad (s0 + 4) (B + 2) s0).step ops τ₈
      let τ₁₀ := (URAMInstr.nStore (B + 3) (s0 + 3) (s0 + 6)).step ops τ₉
      let τ₁₁ := (URAMInstr.nStore (B + 4) (s0 + 3) (s0 + 4)).step ops τ₁₀
      let τ₁₂ := (URAMInstr.nStore (B + 2) s0 (s0 + 3)).step ops τ₁₁
      have hτ₈_B2 : τ₈.nMem (B + 2) (encodePNatTuple k) = h_old := by
        rw [hfr₈ (B + 2) _ (fun j ⟨hb, _⟩ => by omega), hτ₇_nMem,
          Function.update_of_ne (show B + 2 ≠ B + 1 by omega),
          Function.update_of_ne (show B + 2 ≠ B by omega)]
      have hτ₉_h : τ₉.nReg (s0 + 4) = h_old := by
        simp [τ₉, URAMInstr.step_eq, URAMState.setNReg_eq, hnr₈, hτ₇_s0, hτ₈_B2]
      have hτ₁₂_h : τ₁₂.nReg (s0 + 4) = h_old := hτ₉_h
      have hτ₁₂_u : τ₁₂.nReg (s0 + 3) = u := by
        simp [τ₁₂, τ₁₁, τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          hnr₈,
          hτ₇_nid]
      let τ₁₃ := if h_old ≠ 0 then τ₁₂.setNMem (B + 3) h_old u else τ₁₂
      have hex₁₃ : ∃ t₁₃ ≤ 2, URAMExec ops
          (.ifnz (s0 + 4) (.instr (.nStore (B + 3) (s0 + 4) (s0 + 3))) .skip) τ₁₂ τ₁₃ t₁₃ := by
        by_cases hh0 : h_old = 0
        · have hreg0 : τ₁₂.nReg (s0 + 4) = 0 := by rw [hτ₁₂_h]; exact hh0
          have hτ₁₃ : τ₁₃ = τ₁₂ := by simp [τ₁₃, hh0]
          rw [hτ₁₃]; exact ⟨1, by omega, .ifnz_false hreg0 (.skip _)⟩
        · have hregne : τ₁₂.nReg (s0 + 4) ≠ 0 := by rw [hτ₁₂_h]; exact hh0
          have hτ₁₃ : τ₁₃ = (URAMInstr.nStore (B + 3) (s0 + 4) (s0 + 3)).step ops τ₁₂ := by
            simp [τ₁₃, hh0, URAMInstr.step_eq, hτ₁₂_h, hτ₁₂_u]
          rw [hτ₁₃]; exact ⟨2, by omega, .ifnz_true hregne (.instr _ _)⟩
      rcases hex₁₃ with ⟨t₁₃, ht₁₃, hex₁₃⟩
      have hexNew : URAMExec ops
          (URAMStmt.seqList [
            .instr (.nConst (s0 + 6) 0),
            .instr (.nLoad (s0 + 3) B (s0 + 6)),
            .instr (.nConst (s0 + 7) 1),
            .instr (.nBin .add (s0 + 3) (s0 + 3) (s0 + 7)),
            .instr (.nStore B (s0 + 6) (s0 + 3)),
            .instr (.nStore (B + 1) (s0 + 2) (s0 + 3)),
            .instr (.kStore B (s0 + 3) kSrc),
            dlStoreCoords B (s0 + 3) valRegs,
            .instr (.nLoad (s0 + 4) (B + 2) s0),
            .instr (.nStore (B + 3) (s0 + 3) (s0 + 6)),
            .instr (.nStore (B + 4) (s0 + 3) (s0 + 4)),
            .instr (.nStore (B + 2) s0 (s0 + 3)),
            .ifnz (s0 + 4) (.instr (.nStore (B + 3) (s0 + 4) (s0 + 3))) .skip])
          σ₅ τ₁₃ (1 + (1 + (1 + (1 + (1 + (1 + (1 + (valAr + (1 + (1 + (1 + (1 + t₁₃)))))))))))) :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq hex₈ (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) hex₁₃)))))))))))
      have hex : URAMExec ops (dlSetProg B keyRegs valRegs kSrc s0) σ τ₁₃
          (7 * keyAr + 1 + (7 * valAr + 1 + (7 + (1 + (1 +
            ((1 + (1 + (1 + (1 + (1 + (1 + (1 + (valAr +
              (1 + (1 + (1 + (1 + t₁₃)))))))))))) + 1 + 1)))))) :=
        .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq (.instr _ _) (.seq (.instr _ _)
          (.ifnz_false hisz (.ifnz_false hnid0 hexNew))))))
      have hτ₁₃_kReg : τ₁₃.kReg = σ.kReg := by
        have h1 : τ₁₃.kReg = τ₁₂.kReg := by unfold τ₁₃; split_ifs <;> rfl
        rw [h1]; exact hkr₈.trans hkr₅
      have hτ₁₃_kMem : τ₁₃.kMem =
          Function.update σ.kMem B (Function.update (σ.kMem B) u (σ.kReg kSrc)) := by
        have h1 : τ₁₃.kMem = τ₁₂.kMem := by unfold τ₁₃; split_ifs <;> rfl
        rw [h1]; exact hkm₈.trans hτ₇_kMem
      have hτ₁₃_nReg : ∀ r, r < s0 → τ₁₃.nReg r = σ.nReg r := fun r hr => by
        have h1 : τ₁₃.nReg r = τ₁₂.nReg r := by unfold τ₁₃; split_ifs <;> rfl
        have h2 : τ₁₂.nReg r = τ₈.nReg r := by
          simp [τ₁₂, τ₁₁, τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            Function.update_of_ne (show r ≠ s0 + 4 by omega)]
        rw [h1, h2, hnr₈, hτ₇_pre r hr]
      have hB0 : τ₁₃.nMem B 0 = u := by
        have h1 : τ₁₃.nMem B 0 = τ₁₂.nMem B 0 := by
          unfold τ₁₃; split_ifs
          · simp [URAMState.setNMem_eq]
          · rfl
        have h2 : τ₁₂.nMem B 0 = τ₈.nMem B 0 := by
          simp [τ₁₂, τ₁₁, τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
        rw [h1, h2, hfr₈ B 0 (fun j ⟨hb, _⟩ => by omega), hτ₇_nMem,
          Function.update_of_ne (show B ≠ B + 1 by omega), Function.update_self,
          Function.update_self]
      have hB1 : τ₁₃.nMem (B + 1) = Function.update (σ.nMem (B + 1))
          (cantorPair (encodePNatTuple k) (encodePNatTuple v)) u := by
        have h1 : τ₁₃.nMem (B + 1) = τ₁₂.nMem (B + 1) := by
          unfold τ₁₃; split_ifs
          · simp [URAMState.setNMem_eq]
          · rfl
        have h2 : τ₁₂.nMem (B + 1) = τ₈.nMem (B + 1) := by
          simp [τ₁₂, τ₁₁, τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
        rw [h1, h2]
        funext a
        rw [hfr₈ (B + 1) a (fun j ⟨hb, _⟩ => by omega), hτ₇_nMem, Function.update_self]
      have hB2 : τ₁₃.nMem (B + 2) = Function.update (σ.nMem (B + 2)) (encodePNatTuple k) u := by
        have h1 : τ₁₃.nMem (B + 2) = τ₁₂.nMem (B + 2) := by
          unfold τ₁₃; split_ifs
          · simp [URAMState.setNMem_eq]
          · rfl
        have hs0 : τ₁₁.nReg s0 = encodePNatTuple k := by
          simp [τ₁₁, τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq, hnr₈,
            hτ₇_s0]
        have hs3 : τ₁₁.nReg (s0 + 3) = u := hτ₁₂_u
        rw [h1]
        funext a
        simp only [τ₁₂, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self, hs0, hs3]
        by_cases ha : a = encodePNatTuple k
        · subst ha; simp
        · simp only [Function.update_of_ne ha]
          have h2 : τ₁₁.nMem (B + 2) a = τ₈.nMem (B + 2) a := by
            simp [τ₁₁, τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
          rw [h2, hfr₈ (B + 2) a (fun j ⟨hb, _⟩ => by omega), hτ₇_nMem,
            Function.update_of_ne (show B + 2 ≠ B + 1 by omega),
            Function.update_of_ne (show B + 2 ≠ B by omega)]
      have hB3 : τ₁₃.nMem (B + 3) =
          if h_old ≠ 0 then Function.update (Function.update (σ.nMem (B + 3)) u 0) h_old u
          else Function.update (σ.nMem (B + 3)) u 0 := by
        have h12 : τ₁₂.nMem (B + 3) = Function.update (σ.nMem (B + 3)) u 0 := by
          have hs3 : τ₉.nReg (s0 + 3) = u := hτ₁₂_u
          have hs6 : τ₉.nReg (s0 + 6) = 0 := by
            simp [τ₉, URAMInstr.step_eq, URAMState.setNReg_eq, hnr₈, hτ₇_s6]
          funext a
          have h1 : τ₁₂.nMem (B + 3) a = τ₁₀.nMem (B + 3) a := by
            simp [τ₁₂, τ₁₁, URAMInstr.step_eq, URAMState.setNMem_eq]
          rw [h1]
          simp only [τ₁₀, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self, hs3, hs6]
          by_cases ha : a = u
          · subst ha; simp
          · simp only [Function.update_of_ne ha]
            rw [show τ₉.nMem = τ₈.nMem from rfl, hfr₈ (B + 3) a (fun j ⟨hb, _⟩ => by omega),
              hτ₇_nMem, Function.update_of_ne (show B + 3 ≠ B + 1 by omega),
              Function.update_of_ne (show B + 3 ≠ B by omega)]
        unfold τ₁₃; split_ifs with hh
        · simp [URAMState.setNMem_eq, h12]
        · exact h12
      have hB4 : τ₁₃.nMem (B + 4) = Function.update (σ.nMem (B + 4)) u h_old := by
        have h1 : τ₁₃.nMem (B + 4) = τ₁₂.nMem (B + 4) := by
          unfold τ₁₃; split_ifs
          · simp [URAMState.setNMem_eq]
          · rfl
        have hs3 : τ₁₀.nReg (s0 + 3) = u := hτ₁₂_u
        have hs4 : τ₁₀.nReg (s0 + 4) = h_old := hτ₉_h
        rw [h1]
        funext a
        have h2 : τ₁₂.nMem (B + 4) a = τ₁₁.nMem (B + 4) a := by
          simp [τ₁₂, URAMInstr.step_eq, URAMState.setNMem_eq]
        rw [h2]
        simp only [τ₁₁, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self, hs3, hs4]
        by_cases ha : a = u
        · subst ha; simp
        · simp only [Function.update_of_ne ha]
          have h3 : τ₁₀.nMem (B + 4) a = τ₈.nMem (B + 4) a := by
            simp [τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
          rw [h3, hfr₈ (B + 4) a (fun j ⟨hb, _⟩ => by omega), hτ₇_nMem,
            Function.update_of_ne (show B + 4 ≠ B + 1 by omega),
            Function.update_of_ne (show B + 4 ≠ B by omega)]
      have hBcoord : ∀ (j : Fin valAr) (w : ℕ),
          τ₁₃.nMem (B + 5 + j.val) w = if w = u then (v j).val else σ.nMem (B + 5 + j.val) w := by
        intro j w
        have h1 : τ₁₃.nMem (B + 5 + j.val) w = τ₈.nMem (B + 5 + j.val) w := by
          have ha : τ₁₃.nMem (B + 5 + j.val) w = τ₁₂.nMem (B + 5 + j.val) w := by
            unfold τ₁₃; split_ifs
            · simp [URAMState.setNMem_eq,
              Function.update_of_ne (show B + 5 + j.val ≠ B + 3 by omega)]
            · rfl
          have hb : τ₁₂.nMem (B + 5 + j.val) w = τ₈.nMem (B + 5 + j.val) w := by
            simp [τ₁₂, τ₁₁, τ₁₀, τ₉, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              Function.update_of_ne (show B + 5 + j.val ≠ B + 2 by omega),
              Function.update_of_ne (show B + 5 + j.val ≠ B + 4 by omega),
              Function.update_of_ne (show B + 5 + j.val ≠ B + 3 by omega)]
          exact ha.trans hb
        rw [h1]
        by_cases hw : w = u
        · subst hw
          rw [ite_eq_left rfl, ← hτ₇_nid, hcoord₈ j, hτ₇_pre (valRegs j) (hvalDisj j), hv j]
        · rw [ite_eq_right hw, hfr₈ (B + 5 + j.val) w (fun _ ⟨_, ha⟩ => hw (ha.trans hτ₇_nid)),
            hτ₇_nMem, Function.update_of_ne (show B + 5 + j.val ≠ B + 1 by omega),
            Function.update_of_ne (show B + 5 + j.val ≠ B by omega)]
      let buckets' := Function.update hinv.buckets k (u :: hinv.buckets k)
      let valOf' := Function.update hinv.valOf u v
      refine ⟨τ₁₃, _, hex, by omega, ⟨{
        buckets := buckets'
        valOf := valOf'
        linked := fun k' => ?_
        le_alloc := fun k' w hw => ?_
        disjoint_keys := fun k₁ k₂ w h1 h2 => ?_
        node_sound := fun k' w hw => ?_
        lookup_nonzero := fun k' v' hv' => ?_
        lookup_zero := fun k' v' hv' => ?_
      }⟩, hτ₁₃_kReg, hτ₁₃_nReg, hframe_of_exec hex⟩
      · by_cases hk' : k' = k
        · subst hk'
          simp only [buckets', Function.update_self, hB2, hB3, hB4]
          exact dlLinked_prepend (hinv.linked k') hu_pos (hu_fresh k')
        · simp only [buckets', Function.update_of_ne hk', hB2, hB3, hB4]
          have hne_enc : encodePNatTuple k' ≠ encodePNatTuple k := fun h =>
            hk' (encodePNatTuple_injective keyAr h)
          rw [Function.update_of_ne hne_enc]
          refine dlLinked_frame (hinv.linked k') (fun w hw => ?_) (fun w hw => ?_)
          · have hwu : w ≠ u := fun heq => hu_fresh k' (heq ▸ hw)
            split_ifs with hh0
            · have hwh : w ≠ h_old := by
                intro heq
                have hne_bk : hinv.buckets k ≠ [] := fun hem =>
                  hh0 ((dlLinked_head_eq_zero_iff (hinv.linked k)).mpr hem)
                cases hbk : hinv.buckets k with
                | nil => exact hne_bk hbk
                | cons a as =>
                  have hh_eq : h_old = a := by
                    have := (hinv.linked k).head_eq; rwa [hbk] at this
                  have hmem : h_old ∈ hinv.buckets k := by rw [hbk, hh_eq]; exact List.mem_cons_self
                  exact hk' (hinv.disjoint_keys k' k w hw (heq ▸ hmem))
              rw [Function.update_of_ne hwh, Function.update_of_ne hwu]
            · rw [Function.update_of_ne hwu]
          · have hwu : w ≠ u := fun heq => hu_fresh k' (heq ▸ hw)
            rw [Function.update_of_ne hwu]
      · rw [hB0]
        by_cases hk' : k' = k
        · subst hk'; simp only [buckets', Function.update_self] at hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact le_rfl
          · exact Nat.le_succ_of_le (hinv.le_alloc k' w hw')
        · simp only [buckets', Function.update_of_ne hk'] at hw
          exact Nat.le_succ_of_le (hinv.le_alloc k' w hw)
      · have hmem_case : ∀ k' w, w ∈ buckets' k' → (k' = k ∧ w = u) ∨ w ∈ hinv.buckets k' := by
          intro k' w hw
          by_cases hk' : k' = k
          · subst hk'; simp only [buckets', Function.update_self] at hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr hw'
          · simp only [buckets', Function.update_of_ne hk'] at hw; exact Or.inr hw
        rcases hmem_case k₁ w h1 with ⟨rfl, rfl⟩ | h1'
        · rcases hmem_case k₂ u h2 with ⟨rfl, _⟩ | h2'
          · rfl
          · exact absurd h2' (hu_fresh k₂)
        · rcases hmem_case k₂ w h2 with ⟨rfl, rfl⟩ | h2'
          · exact absurd h1' (hu_fresh k₁)
          · exact hinv.disjoint_keys k₁ k₂ w h1' h2'
      · by_cases hwu : w = u
        · subst hwu
          have hk' : k' = k := by
            by_contra hne
            simp only [buckets', Function.update_of_ne hne] at hw
            exact hu_fresh k' hw
          subst hk'
          refine ⟨by simp [valOf', hM'_eq, hkz], by simp [valOf', hτ₁₃_kMem, hM'_eq],
            fun j => by simp [valOf', hBcoord], by simp [valOf', hB1]⟩
        · have hw' : w ∈ hinv.buckets k' := by
            by_cases hk' : k' = k
            · subst hk'; simp only [buckets', Function.update_self] at hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact absurd rfl hwu
              · exact hw'
            · simpa [buckets', Function.update_of_ne hk'] using hw
          rcases hinv.node_sound k' w hw' with ⟨hMne, hkval, hcoord, hpair⟩
          have hvalw : valOf' w = hinv.valOf w := Function.update_of_ne hwu _ _
          have hnotkv : ¬(k' = k ∧ hinv.valOf w = v) := by
            rintro ⟨rfl, hvw⟩; rw [hvw] at hMne; exact hMne hM0
          have hpair_ne : cantorPair (encodePNatTuple k') (encodePNatTuple (hinv.valOf w)) ≠
              cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
            intro heq
            have hp := cantorPair_injective (a₁ := (_, _)) (a₂ := (_, _)) heq
            exact hnotkv ⟨encodePNatTuple_injective keyAr (congrArg Prod.fst hp),
              encodePNatTuple_injective valAr (congrArg Prod.snd hp)⟩
          rw [hvalw, hM'_eq, ite_eq_right hnotkv, hτ₁₃_kMem, Function.update_self,
            Function.update_of_ne hwu, hB1, Function.update_of_ne hpair_ne]
          exact ⟨hMne, hkval, fun j => by rw [hBcoord j w, ite_eq_right hwu]; exact hcoord j, hpair⟩
      · rw [hM'_eq] at hv'
        by_cases hkv : k' = k ∧ v' = v
        · rcases hkv with ⟨rfl, rfl⟩
          refine ⟨u, by simp [buckets'], by simp [valOf'], by simp [hB1]⟩
        · rw [ite_eq_right hkv] at hv'
          rcases hinv.lookup_nonzero k' v' hv' with ⟨w, hw, hvw, hlu'⟩
          have hwu : w ≠ u := fun heq => hu_fresh k' (heq ▸ hw)
          have hpair_ne : cantorPair (encodePNatTuple k') (encodePNatTuple v') ≠
              cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
            intro heq
            have hp := cantorPair_injective (a₁ := (_, _)) (a₂ := (_, _)) heq
            exact hkv ⟨encodePNatTuple_injective keyAr (congrArg Prod.fst hp),
              encodePNatTuple_injective valAr (congrArg Prod.snd hp)⟩
          have hw_mem : w ∈ buckets' k' := by
            by_cases hk' : k' = k
            · subst hk'; simp [buckets', List.mem_cons_of_mem u hw]
            · simp [buckets', Function.update_of_ne hk', hw]
          rw [hB1, Function.update_of_ne hpair_ne]
          exact ⟨w, hw_mem, by simp [valOf', Function.update_of_ne hwu, hvw], hlu'⟩
      · rw [hM'_eq] at hv'
        have hnotkv : ¬(k' = k ∧ v' = v) := by
          intro hkv; rw [ite_eq_left hkv] at hv'; exact hkz hv'
        rw [ite_eq_right hnotkv] at hv'
        have hpair_ne : cantorPair (encodePNatTuple k') (encodePNatTuple v') ≠
            cantorPair (encodePNatTuple k) (encodePNatTuple v) := by
          intro heq
          have hp := cantorPair_injective (a₁ := (_, _)) (a₂ := (_, _)) heq
          exact hnotkv ⟨encodePNatTuple_injective keyAr (congrArg Prod.fst hp),
            encodePNatTuple_injective valAr (congrArg Prod.snd hp)⟩
        rw [hB1, Function.update_of_ne hpair_ne]
        exact hinv.lookup_zero k' v' hv'
    · -- Subcase 2b: Existing entry (`nid = u ≠ 0`), update `kMem B u := kSrc` in place!
      rcases hinv.lookup_nonzero k v hM0 with ⟨u, hu, hvu, hlu⟩
      have hnid_u : σ₅.nReg (s0 + 3) = u := by rw [hnid, hlu]
      have hnid_ne : σ₅.nReg (s0 + 3) ≠ 0 := by
        rw [hnid_u]; exact Nat.ne_of_gt ((hinv.linked k).pos u hu)
      let σ₆ := (URAMInstr.kStore B (s0 + 3) kSrc).step ops σ₅
      have hex : URAMExec ops (dlSetProg B keyRegs valRegs kSrc s0) σ σ₆
          (7 * keyAr + 1 + (7 * valAr + 1 + (7 + (1 + (1 + (1 + 1 + 1)))))) :=
        .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq (.instr _ _) (.seq (.instr _ _)
          (.ifnz_false hisz (.ifnz_true hnid_ne (.instr _ _)))))))
      have hnm₆ : σ₆.nMem = σ.nMem := hnm₅
      have hkm₆ : σ₆.kMem =
          Function.update σ.kMem B (Function.update (σ.kMem B) u (σ.kReg kSrc)) := by
        simp [σ₆, URAMInstr.step_eq, URAMState.setKMem_eq, hnid_u, hkm₅, hkr₅]
      refine ⟨σ₆, _, hex, by omega, ⟨{
        buckets := hinv.buckets
        valOf := hinv.valOf
        linked := fun k' => by rw [hnm₆]; exact hinv.linked k'
        le_alloc := fun k' w hw => by rw [hnm₆]; exact hinv.le_alloc k' w hw
        disjoint_keys := hinv.disjoint_keys
        node_sound := fun k' w hw => ?_
        lookup_nonzero := fun k' v' hv' => ?_
        lookup_zero := fun k' v' hv' => ?_
      }⟩, hkr₅, hpre₅, hframe_of_exec hex⟩
      · rcases hinv.node_sound k' w hw with ⟨hMne, hkval, hcoord, hpair⟩
        rw [hnm₆, hkm₆, Function.update_self]
        by_cases hwu : w = u
        · subst hwu
          have hk' : k' = k := hinv.disjoint_keys k' k w hw hu
          subst hk'
          rw [hvu, hM'_eq, ite_eq_left ⟨rfl, rfl⟩, Function.update_self]
          exact ⟨hkz, rfl, fun j => by rw [← hvu]; exact hcoord j, by rw [← hvu]; exact hpair⟩
        · have hnotkv : ¬(k' = k ∧ hinv.valOf w = v) := by
            rintro ⟨rfl, hvw⟩
            exact hwu (by rw [← hpair, hvw, hlu])
          rw [hM'_eq, ite_eq_right hnotkv, Function.update_of_ne hwu]
          exact ⟨hMne, hkval, hcoord, hpair⟩
      · rw [hM'_eq] at hv'
        rw [hnm₆]
        by_cases hkv : k' = k ∧ v' = v
        · rcases hkv with ⟨rfl, rfl⟩; exact ⟨u, hu, hvu, hlu⟩
        · rw [ite_eq_right hkv] at hv'; exact hinv.lookup_nonzero k' v' hv'
      · rw [hM'_eq] at hv'
        have hnotkv : ¬(k' = k ∧ v' = v) := by
          intro hkv; rw [ite_eq_left hkv] at hv'; exact hkz hv'
        rw [ite_eq_right hnotkv] at hv'
        rw [hnm₆]; exact hinv.lookup_zero k' v' hv'

/-- `dlAddProg B keyRegs valRegs kSrc kTmp s0`: adds `kReg kSrc` to `M k v`, using temporary
semiring register `kTmp` (`kTmp ≠ kSrc`) and natural-number scratch registers `s0, ..., s0 + 7`. -/
@[expose] public def dlAddProg (B : ℕ) {keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kSrc kTmp s0 : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    dlLookupProg B keyRegs valRegs kTmp s0,
    .instr (.kAdd kTmp kTmp kSrc),
    dlSetProg B keyRegs valRegs kTmp s0
  ]

public theorem dlAddProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B : ℕ) {keyAr valAr : ℕ} (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ)
    (kSrc kTmp s0 : ℕ) : (dlAddProg B keyRegs valRegs kSrc kTmp s0).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dlLookupProg_valid ops _ _ _ _ _
    · trivial
    · exact dlSetProg_valid ops _ _ _ _ _

public theorem dlAddProg_writesNBank {B keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kSrc kTmp s0 : ℕ)
    {b : ℕ} (hb : b ∈ (dlAddProg B keyRegs valRegs kSrc kTmp s0).writesNBank) :
    B ≤ b ∧ b < B + dlWidth valAr := by
  rcases URAMStmt.writesNBank_seqList hb with ⟨s, hs, hbs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · rw [dlLookupProg_writesNBank] at hbs; exact absurd hbs (Finset.notMem_empty _)
  · simp [URAMInstr.writesNBank_eq] at hbs
  · exact dlSetProg_writesNBank keyRegs valRegs kTmp s0 hbs

public theorem dlAddProg_writesKBank {B keyAr valAr : ℕ}
    (keyRegs : Fin keyAr → ℕ) (valRegs : Fin valAr → ℕ) (kSrc kTmp s0 : ℕ)
    {b : ℕ} (hb : b ∈ (dlAddProg B keyRegs valRegs kSrc kTmp s0).writesKBank) :
    b = B := by
  rcases URAMStmt.writesKBank_seqList hb with ⟨s, hs, hbs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · rw [dlLookupProg_writesKBank] at hbs; exact absurd hbs (Finset.notMem_empty _)
  · simp [URAMInstr.writesKBank_eq] at hbs
  · exact dlSetProg_writesKBank keyRegs valRegs kTmp s0 hbs

public theorem dlAddProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {B keyAr valAr : ℕ} {M : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K}
    {keyRegs : Fin keyAr → ℕ} {valRegs : Fin valAr → ℕ} {kSrc kTmp s0 : ℕ}
    (hkt : kTmp ≠ kSrc)
    (hkeyDisj : ∀ j, keyRegs j < s0) (hvalDisj : ∀ j, valRegs j < s0)
    {σ : URAMState K} (hinv : DLRep B keyAr valAr M σ)
    {k : Fin keyAr → ℕ+} {v : Fin valAr → ℕ+}
    (hk : ∀ j, σ.nReg (keyRegs j) = (k j).val)
    (hv : ∀ j, σ.nReg (valRegs j) = (v j).val) :
    let M' := Function.update M k (Function.update (M k) v (M k v + σ.kReg kSrc))
    ∃ σ' t, URAMExec ops (dlAddProg B keyRegs valRegs kSrc kTmp s0) σ σ' t ∧
      t ≤ 14 * keyAr + 15 * valAr + 43 ∧
      DLInv B keyAr valAr M' σ' ∧
      (∀ r, r ≠ kTmp → σ'.kReg r = σ.kReg r) ∧
      (∀ r, r < s0 → σ'.nReg r = σ.nReg r) ∧
      (∀ b, b < B ∨ B + dlWidth valAr ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  intro M'
  rcases dlLookupProg_exec ops hkeyDisj hvalDisj hinv hk hv (kDst := kTmp) with
    ⟨σ₁, hex₁, hk₁, hnm₁, hkm₁, hpre₁, hkr₁⟩
  let σ₂ := (URAMInstr.kAdd kTmp kTmp kSrc).step ops σ₁
  have hinv₂ : DLRep B keyAr valAr M σ₂ :=
    hinv.frame fun b _ _ => ⟨congrFun hnm₁.symm b, congrFun hkm₁.symm b⟩
  have hk₂ : ∀ j, σ₂.nReg (keyRegs j) = (k j).val := fun j =>
    (hpre₁ _ (hkeyDisj j)).trans (hk j)
  have hv₂ : ∀ j, σ₂.nReg (valRegs j) = (v j).val := fun j =>
    (hpre₁ _ (hvalDisj j)).trans (hv j)
  have hval₂ : σ₂.kReg kTmp = M k v + σ.kReg kSrc := by
    simp [σ₂, URAMInstr.step_eq, URAMState.setKReg_eq, hk₁, hkr₁ kSrc hkt.symm]
  rcases dlSetProg_exec ops hkeyDisj hvalDisj hinv₂ hk₂ hv₂ (kSrc := kTmp) with
    ⟨σ₃, t₃, hex₃, ht₃, hinv₃, hkr₃, hpre₃, hfr₃⟩
  have hinv₃' : DLInv B keyAr valAr M' σ₃ := by
    rwa [hval₂] at hinv₃
  refine ⟨σ₃, _, .seq hex₁ (.seq (.instr _ _) hex₃), by omega, hinv₃', ?_, ?_, ?_⟩
  · intro r hr
    rw [hkr₃]
    simp [σ₂, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_of_ne hr, hkr₁ r hr]
  · intro r hr
    exact (hpre₃ r hr).trans (hpre₁ r hr)
  · intro b hb
    rcases hfr₃ b hb with ⟨hn, hk'⟩
    exact ⟨hn.trans (congrFun hnm₁ b), hk'.trans (congrFun hkm₁ b)⟩

end

end Papers.arxiv_2310_04118
