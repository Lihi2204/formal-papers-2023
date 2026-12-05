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

public import Papers.arxiv_2310_04118.RAMTableEnum
public import Papers.arxiv_2310_04118.Complexity

import Mathlib.Tactic.Linarith

/-!
# Verified `URAM` Relational Algebra Combinators on `DLTable`s

This module provides five reusable linear-time `URAM` combinators on `DLTable`s (all working over
every `CommSemiring K` and every `ops : URAMOps K`, preserving all untouched memory banks):

1. `dlRep_bucket_length_le`: general upper bound on `|buckets Fin.elim0|` from any covering list.
2. `dlScanInputRelProg`: scans a sparse input relation bank `10 + ri` into a `keyAr = 0` `DLTable`,
   filtering repeated-variable equalities in `O(|R^db|)` steps.
3. `dlProjectAddProg`: projects a `keyAr = 0` `DLTable` onto a subset of coordinates, summing
   weights across fibers in `O(|T|)` steps.
4. `dlProjectIndProg`: projects a `keyAr = 0` `DLTable` onto a subset of coordinates with indicator
   weight `1` in `O(|T|)` steps.
5. `dlGuardedJoinProg`: multiplies a guard `keyAr = 0` `DLTable` pointwise by lookups in a side
   `keyAr = 0` `DLTable` in `O(|T_guard|)` steps (also implements semijoins via `dlProjectIndProg`).
6. `dlRekeyProg`: re-indexes a `keyAr = 0` `DLTable` into a `(keyAr, valAr)` `DLTable` for
   `CursorPlan` in `O(|T|)` steps.
-/

namespace Papers.arxiv_2310_04118

public section

variable {K : Type*} [CommSemiring K]

/-! ## 1. General Bucket-Length Bound -/

/-- If every nonzero entry of a `keyAr = 0` `DLTable` lies in the image of a list `S` under `f`,
then the bucket list has length at most `S.length`. -/
public theorem dlRep_bucket_length_le {B k : ℕ} {M : (Fin 0 → ℕ+) → (Fin k → ℕ+) → K}
    {σ : URAMState K} (hinv : DLRep B 0 k M σ) {α : Type*} (S : List α)
    (f : α → Fin k → ℕ+) (hcov : ∀ v, M Fin.elim0 v ≠ 0 → ∃ a ∈ S, f a = v) :
    (hinv.buckets Fin.elim0).length ≤ S.length := by
  classical
  let L := hinv.buckets Fin.elim0
  have hnd_map : (L.map hinv.valOf).Nodup := by
    refine List.Nodup.map_on ?_ (hinv.linked Fin.elim0).nodup
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (hinv.node_sound Fin.elim0 u₁ hu₁).2.2.2
    have h2 := (hinv.node_sound Fin.elim0 u₂ hu₂).2.2.2
    rw [← h1, ← h2, heq]
  have hsub : (L.map hinv.valOf).toFinset ⊆ (S.map f).toFinset := by
    intro v hv
    rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨u, hu, rfl⟩
    rcases hcov _ (hinv.node_sound Fin.elim0 u hu).1 with ⟨a, ha, hfa⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, hfa⟩)
  calc
    L.length = (L.map hinv.valOf).length := (List.length_map _).symm
    _ = (L.map hinv.valOf).toFinset.card := (List.toFinset_card_of_nodup hnd_map).symm
    _ ≤ (S.map f).toFinset.card := Finset.card_le_card hsub
    _ ≤ (S.map f).length := List.toFinset_card_le _
    _ = S.length := List.length_map _

/-- Bank-disjointness helper: if `B₁ + dlWidth v₁ ≤ B₂ ∨ B₂ + dlWidth v₂ ≤ B₁`, then any bank `b`
in `[B₁, B₁ + dlWidth v₁)` lies outside `[B₂, B₂ + dlWidth v₂)`. -/
public theorem dlBank_disj_symm {B₁ v₁ B₂ v₂ : ℕ}
    (h : B₁ + dlWidth v₁ ≤ B₂ ∨ B₂ + dlWidth v₂ ≤ B₁) :
    ∀ b, B₁ ≤ b → b < B₁ + dlWidth v₁ → b < B₂ ∨ B₂ + dlWidth v₂ ≤ b := by
  intro b h1 h2; omega

/-! ## 2. Scanning a Sparse Input Relation into a `DLTable` (`dlScanInputRelProg`) -/

/-- Helper loading coordinates `0 .. ar - 1` of tuple `idx` (with `reg 4 = idx * ar`) from bank
`10 + ri` into registers `7 + j.val`. Uses scratch register `5`. -/
@[expose] public def dlScanLoadCoords (ri ar : ℕ) : URAMStmt :=
  URAMStmt.seqList ((List.finRange ar).map fun j =>
    URAMStmt.seqList [
      .instr (.nConst 5 j.val),
      .instr (.nBin .add 5 4 5),
      .instr (.nLoad (7 + j.val) (10 + ri) 5)
    ])

/-- Helper checking `reg (7 + j.val) = reg (7 + (firstOf (coordOf j)).val)` for all `j : Fin ar`,
clearing `reg 3` to `0` on any mismatch. Uses scratch register `6`. -/
@[expose] public def dlScanCheckMatch {ar k : ℕ} (coordOf : Fin ar → Fin k)
    (firstOf : Fin k → Fin ar) : URAMStmt :=
  URAMStmt.seqList ((List.finRange ar).map fun j =>
    URAMStmt.seqList [
      .instr (.nBin .eq 6 (7 + j.val) (7 + (firstOf (coordOf j)).val)),
      .ifnz 6 .skip (.instr (.nConst 3 0))
    ])

/-- `dlScanInputRelProg ri ar k coordOf firstOf dstB`: scans sparse input relation `ri` (length in
`nMem 2 ri`, tuples in `nMem (10 + ri)` and `kMem (10 + ri)`), filters tuples matching repeated
variables specified by `coordOf`/`firstOf`, and stores them into `keyAr = 0, valAr = k` `DLTable`
at bank `dstB`. Writes ONLY banks `[dstB, dstB + dlWidth k)`. -/
@[expose] public def dlScanInputRelProg (ri ar k : ℕ) (coordOf : Fin ar → Fin k)
    (firstOf : Fin k → Fin ar) (dstB : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 5 ri),
    .instr (.nLoad 0 2 5),
    .instr (.nConst 1 0),
    .instr (.nBin .sub 2 0 1),
    .whileNz 2 (URAMStmt.seqList [
      .instr (.kLoad 0 (10 + ri) 1),
      .instr (.nConst 5 ar),
      .instr (.nBin .mul 4 1 5),
      dlScanLoadCoords ri ar,
      .instr (.nConst 3 1),
      dlScanCheckMatch coordOf firstOf,
      .ifnz 3 (dlSetProg dstB Fin.elim0 (fun i => 7 + (firstOf i).val) 0 (7 + ar)) .skip,
      .instr (.nConst 5 1),
      .instr (.nBin .add 1 1 5),
      .instr (.nBin .sub 2 0 1)
    ])
  ]

public theorem dlScanInputRelProg_valid (ops : URAMOps K) (ri ar k : ℕ)
    (coordOf : Fin ar → Fin k) (firstOf : Fin k → Fin ar) (dstB : ℕ) :
    (dlScanInputRelProg ri ar k coordOf firstOf dstB).Valid ops := by
  refine URAMStmt.seqList_valid ops fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · refine URAMStmt.seqList_valid ops fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · exact URAMStmt.seqList_valid ops fun u hu => by
        rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
        exact URAMStmt.seqList_valid ops fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> trivial
    · trivial
    · exact URAMStmt.seqList_valid ops fun u hu => by
        rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
        exact URAMStmt.seqList_valid ops fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · trivial
          · exact ⟨trivial, trivial⟩
    · exact ⟨dlSetProg_valid ops _ _ _ _ _, trivial⟩
    · trivial
    · trivial
    · trivial

private theorem dlScanLoadCoords_exec (ops : URAMOps K) (ri ar : ℕ) (σ : URAMState K) :
    ∃ σ', URAMExec ops (dlScanLoadCoords ri ar) σ σ' (3 * ar) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ j : Fin ar, σ'.nReg (7 + j.val) = σ.nMem (10 + ri) (σ.nReg 4 + j.val)) ∧
      (∀ r, r < 7 → r ≠ 5 → σ'.nReg r = σ.nReg r) := by
  have hgen : ∀ (js : List (Fin ar)), js.Nodup → ∀ τ : URAMState K,
      ∃ τ', URAMExec ops (URAMStmt.seqList (js.map fun j =>
          URAMStmt.seqList [
            .instr (.nConst 5 j.val),
            .instr (.nBin .add 5 4 5),
            .instr (.nLoad (7 + j.val) (10 + ri) 5)
          ])) τ τ' (3 * js.length) ∧
        τ'.nMem = τ.nMem ∧ τ'.kMem = τ.kMem ∧ τ'.kReg = τ.kReg ∧
        (∀ j ∈ js, τ'.nReg (7 + j.val) = τ.nMem (10 + ri) (τ.nReg 4 + j.val)) ∧
        (∀ r, r < 7 → r ≠ 5 → τ'.nReg r = τ.nReg r) ∧
        (∀ j : Fin ar, j ∉ js → τ'.nReg (7 + j.val) = τ.nReg (7 + j.val)) := by
    intro js hnd
    induction js with
    | nil =>
      intro τ
      exact ⟨τ, .skip τ, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ _ => rfl, fun _ _ => rfl⟩
    | cons j rest ih =>
      intro τ
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let τ₁ := (URAMInstr.nConst 5 j.val).step ops τ
      let τ₂ := (URAMInstr.nBin .add 5 4 5).step ops τ₁
      let τ₃ := (URAMInstr.nLoad (7 + j.val) (10 + ri) 5).step ops τ₂
      have hex_step : URAMExec ops (URAMStmt.seqList [
            .instr (.nConst 5 j.val),
            .instr (.nBin .add 5 4 5),
            .instr (.nLoad (7 + j.val) (10 + ri) 5)
          ]) τ τ₃ 3 := .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      have hreg4 : τ₃.nReg 4 = τ.nReg 4 := by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show (4 : ℕ) ≠ 7 + j.val by omega)]
      have hload_j : τ₃.nReg (7 + j.val) = τ.nMem (10 + ri) (τ.nReg 4 + j.val) := by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq]
      have hpres_lt : ∀ r, r < 7 → r ≠ 5 → τ₃.nReg r = τ.nReg r := fun r hr h5 => by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show r ≠ 7 + j.val by omega), Function.update_of_ne h5]
      have hpres_gt : ∀ j' : Fin ar, j' ≠ j → τ₃.nReg (7 + j'.val) = τ.nReg (7 + j'.val) := by
        intro j' hne
        have h1 : 7 + j'.val ≠ 7 + j.val := fun h => hne (Fin.ext (by omega))
        have h2 : 7 + j'.val ≠ 5 := by omega
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne h1, Function.update_of_ne h2]
      cases rest with
      | nil =>
        refine ⟨τ₃, hex_step, rfl, rfl, rfl, ?_, hpres_lt, ?_⟩
        · intro j' hj'; simp only [List.mem_singleton] at hj'; subst hj'; exact hload_j
        · intro j' hj'; exact hpres_gt j' (fun h => hj' (by simp [h]))
      | cons j₂ rs =>
        rcases ih hnd' τ₃ with ⟨τ₄, hex₄, hnm₄, hkm₄, hkr₄, hld₄, hlt₄, hgt₄⟩
        have hlen : 3 + 3 * (j₂ :: rs).length = 3 * (j :: j₂ :: rs).length := by simp; omega
        refine ⟨τ₄, ?_, hnm₄, hkm₄, hkr₄, ?_,
          fun r hr h5 => (hlt₄ r hr h5).trans (hpres_lt r hr h5), fun j' hj' => ?_⟩
        · change URAMExec ops (.seq _ _) τ τ₄ _
          rw [← hlen]; exact .seq hex_step hex₄
        · intro j' hj'
          rcases List.mem_cons.mp hj' with hj_eq | hjr
          · subst hj_eq; exact (hgt₄ j' hnot).trans hload_j
          · rw [hld₄ j' hjr, hreg4]; rfl
        · have hne : j' ≠ j := fun h => hj' (by simp [h])
          have hnotr : j' ∉ j₂ :: rs := fun h => hj' (List.mem_cons_of_mem _ h)
          exact (hgt₄ j' hnotr).trans (hpres_gt j' hne)
  rcases hgen (List.finRange ar) (List.nodup_finRange ar) σ with
    ⟨σ', hex, hnm, hkm, hkr, hld, hlt, _⟩
  rw [List.length_finRange] at hex
  exact ⟨σ', hex, hnm, hkm, hkr, fun j => hld j (List.mem_finRange j), hlt⟩

private theorem dlScanCheckMatch_exec (ops : URAMOps K) {ar k : ℕ}
    (coordOf : Fin ar → Fin k) (firstOf : Fin k → Fin ar) (σ : URAMState K)
    (h3 : σ.nReg 3 = 1) :
    ∃ σ' t, URAMExec ops (dlScanCheckMatch coordOf firstOf) σ σ' t ∧
      t ≤ 3 * ar ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (σ'.nReg 3 ≠ 0 ↔ ∀ j : Fin ar, σ.nReg (7 + j.val) = σ.nReg (7 + (firstOf (coordOf j)).val)) ∧
      (∀ r, r ≠ 3 → r ≠ 6 → σ'.nReg r = σ.nReg r) := by
  have hgen : ∀ (js : List (Fin ar)) (τ : URAMState K),
      (τ.nReg 3 = 0 ∨ τ.nReg 3 = 1) →
      ∃ τ' t, URAMExec ops (URAMStmt.seqList (js.map fun j =>
          URAMStmt.seqList [
            .instr (.nBin .eq 6 (7 + j.val) (7 + (firstOf (coordOf j)).val)),
            .ifnz 6 .skip (.instr (.nConst 3 0))
          ])) τ τ' t ∧
        t ≤ 3 * js.length ∧
        τ'.nMem = τ.nMem ∧ τ'.kMem = τ.kMem ∧ τ'.kReg = τ.kReg ∧
        (τ'.nReg 3 ≠ 0 ↔
          τ.nReg 3 ≠ 0 ∧
            ∀ j ∈ js, τ.nReg (7 + j.val) = τ.nReg (7 + (firstOf (coordOf j)).val)) ∧
        (∀ r, r ≠ 3 → r ≠ 6 → τ'.nReg r = τ.nReg r) := by
    intro js
    induction js with
    | nil =>
      intro τ _
      exact ⟨τ, 0, .skip τ, by simp, rfl, rfl, rfl, by simp, fun _ _ _ => rfl⟩
    | cons j rest ih =>
      intro τ hτ3
      let τ₁ := (URAMInstr.nBin .eq 6 (7 + j.val) (7 + (firstOf (coordOf j)).val)).step ops τ
      have hstep : ∃ τ₂ t₂, URAMExec ops (URAMStmt.seqList [
            .instr (.nBin .eq 6 (7 + j.val) (7 + (firstOf (coordOf j)).val)),
            .ifnz 6 .skip (.instr (.nConst 3 0))
          ]) τ τ₂ t₂ ∧ t₂ ≤ 3 ∧
          τ₂.nMem = τ.nMem ∧ τ₂.kMem = τ.kMem ∧ τ₂.kReg = τ.kReg ∧
          (τ₂.nReg 3 = 0 ∨ τ₂.nReg 3 = 1) ∧
          (τ₂.nReg 3 ≠ 0 ↔
            τ.nReg 3 ≠ 0 ∧ τ.nReg (7 + j.val) = τ.nReg (7 + (firstOf (coordOf j)).val)) ∧
          (∀ r, r ≠ 3 → r ≠ 6 → τ₂.nReg r = τ.nReg r) := by
        by_cases heq : τ.nReg (7 + j.val) = τ.nReg (7 + (firstOf (coordOf j)).val)
        · have h6 : τ₁.nReg 6 ≠ 0 := by
            simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, heq]
          refine ⟨τ₁, 2, .seq (.instr _ _) (.ifnz_true h6 (.skip _)), by omega, rfl, rfl, rfl,
            ?_, ?_, fun r hr h6' => by
              simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h6']⟩
          · simpa [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq] using hτ3
          · simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, heq]
        · have h6 : τ₁.nReg 6 = 0 := by
            simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, heq]
          let τ₂ := (URAMInstr.nConst 3 0).step ops τ₁
          refine ⟨τ₂, 3, .seq (.instr _ _) (.ifnz_false h6 (.instr _ _)), by omega, rfl, rfl, rfl,
            Or.inl (by simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq]),
            by simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq, heq],
            fun r hr h6' => by
              simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne hr, Function.update_of_ne h6']⟩
      rcases hstep with ⟨τ₂, t₂, hex₂, ht₂, hnm₂, hkm₂, hkr₂, hτ₂3, hiff₂, hpres₂⟩
      cases rest with
      | nil =>
        refine ⟨τ₂, t₂, hex₂, by simp; omega, hnm₂, hkm₂, hkr₂, ?_, hpres₂⟩
        simpa using hiff₂
      | cons j₂ rs =>
        rcases ih τ₂ hτ₂3 with ⟨τ₃, t₃, hex₃, ht₃, hnm₃, hkm₃, hkr₃, hiff₃, hpres₃⟩
        refine ⟨τ₃, t₂ + t₃, .seq hex₂ hex₃, by simp only [List.length_cons] at ht₃ ⊢; omega,
          hnm₃.trans hnm₂, hkm₃.trans hkm₂, hkr₃.trans hkr₂, ?_,
          fun r hr h6' => (hpres₃ r hr h6').trans (hpres₂ r hr h6')⟩
        rw [hiff₃, hiff₂]
        have hreg_eq : ∀ j' : Fin ar,
            τ₂.nReg (7 + j'.val) = τ.nReg (7 + j'.val) := fun j' =>
          hpres₂ _ (by omega) (by omega)
        simp only [List.mem_cons, forall_eq_or_imp, hreg_eq, and_assoc]
  rcases hgen (List.finRange ar) σ (Or.inr h3) with
    ⟨σ', t, hex, ht, hnm, hkm, hkr, hiff, hpres⟩
  rw [List.length_finRange] at ht
  refine ⟨σ', t, hex, ht, hnm, hkm, hkr, ?_, hpres⟩
  simpa [h3] using hiff

/-- Full specification of `dlScanInputRelProg`: builds a `keyAr = 0, valAr = k` `DLTable` at bank
`dstB` storing `M Fin.elim0 v = R (fun j => v (coordOf j))` in `O(ts.length + 1)` steps, writing
ONLY banks `[dstB, dstB + dlWidth k)`. -/
public theorem dlScanInputRelProg_exec (ops : URAMOps K) {ri ar k dstB : ℕ}
    {coordOf : Fin ar → Fin k} {firstOf : Fin k → Fin ar}
    (hfirst : ∀ i : Fin k, coordOf (firstOf i) = i)
    (hbank : 10 + ri < dstB)
    {R : (Fin ar → ℕ+) → K} {ts : List (Fin ar → ℕ+)}
    (hmem : ∀ d, d ∈ ts ↔ R d ≠ 0)
    {σ : URAMState K}
    (hlen : σ.nMem 2 ri = ts.length)
    (hstore : ∀ t : Fin ts.length,
      σ.kMem (10 + ri) t.val = R ts[t] ∧
      ∀ j : Fin ar, σ.nMem (10 + ri) (t.val * ar + j.val) = (ts[t] j).val)
    (hzero : DLRep dstB 0 k (fun _ _ => 0) σ) :
    ∃ σ' t, URAMExec ops (dlScanInputRelProg ri ar k coordOf firstOf dstB) σ σ' t ∧
      t ≤ (6 * ar + 8 * k + 46) * ts.length + 6 ∧
      DLInv dstB 0 k (fun _ v => R (fun j => v (coordOf j))) σ' ∧
      (∀ b, b < dstB ∨ dstB + dlWidth k ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  let σ₁ := (URAMInstr.nConst 5 ri).step ops σ
  let σ₂ := (URAMInstr.nLoad 0 2 5).step ops σ₁
  let σ₃ := (URAMInstr.nConst 1 0).step ops σ₂
  let σ₄ := (URAMInstr.nBin .sub 2 0 1).step ops σ₃
  have hpre : URAMExec ops (URAMStmt.seqList [
      .instr (.nConst 5 ri), .instr (.nLoad 0 2 5),
      .instr (.nConst 1 0), .instr (.nBin .sub 2 0 1)]) σ σ₄ 4 :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
  have hσ₄_0 : σ₄.nReg 0 = ts.length := by
    simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hlen]
  have hσ₄_1 : σ₄.nReg 1 = 0 := by
    simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
  have hσ₄_2 : σ₄.nReg 2 = ts.length := by
    simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hlen]
  let body : URAMStmt := URAMStmt.seqList [
    .instr (.kLoad 0 (10 + ri) 1),
    .instr (.nConst 5 ar),
    .instr (.nBin .mul 4 1 5),
    dlScanLoadCoords ri ar,
    .instr (.nConst 3 1),
    dlScanCheckMatch coordOf firstOf,
    .ifnz 3 (dlSetProg dstB Fin.elim0 (fun i => 7 + (firstOf i).val) 0 (7 + ar)) .skip,
    .instr (.nConst 5 1),
    .instr (.nBin .add 1 1 5),
    .instr (.nBin .sub 2 0 1)
  ]
  let Mpref : ℕ → (Fin 0 → ℕ+) → (Fin k → ℕ+) → K := fun idx _ v =>
    if (fun j => v (coordOf j)) ∈ ts.take idx then R (fun j => v (coordOf j)) else 0
  have hloop : ∀ (rem idx : ℕ), idx + rem = ts.length →
      ∀ (τ : URAMState K),
        τ.nReg 0 = ts.length → τ.nReg 1 = idx → τ.nReg 2 = rem →
        DLInv dstB 0 k (Mpref idx) τ →
        (∀ b, b < dstB ∨ dstB + dlWidth k ≤ b → τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
        ∃ τ' t, URAMExec ops (.whileNz 2 body) τ τ' t ∧
          t ≤ (6 * ar + 8 * k + 46) * rem + 1 ∧
          DLInv dstB 0 k (Mpref ts.length) τ' ∧
          (∀ b, b < dstB ∨ dstB + dlWidth k ≤ b → τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx τ _ _ h2 hinv hfr
      have heq : idx = ts.length := by omega
      subst heq
      exact ⟨τ, 1, .while_false h2, by simp, hinv, hfr⟩
    | succ rem ih =>
      intro idx hidx τ h0 h1 h2 hinv hfr
      have hidx_lt : idx < ts.length := by omega
      have h2_ne : τ.nReg 2 ≠ 0 := by omega
      have hbank_10 : 10 + ri < dstB ∨ dstB + dlWidth k ≤ 10 + ri := Or.inl hbank
      have hst_k : τ.kMem (10 + ri) idx = R ts[idx] := by
        rw [(hfr _ hbank_10).2]; exact (hstore ⟨idx, hidx_lt⟩).1
      have hst_n : ∀ j : Fin ar, τ.nMem (10 + ri) (idx * ar + j.val) = (ts[idx] j).val := by
        intro j; rw [(hfr _ hbank_10).1]; exact (hstore ⟨idx, hidx_lt⟩).2 j
      let τ₁ := (URAMInstr.kLoad 0 (10 + ri) 1).step ops τ
      let τ₂ := (URAMInstr.nConst 5 ar).step ops τ₁
      let τ₃ := (URAMInstr.nBin .mul 4 1 5).step ops τ₂
      have hτ₃_4 : τ₃.nReg 4 = idx * ar := by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
          NBinOp.eval_eq, h1]
      have hτ₃_0 : τ₃.nReg 0 = ts.length := by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, h0]
      have hτ₃_1 : τ₃.nReg 1 = idx := by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, h1]
      have hτ₃_k0 : τ₃.kReg 0 = R ts[idx] := by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq, h1, hst_k]
      rcases dlScanLoadCoords_exec ops ri ar τ₃ with
        ⟨τ₄, hex₄, hnm₄, hkm₄, hkr₄, hcoords₄, hlt₄⟩
      let τ₅ := (URAMInstr.nConst 3 1).step ops τ₄
      rcases dlScanCheckMatch_exec ops coordOf firstOf τ₅
          (by simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq]) with
        ⟨τ₆, t₆, hex₆, ht₆, hnm₆, hkm₆, hkr₆, hmatch₆, hpres₆⟩
      have hcoords₆ : ∀ j : Fin ar, τ₆.nReg (7 + j.val) = (ts[idx] j).val := fun j => by
        rw [hpres₆ _ (by omega) (by omega)]
        have : τ₅.nReg (7 + j.val) = τ₄.nReg (7 + j.val) := by
          simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (show 7 + j.val ≠ 3 by omega)]
        rw [this, hcoords₄ j, hτ₃_4]
        exact hst_n j
      have hτ₆_0 : τ₆.nReg 0 = ts.length := by
        rw [hpres₆ 0 (by omega) (by omega)]
        have : τ₅.nReg 0 = τ₄.nReg 0 := by simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq]
        rw [this, hlt₄ 0 (by omega) (by omega), hτ₃_0]
      have hτ₆_1 : τ₆.nReg 1 = idx := by
        rw [hpres₆ 1 (by omega) (by omega)]
        have : τ₅.nReg 1 = τ₄.nReg 1 := by simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq]
        rw [this, hlt₄ 1 (by omega) (by omega), hτ₃_1]
      have hτ₆_k0 : τ₆.kReg 0 = R ts[idx] := by
        rw [hkr₆]; change τ₄.kReg 0 = _; rw [hkr₄, hτ₃_k0]
      have hnm₆_eq : τ₆.nMem = τ.nMem := hnm₆.trans hnm₄
      have hkm₆_eq : τ₆.kMem = τ.kMem := hkm₆.trans hkm₄
      have htake : ts.take (idx + 1) = ts.take idx ++ [ts[idx]] :=
        List.take_succ_eq_append_getElem hidx_lt
      have hset : ∃ τ₇ t₇,
          URAMExec ops (.ifnz 3 (dlSetProg dstB Fin.elim0 (fun i => 7 + (firstOf i).val) 0 (7 + ar))
            .skip) τ₆ τ₇ t₇ ∧
          t₇ ≤ 8 * k + 36 ∧
          τ₇.nReg 0 = ts.length ∧ τ₇.nReg 1 = idx ∧
          DLInv dstB 0 k (Mpref (idx + 1)) τ₇ ∧
          (∀ b, b < dstB ∨ dstB + dlWidth k ≤ b → τ₇.nMem b = σ.nMem b ∧ τ₇.kMem b = σ.kMem b) := by
        by_cases h3nz : τ₆.nReg 3 ≠ 0
        · have hm : ∀ j : Fin ar, ts[idx] j = ts[idx] (firstOf (coordOf j)) := by
            intro j
            have h := hmatch₆.mp h3nz j
            have hc1 : τ₅.nReg (7 + j.val) = (ts[idx] j).val := by
              have : τ₅.nReg (7 + j.val) = τ₄.nReg (7 + j.val) := by
                simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (show 7 + j.val ≠ 3 by omega)]
              rw [this, hcoords₄ j, hτ₃_4]; exact hst_n j
            have hc2 : τ₅.nReg (7 + (firstOf (coordOf j)).val) =
                (ts[idx] (firstOf (coordOf j))).val := by
              have : τ₅.nReg (7 + (firstOf (coordOf j)).val) =
                  τ₄.nReg (7 + (firstOf (coordOf j)).val) := by
                simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (show 7 + (firstOf (coordOf j)).val ≠ 3 by omega)]
              rw [this, hcoords₄ _, hτ₃_4]; exact hst_n _
            exact PNat.eq (by rw [← hc1, ← hc2]; exact h)
          let v : Fin k → ℕ+ := fun i => ts[idx] (firstOf i)
          have hrep₆ : DLRep dstB 0 k (Mpref idx) τ₆ :=
            (Classical.choice hinv).frame fun b _ _ =>
              ⟨congrFun hnm₆_eq.symm b, congrFun hkm₆_eq.symm b⟩
          rcases dlSetProg_exec ops (s0 := 7 + ar) (fun j => j.elim0)
              (fun i => by have := (firstOf i).isLt; omega)
              hrep₆ (k := Fin.elim0) (v := v) (fun j => j.elim0) (fun i => hcoords₆ (firstOf i))
              (kSrc := 0) with ⟨τ₇, t₇, hex₇, ht₇, hinv₇, _, hpre₇, hfr₇⟩
          have hM_eq : Function.update (Mpref idx) Fin.elim0
              (Function.update (Mpref idx Fin.elim0) v (τ₆.kReg 0)) = Mpref (idx + 1) := by
            funext k0 v'
            have hk0 : k0 = Fin.elim0 := funext fun j => j.elim0
            subst hk0
            rw [Function.update_self, hτ₆_k0]
            by_cases hv : v' = v
            · subst hv
              rw [Function.update_self]
              have hdj : (fun j => v (coordOf j)) = ts[idx] := funext fun j => (hm j).symm
              simp only [Mpref, hdj, htake, List.mem_append, List.mem_singleton,
                or_true, ↓reduceIte]
            · rw [Function.update_of_ne hv]
              have hne_d : (fun j => v' (coordOf j)) ≠ ts[idx] := by
                intro heq
                apply hv; funext i
                have := congrFun heq (firstOf i)
                simpa [v, hfirst i] using this
              simp only [Mpref, htake, List.mem_append, List.mem_singleton, hne_d, or_false]
          rw [hM_eq] at hinv₇
          refine ⟨τ₇, t₇ + 1, .ifnz_true h3nz hex₇, by omega,
            (hpre₇ 0 (by omega)).trans hτ₆_0, (hpre₇ 1 (by omega)).trans hτ₆_1,
            hinv₇, fun b hb => ?_⟩
          rcases hfr₇ b hb with ⟨hn, hk⟩
          exact ⟨hn.trans ((congrFun hnm₆_eq b).trans (hfr b hb).1),
            hk.trans ((congrFun hkm₆_eq b).trans (hfr b hb).2)⟩
        · push Not at h3nz
          have hno_v : ∀ v : Fin k → ℕ+, (fun j => v (coordOf j)) ≠ ts[idx] := by
            intro v heq
            have hm : ∀ j : Fin ar,
                τ₅.nReg (7 + j.val) = τ₅.nReg (7 + (firstOf (coordOf j)).val) := by
              intro j
              have hc1 : τ₅.nReg (7 + j.val) = (ts[idx] j).val := by
                have : τ₅.nReg (7 + j.val) = τ₄.nReg (7 + j.val) := by
                  simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq,
                    Function.update_of_ne (show 7 + j.val ≠ 3 by omega)]
                rw [this, hcoords₄ j, hτ₃_4]; exact hst_n j
              have hc2 : τ₅.nReg (7 + (firstOf (coordOf j)).val) =
                  (ts[idx] (firstOf (coordOf j))).val := by
                have : τ₅.nReg (7 + (firstOf (coordOf j)).val) =
                    τ₄.nReg (7 + (firstOf (coordOf j)).val) := by
                  simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq,
                    Function.update_of_ne (show 7 + (firstOf (coordOf j)).val ≠ 3 by omega)]
                rw [this, hcoords₄ _, hτ₃_4]; exact hst_n _
              rw [hc1, hc2, ← congrFun heq j, ← congrFun heq (firstOf (coordOf j)), hfirst]
            exact hmatch₆.mpr hm h3nz
          have hM_eq : Mpref idx = Mpref (idx + 1) := by
            funext k0 v'
            simp only [Mpref, htake, List.mem_append, List.mem_singleton, hno_v v', or_false]
          have hinv₆ : DLInv dstB 0 k (Mpref (idx + 1)) τ₆ := by
            rw [← hM_eq]
            exact ⟨(Classical.choice hinv).frame fun b _ _ =>
              ⟨congrFun hnm₆_eq.symm b, congrFun hkm₆_eq.symm b⟩⟩
          refine ⟨τ₆, 1, .ifnz_false h3nz (.skip _), by omega, hτ₆_0, hτ₆_1, hinv₆, fun b hb =>
            ⟨(congrFun hnm₆_eq b).trans (hfr b hb).1, (congrFun hkm₆_eq b).trans (hfr b hb).2⟩⟩
      rcases hset with ⟨τ₇, t₇, hex₇, ht₇, hτ₇_0, hτ₇_1, hinv₇, hfr₇⟩
      let τ₈ := (URAMInstr.nConst 5 1).step ops τ₇
      let τ₉ := (URAMInstr.nBin .add 1 1 5).step ops τ₈
      let τ₁₀ := (URAMInstr.nBin .sub 2 0 1).step ops τ₉
      have hex_body : URAMExec ops body τ τ₁₀
          (1 + (1 + (1 + (3 * ar + (1 + (t₆ + (t₇ + (1 + (1 + 1))))))))) :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq hex₄ (.seq (.instr _ _)
          (.seq hex₆ (.seq hex₇ (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))))))
      have hτ₁₀_0 : τ₁₀.nReg 0 = ts.length := by
        simp [τ₁₀, τ₉, τ₈, URAMInstr.step_eq, URAMState.setNReg_eq, hτ₇_0]
      have hτ₁₀_1 : τ₁₀.nReg 1 = idx + 1 := by
        simp [τ₁₀, τ₉, τ₈, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hτ₇_1]
      have hτ₁₀_2 : τ₁₀.nReg 2 = rem := by
        simp [τ₁₀, τ₉, τ₈, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hτ₇_0, hτ₇_1]
        omega
      have hinv₁₀ : DLInv dstB 0 k (Mpref (idx + 1)) τ₁₀ :=
        ⟨(Classical.choice hinv₇).frame fun _ _ _ => ⟨rfl, rfl⟩⟩
      rcases ih (idx + 1) (by omega) τ₁₀ hτ₁₀_0 hτ₁₀_1 hτ₁₀_2 hinv₁₀ hfr₇ with
        ⟨τ', t_rem, hex_rem, ht_rem, hinv', hfr'⟩
      refine ⟨τ', _ + t_rem + 1, .while_true h2_ne hex_body hex_rem, ?_, hinv', hfr'⟩
      have : (6 * ar + 8 * k + 46) * (rem + 1) =
          (6 * ar + 8 * k + 46) * rem + (6 * ar + 8 * k + 46) := Nat.mul_succ _ _
      omega
  have hinv₀ : DLInv dstB 0 k (Mpref 0) σ₄ := by
    have : Mpref 0 = fun _ _ => 0 := by funext _ _; simp [Mpref]
    rw [this]; exact ⟨hzero.frame fun _ _ _ => ⟨rfl, rfl⟩⟩
  rcases hloop ts.length 0 (by omega) σ₄ hσ₄_0 hσ₄_1 hσ₄_2 hinv₀ (fun _ _ => ⟨rfl, rfl⟩) with
    ⟨σ', t_loop, hex_loop, ht_loop, hinv', hfr'⟩
  have hM_final : Mpref ts.length = fun _ v => R (fun j => v (coordOf j)) := by
    funext _ v
    simp only [Mpref, List.take_length]
    by_cases hR : R (fun j => v (coordOf j)) = 0
    · simp [hR]
    · simp [(hmem _).mpr hR]
  rw [hM_final] at hinv'
  refine ⟨σ', 1 + (1 + (1 + (1 + t_loop))), ?_, by omega, hinv', hfr'⟩
  exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_loop)))

/-! ## 3. Additive Projection of a `DLTable` (`dlProjectAddProg`) -/

/-- `dlProjectAddProg srcB dstB proj`: projects a `keyAr = 0, valAr = k₁` `DLTable` at `srcB` onto
`k₂` coordinates via `proj : Fin k₂ → Fin k₁`, summing weights into an initially empty
`keyAr = 0, valAr = k₂` `DLTable` at `dstB`. Writes ONLY banks `[dstB, dstB + dlWidth k₂)`. -/
@[expose] public def dlProjectAddProg (srcB dstB : ℕ) {k₁ k₂ : ℕ}
    (proj : Fin k₂ → Fin k₁) : URAMStmt :=
  .seq (dlHeadProg srcB Fin.elim0 0 (1 + k₁))
    (dlForEachLoop srcB 0
      (.seq (dlReadNodeProg srcB 0 (fun j : Fin k₁ => 1 + j.val) 0)
        (dlAddProg dstB Fin.elim0 (fun j : Fin k₂ => 1 + (proj j).val) 0 1 (1 + k₁))))

public theorem dlProjectAddProg_valid (ops : URAMOps K) (srcB dstB : ℕ) {k₁ k₂ : ℕ}
    (proj : Fin k₂ → Fin k₁) : (dlProjectAddProg srcB dstB proj).Valid ops :=
  ⟨dlHeadProg_valid ops _ _ _ _,
    dlForEachLoop_valid ops _ _ ⟨dlReadNodeProg_valid ops _ _ _ _,
      dlAddProg_valid ops _ _ _ _ _ _⟩⟩

/-- Exact algebraic sum over a `DLRep` bucket equals the `Finset` sum over any superset of its
support. -/
public theorem dlBucket_proj_sum_eq {B k₁ k₂ : ℕ} {M₁ : (Fin 0 → ℕ+) → (Fin k₁ → ℕ+) → K}
    {σ : URAMState K} (hinv : DLRep B 0 k₁ M₁ σ) (proj : Fin k₂ → Fin k₁)
    (S : Finset (Fin k₁ → ℕ+)) (hS : ∀ v, M₁ Fin.elim0 v ≠ 0 → v ∈ S) (u : Fin k₂ → ℕ+) :
    ((hinv.buckets Fin.elim0).map fun w =>
      if (fun j => hinv.valOf w (proj j)) = u then M₁ Fin.elim0 (hinv.valOf w) else 0).sum =
      ∑ v ∈ S, if (fun j => v (proj j)) = u then M₁ Fin.elim0 v else 0 := by
  classical
  let L := hinv.buckets Fin.elim0
  have hnd : (L.map hinv.valOf).Nodup := by
    refine List.Nodup.map_on ?_ (hinv.linked Fin.elim0).nodup
    intro w₁ hw₁ w₂ hw₂ heq
    rw [← (hinv.node_sound Fin.elim0 w₁ hw₁).2.2.2,
      ← (hinv.node_sound Fin.elim0 w₂ hw₂).2.2.2, heq]
  have hsub : (L.map hinv.valOf).toFinset ⊆ S := by
    intro v hv
    rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨w, hw, rfl⟩
    exact hS _ (hinv.node_sound Fin.elim0 w hw).1
  let f : (Fin k₁ → ℕ+) → K := fun v => if (fun j => v (proj j)) = u then M₁ Fin.elim0 v else 0
  calc
    (L.map fun w => f (hinv.valOf w)).sum = ((L.map hinv.valOf).map f).sum := by
      rw [List.map_map]; rfl
    _ = ∑ v ∈ (L.map hinv.valOf).toFinset, f v := (List.sum_toFinset f hnd).symm
    _ = ∑ v ∈ S, f v := by
      refine Finset.sum_subset hsub fun v _ hv_not => ?_
      dsimp only [f]
      split_ifs with hpu
      · by_contra hne
        rcases hinv.lookup_nonzero Fin.elim0 v hne with ⟨w, hw, rfl, _⟩
        exact hv_not (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))
      · rfl

/-- Full specification of `dlProjectAddProg`. -/
public theorem dlProjectAddProg_exec (ops : URAMOps K) {srcB dstB k₁ k₂ : ℕ}
    (proj : Fin k₂ → Fin k₁)
    (hdisj : srcB + dlWidth k₁ ≤ dstB ∨ dstB + dlWidth k₂ ≤ srcB)
    {M₁ : (Fin 0 → ℕ+) → (Fin k₁ → ℕ+) → K} {σ : URAMState K}
    (hsrc : DLRep srcB 0 k₁ M₁ σ) (hdst : DLRep dstB 0 k₂ (fun _ _ => 0) σ) :
    let M₂ : (Fin 0 → ℕ+) → (Fin k₂ → ℕ+) → K := fun _ u =>
      ((hsrc.buckets Fin.elim0).map fun w =>
        if (fun j => hsrc.valOf w (proj j)) = u then M₁ Fin.elim0 (hsrc.valOf w) else 0).sum
    ∃ σ' t, URAMExec ops (dlProjectAddProg srcB dstB proj) σ σ' t ∧
      t ≤ (k₁ + 15 * k₂ + 46) * (hsrc.buckets Fin.elim0).length + 3 ∧
      DLInv dstB 0 k₂ M₂ σ' ∧
      (∀ b, b < dstB ∨ dstB + dlWidth k₂ ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro M₂
  rcases dlHeadProg_exec ops (keyRegs := Fin.elim0) (fun j => j.elim0) hsrc (k := Fin.elim0)
      (fun j => j.elim0) (dst := 0) (s0 := 1 + k₁) with ⟨σ₁, hex₁, hhead₁, _, hnm₁, hkm₁, _, _⟩
  let L := hsrc.buckets Fin.elim0
  let Mpref : List ℕ → (Fin 0 → ℕ+) → (Fin k₂ → ℕ+) → K := fun pref _ u =>
    (pref.map fun w =>
      if (fun j => hsrc.valOf w (proj j)) = u then M₁ Fin.elim0 (hsrc.valOf w) else 0).sum
  let P : List ℕ → URAMState K → Prop := fun pref τ =>
    DLInv dstB 0 k₂ (Mpref pref) τ ∧
    ∀ b, b < dstB ∨ dstB + dlWidth k₂ ≤ b → τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b
  have hP_reg : ∀ pref τ v, P pref τ → P pref (τ.setNReg 0 v) := fun _ _ _ h =>
    ⟨⟨(Classical.choice h.1).frame fun _ _ _ => ⟨rfl, rfl⟩⟩, h.2⟩
  have hsrc_out : ∀ b, srcB ≤ b → b < srcB + dlWidth k₁ → b < dstB ∨ dstB + dlWidth k₂ ≤ b :=
    dlBank_disj_symm hdisj
  have hbody : ∀ pref u suff (τ : URAMState K),
      L = pref ++ u :: suff → τ.nReg 0 = u → τ.nMem (srcB + 4) = σ.nMem (srcB + 4) → P pref τ →
      ∃ τ' t, URAMExec ops (.seq (dlReadNodeProg srcB 0 (fun j : Fin k₁ => 1 + j.val) 0)
          (dlAddProg dstB Fin.elim0 (fun j : Fin k₂ => 1 + (proj j).val) 0 1 (1 + k₁))) τ τ' t ∧
        t ≤ k₁ + 15 * k₂ + 44 ∧ τ'.nReg 0 = u ∧ τ'.nMem (srcB + 4) = σ.nMem (srcB + 4) ∧
        P (pref ++ [u]) τ' := by
    intro pref u suff τ hEq hreg _ ⟨hinv_p, hfr_p⟩
    have hu_mem : u ∈ L := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
    let hsrc_τ : DLRep srcB 0 k₁ M₁ τ := hsrc.frame fun b hb1 hb2 =>
      let h := hfr_p b (hsrc_out b hb1 hb2); ⟨h.1.symm, h.2.symm⟩
    rcases dlReadNodeProg_exec ops (valRegs := fun j : Fin k₁ => 1 + j.val)
        (fun j₁ j₂ h => Fin.ext (by dsimp at h; omega)) (fun j => by omega)
        hsrc_τ (k := Fin.elim0) hu_mem hreg (kDst := 0) with
      ⟨τ₁, hex_r, hk_r, hv_r, hnm_r, hkm_r, hpres_r, _⟩
    change τ₁.kReg 0 = M₁ Fin.elim0 (hsrc.valOf u) at hk_r
    have hinv_τ₁ : DLRep dstB 0 k₂ (Mpref pref) τ₁ :=
      (Classical.choice hinv_p).frame fun b _ _ => ⟨congrFun hnm_r.symm b, congrFun hkm_r.symm b⟩
    rcases dlAddProg_exec ops (keyRegs := Fin.elim0) (s0 := 1 + k₁) (by omega : (1 : ℕ) ≠ 0)
        (fun j => j.elim0) (fun j => by have := (proj j).isLt; omega) hinv_τ₁ (k := Fin.elim0)
        (v := fun j => hsrc.valOf u (proj j)) (fun j => j.elim0)
        (fun j => hv_r (proj j)) with ⟨τ₂, t₂, hex_a, ht_a, hinv_a, _, hpre_a, hfr_a⟩
    have hM_step : Function.update (Mpref pref) Fin.elim0
        (Function.update (Mpref pref Fin.elim0) (fun j => hsrc.valOf u (proj j))
          (Mpref pref Fin.elim0 (fun j => hsrc.valOf u (proj j)) + τ₁.kReg 0)) =
        Mpref (pref ++ [u]) := by
      funext k0 u'
      have hk0 : k0 = Fin.elim0 := funext fun j => j.elim0
      subst hk0
      rw [Function.update_self, hk_r]
      simp only [Mpref, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      by_cases hu' : u' = fun j => hsrc.valOf u (proj j)
      · subst hu'; simp [Function.update_self]
      · have hne : (fun j => hsrc.valOf u (proj j)) ≠ u' := fun h => hu' h.symm
        simp [Function.update_of_ne hu', hne]
    rw [hM_step] at hinv_a
    have hfr_τ₂ : ∀ b, b < dstB ∨ dstB + dlWidth k₂ ≤ b →
        τ₂.nMem b = σ.nMem b ∧ τ₂.kMem b = σ.kMem b := fun b hb => by
      rcases hfr_a b hb with ⟨hn, hk⟩
      exact ⟨hn.trans ((congrFun hnm_r b).trans (hfr_p b hb).1),
        hk.trans ((congrFun hkm_r b).trans (hfr_p b hb).2)⟩
    have h4_out : srcB + 4 < dstB ∨ dstB + dlWidth k₂ ≤ srcB + 4 :=
      hsrc_out (srcB + 4) (by omega) (by simp only [dlWidth_eq]; omega)
    refine ⟨τ₂, (k₁ + 1) + t₂, .seq hex_r hex_a, by omega,
      (hpre_a 0 (by omega)).trans ((hpres_r 0 (fun j => by omega)).trans hreg),
      (hfr_τ₂ _ h4_out).1, hinv_a, hfr_τ₂⟩
  have hP₀ : P [] σ₁ := by
    refine ⟨?_, fun b _ => ⟨congrFun hnm₁ b, congrFun hkm₁ b⟩⟩
    have : Mpref [] = fun _ _ => 0 := by funext _ _; simp [Mpref]
    rw [this]; exact ⟨hdst.frame fun b _ _ => ⟨congrFun hnm₁.symm b, congrFun hkm₁.symm b⟩⟩
  rcases dlForEachLoop_exec ops (hsrc.linked Fin.elim0) P hP_reg hbody
      hhead₁ (congrFun hnm₁ (srcB + 4)) hP₀ with ⟨σ', t_loop, hex_loop, ht_loop, hinv', hfr'⟩
  refine ⟨σ', (7 * 0 + 2) + t_loop, .seq hex₁ hex_loop, by linarith, hinv', hfr'⟩

/-! ## 4. Indicator Projection of a `DLTable` (`dlProjectIndProg`) -/

/-- `dlProjectIndProg srcB dstB proj`: projects a `keyAr = 0, valAr = k₁` `DLTable` at `srcB` onto
`k₂` coordinates via `proj : Fin k₂ → Fin k₁`, storing indicator weight `1` for every projected
tuple in the support of `srcB`. Writes ONLY banks `[dstB, dstB + dlWidth k₂)`. -/
@[expose] public def dlProjectIndProg (srcB dstB : ℕ) {k₁ k₂ : ℕ}
    (proj : Fin k₂ → Fin k₁) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.kOne 1),
    dlHeadProg srcB Fin.elim0 0 (1 + k₁),
    dlForEachLoop srcB 0
      (.seq (dlReadNodeProg srcB 0 (fun j : Fin k₁ => 1 + j.val) 0)
        (dlSetProg dstB Fin.elim0 (fun j : Fin k₂ => 1 + (proj j).val) 1 (1 + k₁)))
  ]

public theorem dlProjectIndProg_valid (ops : URAMOps K) (srcB dstB : ℕ) {k₁ k₂ : ℕ}
    (proj : Fin k₂ → Fin k₁) : (dlProjectIndProg srcB dstB proj).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact dlHeadProg_valid ops _ _ _ _
    · exact dlForEachLoop_valid ops _ _ ⟨dlReadNodeProg_valid ops _ _ _ _,
        dlSetProg_valid ops _ _ _ _ _⟩

/-- Full specification of `dlProjectIndProg`. -/
public theorem dlProjectIndProg_exec (ops : URAMOps K) {srcB dstB k₁ k₂ : ℕ}
    (proj : Fin k₂ → Fin k₁)
    (hdisj : srcB + dlWidth k₁ ≤ dstB ∨ dstB + dlWidth k₂ ≤ srcB)
    {M₁ : (Fin 0 → ℕ+) → (Fin k₁ → ℕ+) → K} {σ : URAMState K}
    (hsrc : DLRep srcB 0 k₁ M₁ σ) (hdst : DLRep dstB 0 k₂ (fun _ _ => 0) σ) :
    let M₂ : (Fin 0 → ℕ+) → (Fin k₂ → ℕ+) → K := fun _ u =>
      @ite _ (∃ v : Fin k₁ → ℕ+, M₁ Fin.elim0 v ≠ 0 ∧ (fun j => v (proj j)) = u)
        (Classical.propDecidable _) 1 0
    ∃ σ' t, URAMExec ops (dlProjectIndProg srcB dstB proj) σ σ' t ∧
      t ≤ (k₁ + 8 * k₂ + 38) * (hsrc.buckets Fin.elim0).length + 4 ∧
      DLInv dstB 0 k₂ M₂ σ' ∧
      (∀ b, b < dstB ∨ dstB + dlWidth k₂ ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro M₂
  let σ₀ := (URAMInstr.kOne 1).step ops σ
  have hsrc₀ : DLRep srcB 0 k₁ M₁ σ₀ := hsrc.frame fun _ _ _ => ⟨rfl, rfl⟩
  rcases dlHeadProg_exec ops (keyRegs := Fin.elim0) (fun j => j.elim0) hsrc₀ (k := Fin.elim0)
      (fun j => j.elim0) (dst := 0) (s0 := 1 + k₁) with ⟨σ₁, hex₁, hhead₁, _, hnm₁, hkm₁, hkr₁, _⟩
  let L := hsrc.buckets Fin.elim0
  let Mpref : List ℕ → (Fin 0 → ℕ+) → (Fin k₂ → ℕ+) → K := fun pref _ u =>
    if ∃ w ∈ pref, (fun j => hsrc.valOf w (proj j)) = u then 1 else 0
  let P : List ℕ → URAMState K → Prop := fun pref τ =>
    τ.kReg 1 = 1 ∧
    DLInv dstB 0 k₂ (Mpref pref) τ ∧
    ∀ b, b < dstB ∨ dstB + dlWidth k₂ ≤ b → τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b
  have hP_reg : ∀ pref τ v, P pref τ → P pref (τ.setNReg 0 v) := fun _ _ _ h =>
    ⟨h.1, ⟨(Classical.choice h.2.1).frame fun _ _ _ => ⟨rfl, rfl⟩⟩, h.2.2⟩
  have hsrc_out : ∀ b, srcB ≤ b → b < srcB + dlWidth k₁ → b < dstB ∨ dstB + dlWidth k₂ ≤ b :=
    dlBank_disj_symm hdisj
  have hbody : ∀ pref u suff (τ : URAMState K),
      L = pref ++ u :: suff → τ.nReg 0 = u → τ.nMem (srcB + 4) = σ.nMem (srcB + 4) → P pref τ →
      ∃ τ' t, URAMExec ops (.seq (dlReadNodeProg srcB 0 (fun j : Fin k₁ => 1 + j.val) 0)
          (dlSetProg dstB Fin.elim0 (fun j : Fin k₂ => 1 + (proj j).val) 1 (1 + k₁))) τ τ' t ∧
        t ≤ k₁ + 8 * k₂ + 36 ∧ τ'.nReg 0 = u ∧ τ'.nMem (srcB + 4) = σ.nMem (srcB + 4) ∧
        P (pref ++ [u]) τ' := by
    intro pref u suff τ hEq hreg _ ⟨hk1_τ, hinv_p, hfr_p⟩
    have hu_mem : u ∈ L := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
    let hsrc_τ : DLRep srcB 0 k₁ M₁ τ := hsrc.frame fun b hb1 hb2 =>
      let h := hfr_p b (hsrc_out b hb1 hb2); ⟨h.1.symm, h.2.symm⟩
    rcases dlReadNodeProg_exec ops (valRegs := fun j : Fin k₁ => 1 + j.val)
        (fun j₁ j₂ h => Fin.ext (by dsimp at h; omega)) (fun j => by omega)
        hsrc_τ (k := Fin.elim0) hu_mem hreg (kDst := 0) with
      ⟨τ₁, hex_r, _, hv_r, hnm_r, hkm_r, hpres_r, hkr_r⟩
    have hk1_τ₁ : τ₁.kReg 1 = 1 := (hkr_r 1 (by omega)).trans hk1_τ
    have hinv_τ₁ : DLRep dstB 0 k₂ (Mpref pref) τ₁ :=
      (Classical.choice hinv_p).frame fun b _ _ => ⟨congrFun hnm_r.symm b, congrFun hkm_r.symm b⟩
    rcases dlSetProg_exec ops (keyRegs := Fin.elim0) (s0 := 1 + k₁) (fun j => j.elim0)
        (fun j => by have := (proj j).isLt; omega)
        hinv_τ₁ (k := Fin.elim0) (v := fun j => hsrc.valOf u (proj j))
        (fun j => j.elim0) (fun j => hv_r (proj j)) (kSrc := 1) with
      ⟨τ₂, t₂, hex_s, ht_s, hinv_s, hkr_s, hpre_s, hfr_s⟩
    have hM_step : Function.update (Mpref pref) Fin.elim0
        (Function.update (Mpref pref Fin.elim0) (fun j => hsrc.valOf u (proj j)) (τ₁.kReg 1)) =
        Mpref (pref ++ [u]) := by
      funext k0 u'
      have hk0 : k0 = Fin.elim0 := funext fun j => j.elim0
      subst hk0
      rw [Function.update_self, hk1_τ₁]
      by_cases hu' : u' = fun j => hsrc.valOf u (proj j)
      · subst hu'
        rw [Function.update_self]
        have hex : ∃ w ∈ pref ++ [u], (fun j => hsrc.valOf w (proj j)) =
            fun j => hsrc.valOf u (proj j) := ⟨u, by simp, rfl⟩
        simp only [Mpref, hex, ↓reduceIte]
      · rw [Function.update_of_ne hu']
        have hiff : (∃ w ∈ pref ++ [u], (fun j => hsrc.valOf w (proj j)) = u') ↔
            (∃ w ∈ pref, (fun j => hsrc.valOf w (proj j)) = u') := by
          constructor
          · rintro ⟨w, hw, hwu⟩
            rcases List.mem_append.mp hw with hwp | hwu'
            · exact ⟨w, hwp, hwu⟩
            · simp only [List.mem_singleton] at hwu'; subst hwu'; exact absurd hwu.symm hu'
          · rintro ⟨w, hw, hwu⟩; exact ⟨w, List.mem_append_left _ hw, hwu⟩
        simp only [Mpref, hiff]
    rw [hM_step] at hinv_s
    have hfr_τ₂ : ∀ b, b < dstB ∨ dstB + dlWidth k₂ ≤ b →
        τ₂.nMem b = σ.nMem b ∧ τ₂.kMem b = σ.kMem b := fun b hb => by
      rcases hfr_s b hb with ⟨hn, hk⟩
      exact ⟨hn.trans ((congrFun hnm_r b).trans (hfr_p b hb).1),
        hk.trans ((congrFun hkm_r b).trans (hfr_p b hb).2)⟩
    have h4_out : srcB + 4 < dstB ∨ dstB + dlWidth k₂ ≤ srcB + 4 :=
      hsrc_out (srcB + 4) (by omega) (by simp only [dlWidth_eq]; omega)
    refine ⟨τ₂, (k₁ + 1) + t₂, .seq hex_r hex_s, by omega,
      (hpre_s 0 (by omega)).trans ((hpres_r 0 (fun j => by omega)).trans hreg),
      (hfr_τ₂ _ h4_out).1, by rw [hkr_s, hk1_τ₁], hinv_s, hfr_τ₂⟩
  have hP₀ : P [] σ₁ := by
    refine ⟨by rw [hkr₁]; simp [σ₀, URAMInstr.step_eq, URAMState.setKReg_eq], ?_,
      fun b _ => ⟨congrFun hnm₁ b, congrFun hkm₁ b⟩⟩
    have : Mpref [] = fun _ _ => 0 := by funext _ _; simp [Mpref]
    rw [this]; exact ⟨hdst.frame fun b _ _ => ⟨congrFun hnm₁.symm b, congrFun hkm₁.symm b⟩⟩
  rcases dlForEachLoop_exec ops (hsrc.linked Fin.elim0) P hP_reg hbody
      hhead₁ (congrFun hnm₁ (srcB + 4)) hP₀ with ⟨σ', t_loop, hex_loop, ht_loop, _, hinv', hfr'⟩
  have hM_eq : Mpref L = M₂ := by
    funext k0 u
    have hiff : (∃ w ∈ L, (fun j => hsrc.valOf w (proj j)) = u) ↔
        (∃ v : Fin k₁ → ℕ+, M₁ Fin.elim0 v ≠ 0 ∧ (fun j => v (proj j)) = u) := by
      constructor
      · rintro ⟨w, hw, hwu⟩
        exact ⟨hsrc.valOf w, (hsrc.node_sound Fin.elim0 w hw).1, hwu⟩
      · rintro ⟨v, hne, hvu⟩
        rcases hsrc.lookup_nonzero Fin.elim0 v hne with ⟨w, hw, rfl, _⟩
        exact ⟨w, hw, hvu⟩
    simp only [Mpref, M₂, hiff]
  rw [hM_eq] at hinv'
  refine ⟨σ', 1 + ((7 * 0 + 2) + t_loop), .seq (.instr _ _) (.seq hex₁ hex_loop),
    by linarith, hinv', hfr'⟩

/-! ## 5. Guarded Join / Semijoin of Two `DLTable`s (`dlGuardedJoinProg`) -/

/-- `dlGuardedJoinProg guardB sideB dstB map`: scans `guardB` (`keyAr = 0, valAr = k₁`), looks up
each projected tuple in `sideB` (`keyAr = 0, valAr = k₂`), multiplies weights, and writes the result
into `dstB` (`keyAr = 0, valAr = k₁`). Writes ONLY banks `[dstB, dstB + dlWidth k₁)`. -/
@[expose] public def dlGuardedJoinProg (guardB sideB dstB : ℕ) {k₁ k₂ : ℕ}
    (map : Fin k₂ → Fin k₁) : URAMStmt :=
  .seq (dlHeadProg guardB Fin.elim0 0 (1 + k₁))
    (dlForEachLoop guardB 0
      (URAMStmt.seqList [
        dlReadNodeProg guardB 0 (fun j : Fin k₁ => 1 + j.val) 0,
        dlLookupProg sideB Fin.elim0 (fun j : Fin k₂ => 1 + (map j).val) 1 (1 + k₁),
        .instr (.kMul 0 0 1),
        dlSetProg dstB Fin.elim0 (fun j : Fin k₁ => 1 + j.val) 0 (1 + k₁)
      ]))

public theorem dlGuardedJoinProg_valid (ops : URAMOps K) (guardB sideB dstB : ℕ) {k₁ k₂ : ℕ}
    (map : Fin k₂ → Fin k₁) : (dlGuardedJoinProg guardB sideB dstB map).Valid ops :=
  ⟨dlHeadProg_valid ops _ _ _ _,
    dlForEachLoop_valid ops _ _ (URAMStmt.seqList_valid ops fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact dlReadNodeProg_valid ops _ _ _ _
      · exact dlLookupProg_valid ops _ _ _ _ _
      · trivial
      · exact dlSetProg_valid ops _ _ _ _ _)⟩

/-- Full specification of `dlGuardedJoinProg`: computes
`M_out Fin.elim0 v = M₁ Fin.elim0 v * M₂ Fin.elim0 (fun j => v (map j))` in `O(|guardB| + 1)`
steps, writing ONLY banks `[dstB, dstB + dlWidth k₁)`. -/
public theorem dlGuardedJoinProg_exec (ops : URAMOps K) {guardB sideB dstB k₁ k₂ : ℕ}
    (map : Fin k₂ → Fin k₁)
    (hdisjG : guardB + dlWidth k₁ ≤ dstB ∨ dstB + dlWidth k₁ ≤ guardB)
    (hdisjS : sideB + dlWidth k₂ ≤ dstB ∨ dstB + dlWidth k₁ ≤ sideB)
    {M₁ : (Fin 0 → ℕ+) → (Fin k₁ → ℕ+) → K}
    {M₂ : (Fin 0 → ℕ+) → (Fin k₂ → ℕ+) → K} {σ : URAMState K}
    (hG : DLRep guardB 0 k₁ M₁ σ) (hS : DLRep sideB 0 k₂ M₂ σ)
    (hD : DLRep dstB 0 k₁ (fun _ _ => 0) σ) :
    let Mout : (Fin 0 → ℕ+) → (Fin k₁ → ℕ+) → K := fun _ v =>
      M₁ Fin.elim0 v * M₂ Fin.elim0 (fun j => v (map j))
    ∃ σ' t, URAMExec ops (dlGuardedJoinProg guardB sideB dstB map) σ σ' t ∧
      t ≤ (9 * k₁ + 7 * k₂ + 48) * (hG.buckets Fin.elim0).length + 3 ∧
      DLInv dstB 0 k₁ Mout σ' ∧
      (∀ b, b < dstB ∨ dstB + dlWidth k₁ ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro Mout
  rcases dlHeadProg_exec ops (keyRegs := Fin.elim0) (fun j => j.elim0) hG (k := Fin.elim0)
      (fun j => j.elim0) (dst := 0) (s0 := 1 + k₁) with ⟨σ₁, hex₁, hhead₁, _, hnm₁, hkm₁, _, _⟩
  let L := hG.buckets Fin.elim0
  let Mpref : List ℕ → (Fin 0 → ℕ+) → (Fin k₁ → ℕ+) → K := fun pref _ v =>
    if ∃ w ∈ pref, hG.valOf w = v then Mout Fin.elim0 v else 0
  let P : List ℕ → URAMState K → Prop := fun pref τ =>
    DLInv dstB 0 k₁ (Mpref pref) τ ∧
    ∀ b, b < dstB ∨ dstB + dlWidth k₁ ≤ b → τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b
  have hP_reg : ∀ pref τ v, P pref τ → P pref (τ.setNReg 0 v) := fun _ _ _ h =>
    ⟨⟨(Classical.choice h.1).frame fun _ _ _ => ⟨rfl, rfl⟩⟩, h.2⟩
  have hG_out := dlBank_disj_symm hdisjG
  have hS_out := dlBank_disj_symm hdisjS
  have hbody : ∀ pref u suff (τ : URAMState K),
      L = pref ++ u :: suff → τ.nReg 0 = u → τ.nMem (guardB + 4) = σ.nMem (guardB + 4) →
      P pref τ →
      ∃ τ' t, URAMExec ops (URAMStmt.seqList [
          dlReadNodeProg guardB 0 (fun j : Fin k₁ => 1 + j.val) 0,
          dlLookupProg sideB Fin.elim0 (fun j : Fin k₂ => 1 + (map j).val) 1 (1 + k₁),
          .instr (.kMul 0 0 1),
          dlSetProg dstB Fin.elim0 (fun j : Fin k₁ => 1 + j.val) 0 (1 + k₁)
        ]) τ τ' t ∧
        t ≤ 9 * k₁ + 7 * k₂ + 46 ∧ τ'.nReg 0 = u ∧
        τ'.nMem (guardB + 4) = σ.nMem (guardB + 4) ∧ P (pref ++ [u]) τ' := by
    intro pref u suff τ hEq hreg _ ⟨hinv_p, hfr_p⟩
    have hu_mem : u ∈ L := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
    let hG_τ : DLRep guardB 0 k₁ M₁ τ := hG.frame fun b hb1 hb2 =>
      let h := hfr_p b (hG_out b hb1 hb2); ⟨h.1.symm, h.2.symm⟩
    rcases dlReadNodeProg_exec ops (valRegs := fun j : Fin k₁ => 1 + j.val)
        (fun j₁ j₂ h => Fin.ext (by dsimp at h; omega)) (fun j => by omega)
        hG_τ (k := Fin.elim0) hu_mem hreg (kDst := 0) with
      ⟨τ₁, hex_r, hk_r, hv_r, hnm_r, hkm_r, hpres_r, _⟩
    change τ₁.kReg 0 = M₁ Fin.elim0 (hG.valOf u) at hk_r
    have hS_τ₁ : DLRep sideB 0 k₂ M₂ τ₁ := hS.frame fun b hb1 hb2 =>
      let h := hfr_p b (hS_out b hb1 hb2)
      ⟨(congrFun hnm_r b).trans h.1 |>.symm, (congrFun hkm_r b).trans h.2 |>.symm⟩
    rcases dlLookupProg_exec ops (keyRegs := Fin.elim0) (s0 := 1 + k₁) (fun j => j.elim0)
        (fun j => by have := (map j).isLt; omega)
        hS_τ₁ (k := Fin.elim0) (v := fun j => hG.valOf u (map j))
        (fun j => j.elim0) (fun j => hv_r (map j)) (kDst := 1) with
      ⟨τ₂, hex_l, hk_l, hnm_l, hkm_l, hpre_l, hkr_l⟩
    let τ₃ := (URAMInstr.kMul 0 0 1).step ops τ₂
    have hk0_τ₃ : τ₃.kReg 0 = Mout Fin.elim0 (hG.valOf u) := by
      simp [τ₃, URAMInstr.step_eq, URAMState.setKReg_eq, hkr_l 0 (by omega), hk_r, hk_l, Mout]
    have hinv_τ₃ : DLRep dstB 0 k₁ (Mpref pref) τ₃ :=
      (Classical.choice hinv_p).frame fun b _ _ =>
        ⟨((congrFun hnm_l b).trans (congrFun hnm_r b)).symm,
          ((congrFun hkm_l b).trans (congrFun hkm_r b)).symm⟩
    rcases dlSetProg_exec ops (keyRegs := Fin.elim0) (s0 := 1 + k₁) (fun j => j.elim0)
        (fun j => by omega)
        hinv_τ₃ (k := Fin.elim0) (v := hG.valOf u) (fun j => j.elim0)
        (fun j => (hpre_l (1 + j.val) (by omega)).trans (hv_r j)) (kSrc := 0) with
      ⟨τ₄, t₄, hex_s, ht_s, hinv_s, _, hpre_s, hfr_s⟩
    have hM_step : Function.update (Mpref pref) Fin.elim0
        (Function.update (Mpref pref Fin.elim0) (hG.valOf u) (τ₃.kReg 0)) =
        Mpref (pref ++ [u]) := by
      funext k0 v'
      have hk0 : k0 = Fin.elim0 := funext fun j => j.elim0
      subst hk0
      rw [Function.update_self, hk0_τ₃]
      by_cases hv : v' = hG.valOf u
      · subst hv
        rw [Function.update_self]
        have hex : ∃ w ∈ pref ++ [u], hG.valOf w = hG.valOf u := ⟨u, by simp, rfl⟩
        simp only [Mpref, hex, ↓reduceIte]
      · rw [Function.update_of_ne hv]
        have hiff : (∃ w ∈ pref ++ [u], hG.valOf w = v') ↔ (∃ w ∈ pref, hG.valOf w = v') := by
          constructor
          · rintro ⟨w, hw, hwu⟩
            rcases List.mem_append.mp hw with hwp | hwu'
            · exact ⟨w, hwp, hwu⟩
            · simp only [List.mem_singleton] at hwu'; subst hwu'; exact absurd hwu.symm hv
          · rintro ⟨w, hw, hwu⟩; exact ⟨w, List.mem_append_left _ hw, hwu⟩
        simp only [Mpref, hiff]
    rw [hM_step] at hinv_s
    have hfr_τ₄ : ∀ b, b < dstB ∨ dstB + dlWidth k₁ ≤ b →
        τ₄.nMem b = σ.nMem b ∧ τ₄.kMem b = σ.kMem b := fun b hb => by
      rcases hfr_s b hb with ⟨hn, hk⟩
      exact ⟨hn.trans ((congrFun hnm_l b).trans ((congrFun hnm_r b).trans (hfr_p b hb).1)),
        hk.trans ((congrFun hkm_l b).trans ((congrFun hkm_r b).trans (hfr_p b hb).2))⟩
    have h4_out := hG_out (guardB + 4) (by omega) (by simp only [dlWidth_eq]; omega)
    refine ⟨τ₄, (k₁ + 1) + ((7 * (0 + k₂) + 12) + (1 + t₄)),
      .seq hex_r (.seq hex_l (.seq (.instr _ _) hex_s)), by omega,
      (hpre_s 0 (by omega)).trans ((hpre_l 0 (by omega)).trans
        ((hpres_r 0 (fun j => by omega)).trans hreg)),
      (hfr_τ₄ _ h4_out).1, hinv_s, hfr_τ₄⟩
  have hP₀ : P [] σ₁ := by
    refine ⟨?_, fun b _ => ⟨congrFun hnm₁ b, congrFun hkm₁ b⟩⟩
    have : Mpref [] = fun _ _ => 0 := by funext _ _; simp [Mpref]
    rw [this]; exact ⟨hD.frame fun b _ _ => ⟨congrFun hnm₁.symm b, congrFun hkm₁.symm b⟩⟩
  rcases dlForEachLoop_exec ops (hG.linked Fin.elim0) P hP_reg hbody
      hhead₁ (congrFun hnm₁ (guardB + 4)) hP₀ with ⟨σ', t_loop, hex_loop, ht_loop, hinv', hfr'⟩
  have hM_eq : Mpref L = Mout := by
    funext k0 v
    have hk0 : k0 = Fin.elim0 := funext fun j => j.elim0
    subst hk0
    by_cases hM1 : M₁ Fin.elim0 v = 0
    · simp only [Mpref, Mout, hM1, zero_mul, ite_self]
    · rcases hG.lookup_nonzero Fin.elim0 v hM1 with ⟨w, hw, rfl, _⟩
      have hex : ∃ w' ∈ L, hG.valOf w' = hG.valOf w := ⟨w, hw, rfl⟩
      simp only [Mpref, hex, ↓reduceIte]
  rw [hM_eq] at hinv'
  refine ⟨σ', (7 * 0 + 2) + t_loop, .seq hex₁ hex_loop, by linarith, hinv', hfr'⟩

/-! ## 6. Re-Indexing a `keyAr = 0` `DLTable` into a `(keyAr, valAr)` `DLTable` (`dlRekeyProg`) -/

/-- `dlRekeyProg srcB dstB keyMap valMap`: partitions a `keyAr = 0, valAr = k` `DLTable` at `srcB`
into a `(keyAr, valAr)` `DLTable` at `dstB` indexed by `(v ∘ keyMap, v ∘ valMap)`. Writes ONLY banks
`[dstB, dstB + dlWidth valAr)`. -/
@[expose] public def dlRekeyProg (srcB dstB : ℕ) {k keyAr valAr : ℕ}
    (keyMap : Fin keyAr → Fin k) (valMap : Fin valAr → Fin k) : URAMStmt :=
  .seq (dlHeadProg srcB Fin.elim0 0 (1 + k))
    (dlForEachLoop srcB 0
      (.seq (dlReadNodeProg srcB 0 (fun j : Fin k => 1 + j.val) 0)
        (dlSetProg dstB (fun r => 1 + (keyMap r).val) (fun q => 1 + (valMap q).val) 0 (1 + k))))

public theorem dlRekeyProg_valid (ops : URAMOps K) (srcB dstB : ℕ) {k keyAr valAr : ℕ}
    (keyMap : Fin keyAr → Fin k) (valMap : Fin valAr → Fin k) :
    (dlRekeyProg srcB dstB keyMap valMap).Valid ops :=
  ⟨dlHeadProg_valid ops _ _ _ _,
    dlForEachLoop_valid ops _ _ ⟨dlReadNodeProg_valid ops _ _ _ _,
      dlSetProg_valid ops _ _ _ _ _⟩⟩

/-- Full specification of `dlRekeyProg`: when `(keyMap, valMap)` jointly determine all `k`
coordinates, re-indexes `M` into `M'` in `O(|srcB| + 1)` steps. -/
public theorem dlRekeyProg_exec (ops : URAMOps K) {srcB dstB k keyAr valAr : ℕ}
    (keyMap : Fin keyAr → Fin k) (valMap : Fin valAr → Fin k)
    (hcover : ∀ v₁ v₂ : Fin k → ℕ+,
      (∀ r, v₁ (keyMap r) = v₂ (keyMap r)) → (∀ q, v₁ (valMap q) = v₂ (valMap q)) → v₁ = v₂)
    (hdisj : srcB + dlWidth k ≤ dstB ∨ dstB + dlWidth valAr ≤ srcB)
    {M : (Fin 0 → ℕ+) → (Fin k → ℕ+) → K} {σ : URAMState K}
    (hsrc : DLRep srcB 0 k M σ) (hdst : DLRep dstB keyAr valAr (fun _ _ => 0) σ) :
    let M' : (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K := fun kk vv =>
      @dite _ (∃ v : Fin k → ℕ+, (fun r => v (keyMap r)) = kk ∧ (fun q => v (valMap q)) = vv)
        (Classical.propDecidable _) (fun h => M Fin.elim0 (Classical.choose h)) (fun _ => 0)
    ∃ σ' t, URAMExec ops (dlRekeyProg srcB dstB keyMap valMap) σ σ' t ∧
      t ≤ (k + 7 * keyAr + 8 * valAr + 38) * (hsrc.buckets Fin.elim0).length + 3 ∧
      DLInv dstB keyAr valAr M' σ' ∧
      (∀ v : Fin k → ℕ+, M' (fun r => v (keyMap r)) (fun q => v (valMap q)) = M Fin.elim0 v) ∧
      (∀ b, b < dstB ∨ dstB + dlWidth valAr ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro M'
  have hM'_apply : ∀ v : Fin k → ℕ+,
      M' (fun r => v (keyMap r)) (fun q => v (valMap q)) = M Fin.elim0 v := by
    intro v
    have hex : ∃ v' : Fin k → ℕ+,
        (fun r => v' (keyMap r)) = (fun r => v (keyMap r)) ∧
        (fun q => v' (valMap q)) = (fun q => v (valMap q)) := ⟨v, rfl, rfl⟩
    simp only [M', hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    congr 1
    exact hcover _ _ (fun r => congrFun hspec.1 r) (fun q => congrFun hspec.2 q)
  rcases dlHeadProg_exec ops (keyRegs := Fin.elim0) (fun j => j.elim0) hsrc (k := Fin.elim0)
      (fun j => j.elim0) (dst := 0) (s0 := 1 + k) with ⟨σ₁, hex₁, hhead₁, _, hnm₁, hkm₁, _, _⟩
  let L := hsrc.buckets Fin.elim0
  let Mpref : List ℕ → (Fin keyAr → ℕ+) → (Fin valAr → ℕ+) → K := fun pref kk vv =>
    if ∃ w ∈ pref, (fun r => hsrc.valOf w (keyMap r)) = kk ∧
        (fun q => hsrc.valOf w (valMap q)) = vv then M' kk vv else 0
  let P : List ℕ → URAMState K → Prop := fun pref τ =>
    DLInv dstB keyAr valAr (Mpref pref) τ ∧
    ∀ b, b < dstB ∨ dstB + dlWidth valAr ≤ b → τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b
  have hP_reg : ∀ pref τ v, P pref τ → P pref (τ.setNReg 0 v) := fun _ _ _ h =>
    ⟨⟨(Classical.choice h.1).frame fun _ _ _ => ⟨rfl, rfl⟩⟩, h.2⟩
  have hsrc_out := dlBank_disj_symm hdisj
  have hbody : ∀ pref u suff (τ : URAMState K),
      L = pref ++ u :: suff → τ.nReg 0 = u → τ.nMem (srcB + 4) = σ.nMem (srcB + 4) → P pref τ →
      ∃ τ' t, URAMExec ops (.seq (dlReadNodeProg srcB 0 (fun j : Fin k => 1 + j.val) 0)
          (dlSetProg dstB (fun r => 1 + (keyMap r).val) (fun q => 1 + (valMap q).val)
            0 (1 + k))) τ τ' t ∧
        t ≤ k + 7 * keyAr + 8 * valAr + 36 ∧ τ'.nReg 0 = u ∧
        τ'.nMem (srcB + 4) = σ.nMem (srcB + 4) ∧ P (pref ++ [u]) τ' := by
    intro pref u suff τ hEq hreg _ ⟨hinv_p, hfr_p⟩
    have hu_mem : u ∈ L := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
    let hsrc_τ : DLRep srcB 0 k M τ := hsrc.frame fun b hb1 hb2 =>
      let h := hfr_p b (hsrc_out b hb1 hb2); ⟨h.1.symm, h.2.symm⟩
    rcases dlReadNodeProg_exec ops (valRegs := fun j : Fin k => 1 + j.val)
        (fun j₁ j₂ h => Fin.ext (by dsimp at h; omega)) (fun j => by omega)
        hsrc_τ (k := Fin.elim0) hu_mem hreg (kDst := 0) with
      ⟨τ₁, hex_r, hk_r, hv_r, hnm_r, hkm_r, hpres_r, _⟩
    change τ₁.kReg 0 = M Fin.elim0 (hsrc.valOf u) at hk_r
    have hinv_τ₁ : DLRep dstB keyAr valAr (Mpref pref) τ₁ :=
      (Classical.choice hinv_p).frame fun b _ _ => ⟨congrFun hnm_r.symm b, congrFun hkm_r.symm b⟩
    let ku : Fin keyAr → ℕ+ := fun r => hsrc.valOf u (keyMap r)
    let vu : Fin valAr → ℕ+ := fun q => hsrc.valOf u (valMap q)
    rcases dlSetProg_exec ops (s0 := 1 + k) (fun r => by have := (keyMap r).isLt; omega)
        (fun q => by have := (valMap q).isLt; omega)
        hinv_τ₁ (k := ku) (v := vu) (fun r => hv_r (keyMap r)) (fun q => hv_r (valMap q))
        (kSrc := 0) with ⟨τ₂, t₂, hex_s, ht_s, hinv_s, _, hpre_s, hfr_s⟩
    have hM_step : Function.update (Mpref pref) ku
        (Function.update (Mpref pref ku) vu (τ₁.kReg 0)) = Mpref (pref ++ [u]) := by
      funext kk vv
      by_cases hkv : kk = ku ∧ vv = vu
      · rcases hkv with ⟨rfl, rfl⟩
        rw [Function.update_self, Function.update_self, hk_r, ← hM'_apply (hsrc.valOf u)]
        have hex : ∃ w ∈ pref ++ [u], (fun r => hsrc.valOf w (keyMap r)) = ku ∧
            (fun q => hsrc.valOf w (valMap q)) = vu := ⟨u, by simp, rfl, rfl⟩
        simp only [Mpref, hex, ↓reduceIte]
        rfl
      · have hupd : Function.update (Mpref pref) ku
            (Function.update (Mpref pref ku) vu (τ₁.kReg 0)) kk vv = Mpref pref kk vv := by
          by_cases hk : kk = ku
          · subst hk
            have hv : vv ≠ vu := fun h => hkv ⟨rfl, h⟩
            rw [Function.update_self, Function.update_of_ne hv]
          · rw [Function.update_of_ne hk]
        rw [hupd]
        have hiff : (∃ w ∈ pref ++ [u], (fun r => hsrc.valOf w (keyMap r)) = kk ∧
              (fun q => hsrc.valOf w (valMap q)) = vv) ↔
            (∃ w ∈ pref, (fun r => hsrc.valOf w (keyMap r)) = kk ∧
              (fun q => hsrc.valOf w (valMap q)) = vv) := by
          constructor
          · rintro ⟨w, hw, hwk, hwv⟩
            rcases List.mem_append.mp hw with hwp | hwu
            · exact ⟨w, hwp, hwk, hwv⟩
            · simp only [List.mem_singleton] at hwu; subst hwu
              exact absurd ⟨hwk.symm, hwv.symm⟩ hkv
          · rintro ⟨w, hw, hwk, hwv⟩; exact ⟨w, List.mem_append_left _ hw, hwk, hwv⟩
        simp only [Mpref, hiff]
    rw [hM_step] at hinv_s
    have hfr_τ₂ : ∀ b, b < dstB ∨ dstB + dlWidth valAr ≤ b →
        τ₂.nMem b = σ.nMem b ∧ τ₂.kMem b = σ.kMem b := fun b hb => by
      rcases hfr_s b hb with ⟨hn, hk⟩
      exact ⟨hn.trans ((congrFun hnm_r b).trans (hfr_p b hb).1),
        hk.trans ((congrFun hkm_r b).trans (hfr_p b hb).2)⟩
    have h4_out := hsrc_out (srcB + 4) (by omega) (by simp only [dlWidth_eq]; omega)
    refine ⟨τ₂, (k + 1) + t₂, .seq hex_r hex_s, by omega,
      (hpre_s 0 (by omega)).trans ((hpres_r 0 (fun j => by omega)).trans hreg),
      (hfr_τ₂ _ h4_out).1, hinv_s, hfr_τ₂⟩
  have hP₀ : P [] σ₁ := by
    refine ⟨?_, fun b _ => ⟨congrFun hnm₁ b, congrFun hkm₁ b⟩⟩
    have : Mpref [] = fun _ _ => 0 := by funext _ _; simp [Mpref]
    rw [this]; exact ⟨hdst.frame fun b _ _ => ⟨congrFun hnm₁.symm b, congrFun hkm₁.symm b⟩⟩
  rcases dlForEachLoop_exec ops (hsrc.linked Fin.elim0) P hP_reg hbody
      hhead₁ (congrFun hnm₁ (srcB + 4)) hP₀ with ⟨σ', t_loop, hex_loop, ht_loop, hinv', hfr'⟩
  have hM_eq : Mpref L = M' := by
    funext kk vv
    by_cases hM0 : M' kk vv = 0
    · simp only [Mpref, hM0, ite_self]
    · have hex_v : ∃ v : Fin k → ℕ+,
          (fun r => v (keyMap r)) = kk ∧ (fun q => v (valMap q)) = vv := by
        by_contra hneg; exact hM0 (by simp [M', hneg])
      rcases hex_v with ⟨v, rfl, rfl⟩
      rw [hM'_apply v] at hM0
      rcases hsrc.lookup_nonzero Fin.elim0 v hM0 with ⟨w, hw, rfl, _⟩
      have hex_w : ∃ w' ∈ L,
          (fun r => hsrc.valOf w' (keyMap r)) = (fun r => hsrc.valOf w (keyMap r)) ∧
          (fun q => hsrc.valOf w' (valMap q)) = (fun q => hsrc.valOf w (valMap q)) :=
        ⟨w, hw, rfl, rfl⟩
      simp only [Mpref, hex_w, ↓reduceIte]
  rw [hM_eq] at hinv'
  refine ⟨σ', (7 * 0 + 2) + t_loop, .seq hex₁ hex_loop, by linarith, hinv', hM'_apply, hfr'⟩

end

end Papers.arxiv_2310_04118
