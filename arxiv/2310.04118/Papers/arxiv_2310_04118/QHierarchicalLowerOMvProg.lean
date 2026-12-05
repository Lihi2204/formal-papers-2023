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

public import Papers.arxiv_2310_04118.QHierarchicalLowerOMv

/-!
# OMv `URAM` Preprocessing and Vector-Update Gadgets

Implements and verifies the `URAM` subprograms used in the OMv reduction for non-q-hierarchical
CQs:
- `omvWriteTupProg` and `omvWriteTupProg_exec`: write a single tuple `mkPairTup x y args vx vy`
  into a shifted sparse relation bank;
- `omvFillRelProg` and `omvFillRelProg_exec`: populate one relation bank from `M` in `nMem 1`;
- `omvBuildDbProg` and `omvBuildDbProg_exec`: populate the full shifted sparse encoding of
  `omvDb Q x y skipRels M` with `n` stored in `nMem 0 0` and `nReg sh`;
- `omvUpdOneProg` and `omvUpdOneProg_exec`: apply one shifted insert/delete update to `A`;
- `omvUpdVecProg` and `omvUpdVecProg_exec`: apply all vector updates for `v` stored in `nMem 2`.
-/

namespace Papers.arxiv_2310_04118

public section

section OMvProg

variable {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Helper: execute a concatenation of statement lists. -/
public lemma seqList_append_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    {l₁ l₂ : List URAMStmt} {σ σ₁ σ₂ : URAMState K} {t₁ t₂ : ℕ}
    (h₁ : URAMExec ops (URAMStmt.seqList l₁) σ σ₁ t₁)
    (h₂ : URAMExec ops (URAMStmt.seqList l₂) σ₁ σ₂ t₂) :
    URAMExec ops (URAMStmt.seqList (l₁ ++ l₂)) σ σ₂ (t₁ + t₂) := by
  induction l₁ generalizing σ t₁ with
  | nil =>
    cases h₁
    simpa  using h₂
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil =>
        cases h₂
        simpa  using h₁
      | cons b bs =>
        simpa  using URAMExec.seq h₁ h₂
    | cons b bs =>
      match h₁ with
      | .seq (t₁ := ta) (t₂ := tb) ha hb =>
        have hrec := ih hb
        have htot := URAMExec.seq ha hrec
        have hadd : ta + (tb + t₂) = (ta + tb) + t₂ := (Nat.add_assoc ta tb t₂).symm
        simpa [hadd] using htot

/-- Write tuple `mkPairTup x y args (nReg 5) (nReg 6)` at index `nReg 4` into bank `bank`
(using scratch `nReg 7, 8` and `kReg 0`). -/
@[expose] public def omvWriteTupProg (bank ar : ℕ) (args : Fin ar → Var) (x y : Var) : URAMStmt :=
  URAMStmt.seqList (
    [.instr (.nConst 7 ar), .instr (.nBin .mul 7 4 7)] ++
    ((List.finRange ar).map fun j =>
      URAMStmt.seqList [
        if args j = x then .instr (.nStore bank 7 5)
        else if args j = y then .instr (.nStore bank 7 6)
        else .seq (.instr (.nConst 8 1)) (.instr (.nStore bank 7 8)),
        .instr (.nConst 8 1),
        .instr (.nBin .add 7 7 8)
      ]) ++
    [.instr (.kOne 0), .instr (.kStore bank 4 0)]
  )

public theorem omvWriteTupProg_valid (bank ar : ℕ) (args : Fin ar → Var) (x y : Var) :
    (omvWriteTupProg bank ar args x y).Valid (URAMOps.standard BoolSemiring) := by
  refine URAMStmt.seqList_valid _ fun s hs => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs
  rcases hs with ((rfl | rfl) | ⟨j, _, rfl⟩) | (rfl | rfl)
  · trivial
  · trivial
  · refine URAMStmt.seqList_valid _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · split_ifs <;> repeat constructor
    · trivial
    · trivial
  · trivial
  · trivial

public theorem omvWriteTupProg_exec (bank ar : ℕ) (args : Fin ar → Var) (x y : Var)
    (σ : URAMState BoolSemiring) (cnt : ℕ) (vx vy : ℕ+)
    (h4 : σ.nReg 4 = cnt) (h5 : σ.nReg 5 = vx.val) (h6 : σ.nReg 6 = vy.val) :
    ∃ σ' t, URAMExec (URAMOps.standard BoolSemiring) (omvWriteTupProg bank ar args x y) σ σ' t ∧
      t ≤ 4 * ar + 6 ∧
      (∀ r, r ≠ 7 → r ≠ 8 → σ'.nReg r = σ.nReg r) ∧
      (∀ r, r ≠ 0 → σ'.kReg r = σ.kReg r) ∧
      (∀ b, b ≠ bank → σ'.nMem b = σ.nMem b) ∧
      (∀ b, b ≠ bank → σ'.kMem b = σ.kMem b) ∧
      (∀ a, a < cnt * ar → σ'.nMem bank a = σ.nMem bank a) ∧
      (∀ j : Fin ar, σ'.nMem bank (cnt * ar + j.val) = (mkPairTup x y args vx vy j).val) ∧
      (∀ a, a ≠ cnt → σ'.kMem bank a = σ.kMem bank a) ∧
      σ'.kMem bank cnt = 1 := by
  let ops := URAMOps.standard BoolSemiring
  let s1 := (URAMInstr.nConst 7 ar).step ops σ
  let s2 := (URAMInstr.nBin .mul 7 4 7).step ops s1
  have hex_pre : URAMExec ops (URAMStmt.seqList [.instr (.nConst 7 ar), .instr (.nBin .mul 7 4 7)])
      σ s2 2 := .seq (.instr _ _) (.instr _ _)
  have hs2_7 : s2.nReg 7 = cnt * ar := by
    simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h4]
  have hs2_reg : ∀ r, r ≠ 7 → s2.nReg r = σ.nReg r := fun r hr => by
    simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hr]
  let mkStep : Fin ar → URAMStmt := fun j =>
    URAMStmt.seqList [
      if args j = x then .instr (.nStore bank 7 5)
      else if args j = y then .instr (.nStore bank 7 6)
      else .seq (.instr (.nConst 8 1)) (.instr (.nStore bank 7 8)),
      .instr (.nConst 8 1),
      .instr (.nBin .add 7 7 8)]
  have hloop : ∀ (k : ℕ) (hk : k ≤ ar) (u : URAMState BoolSemiring),
      u.nReg 5 = vx.val → u.nReg 6 = vy.val → u.nReg 7 = cnt * ar + k →
      ∃ u' t, URAMExec ops (URAMStmt.seqList (((List.finRange ar).drop k).map mkStep)) u u' t ∧
        t ≤ 4 * (ar - k) ∧
        (∀ r, r ≠ 7 → r ≠ 8 → u'.nReg r = u.nReg r) ∧
        u'.kReg = u.kReg ∧ u'.kMem = u.kMem ∧
        (∀ b, b ≠ bank → u'.nMem b = u.nMem b) ∧
        (∀ a, a < cnt * ar + k → u'.nMem bank a = u.nMem bank a) ∧
        (∀ j : Fin ar, k ≤ j.val →
          u'.nMem bank (cnt * ar + j.val) = (mkPairTup x y args vx vy j).val) := by
    intro k hk
    induction hrem : ar - k generalizing k with
    | zero =>
      intro u _ _ _
      have hdrop : (List.finRange ar).drop k = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]; omega
      rw [hdrop, List.map_nil]
      exact ⟨u, 0, .skip u, by omega, fun _ _ _ => rfl, rfl, rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun j hj => by omega⟩
    | succ rem ih =>
      intro u hu5 hu6 hu7
      have hklt : k < ar := by omega
      let jk : Fin ar := ⟨k, hklt⟩
      have hdrop : (List.finRange ar).drop k = jk :: (List.finRange ar).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hklt])]; simp [jk]
      have h1step : ∃ u₁ t₁, URAMExec ops (mkStep jk) u u₁ t₁ ∧ t₁ ≤ 4 ∧
          (∀ r, r ≠ 7 → r ≠ 8 → u₁.nReg r = u.nReg r) ∧
          u₁.nReg 7 = cnt * ar + (k + 1) ∧
          u₁.kReg = u.kReg ∧ u₁.kMem = u.kMem ∧
          (∀ b, b ≠ bank → u₁.nMem b = u.nMem b) ∧
          (∀ a, a ≠ cnt * ar + k → u₁.nMem bank a = u.nMem bank a) ∧
          u₁.nMem bank (cnt * ar + k) = (mkPairTup x y args vx vy jk).val := by
        have hst : ∃ u0 t0, URAMExec ops
            (if args jk = x then .instr (.nStore bank 7 5)
             else if args jk = y then .instr (.nStore bank 7 6)
             else .seq (.instr (.nConst 8 1)) (.instr (.nStore bank 7 8))) u u0 t0 ∧
            t0 ≤ 2 ∧ (∀ r, r ≠ 8 → u0.nReg r = u.nReg r) ∧
            u0.kReg = u.kReg ∧ u0.kMem = u.kMem ∧
            (∀ b, b ≠ bank → u0.nMem b = u.nMem b) ∧
            (∀ a, a ≠ cnt * ar + k → u0.nMem bank a = u.nMem bank a) ∧
            u0.nMem bank (cnt * ar + k) = (mkPairTup x y args vx vy jk).val := by
          by_cases hx : args jk = x
          · simp only [hx, ↓reduceIte]
            let u0 := (URAMInstr.nStore bank 7 5).step ops u
            refine ⟨u0, 1, .instr _ _, by omega, fun _ _ => rfl, rfl, rfl,
              fun b hb => by simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq,
                Function.update_of_ne hb],
              fun a ha => by
                simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq, hu7, Function.update_of_ne ha],
              by simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq, hu7, hu5, mkPairTup_eq,
                valPair_eq,
                hx]⟩
          · by_cases hy : args jk = y
            · simp only [hx, ↓reduceIte]
              simp only [hy, ↓reduceIte]
              let u0 := (URAMInstr.nStore bank 7 6).step ops u
              refine ⟨u0, 1, .instr _ _, by omega, fun _ _ => rfl, rfl, rfl,
                fun b hb => by
                  simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_of_ne hb],
                fun a ha => by
                  simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq, hu7, Function.update_of_ne ha],
                by
                  have hvp : mkPairTup x y args vx vy jk = vy := by
                    simp only [mkPairTup_eq, valPair_eq]
                    rw [ite_eq_right hx, ite_eq_left hy]
                  simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq, hu7, hu6, hvp]⟩
            · simp only [hx, hy, ↓reduceIte]
              let u0a := (URAMInstr.nConst 8 1).step ops u
              let u0 := (URAMInstr.nStore bank 7 8).step ops u0a
              have hu0a7 : u0a.nReg 7 = cnt * ar + k := by
                simp [u0a, URAMInstr.step_eq, URAMState.setNReg_eq, hu7]
              have hu0a8 : u0a.nReg 8 = 1 := by simp [u0a, URAMInstr.step_eq, URAMState.setNReg_eq]
              refine ⟨u0, 2, .seq (.instr _ _) (.instr _ _), le_rfl,
                fun r hr => by
                  change (Function.update u.nReg 8 1) r = u.nReg r
                  exact Function.update_of_ne hr _ _,
                rfl, rfl,
                fun b hb => by
                  change (Function.update u.nMem bank _) b = u.nMem b
                  exact Function.update_of_ne hb _ _,
                fun a ha => by
                  simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq, hu0a7,
                    Function.update_of_ne ha]
                  rfl,
                by
                  have hvp : mkPairTup x y args vx vy jk = 1 := by
                    simp only [mkPairTup_eq, valPair_eq]
                    rw [ite_eq_right hx, ite_eq_right hy]
                  simp [u0, URAMInstr.step_eq, URAMState.setNMem_eq, hu0a7, hu0a8, hvp]⟩
        rcases hst with ⟨u0, t0, hex0, ht0, hr0, hkr0, hkm0, hnb0, hna0, hat0⟩
        let u0b := (URAMInstr.nConst 8 1).step ops u0
        let u1 := (URAMInstr.nBin .add 7 7 8).step ops u0b
        refine ⟨u1, t0 + (1 + 1), .seq hex0 (.seq (.instr _ _) (.instr _ _)), by omega,
          fun r h7 h8 => by
            simp [u1, u0b, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne h7, Function.update_of_ne h8, hr0 r h8],
          by simp [u1, u0b, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
              hr0 7 (by omega), hu7, Nat.add_assoc],
          hkr0, hkm0, hnb0, hna0, hat0⟩
      rcases h1step with ⟨u₁, t₁, hex₁, ht₁, hr₁, hu1_7, hkr₁, hkm₁, hnb₁, hna₁, hat₁⟩
      rcases ih (k + 1) (by omega) (by omega) u₁
          ((hr₁ 5 (by omega) (by omega)).trans hu5)
          ((hr₁ 6 (by omega) (by omega)).trans hu6) hu1_7 with
        ⟨u₂, t₂, hex₂, ht₂, hr₂, hkr₂, hkm₂, hnb₂, hna₂, hdone₂⟩
      rw [hdrop, List.map_cons]
      have hseq : URAMExec ops
          (URAMStmt.seqList (mkStep jk :: ((List.finRange ar).drop (k + 1)).map mkStep))
          u u₂ (t₁ + t₂) := by
        cases htail : ((List.finRange ar).drop (k + 1)).map mkStep with
        | nil =>
          rw [htail] at hex₂; cases hex₂; simpa  using hex₁
        | cons b bs =>
          rw [htail] at hex₂; simpa  using URAMExec.seq hex₁ hex₂
      refine ⟨u₂, t₁ + t₂, hseq, by omega,
        fun r h7 h8 => (hr₂ r h7 h8).trans (hr₁ r h7 h8), hkr₂.trans hkr₁, hkm₂.trans hkm₁,
        fun b hb => (hnb₂ b hb).trans (hnb₁ b hb),
        fun a ha => (hna₂ a (by omega)).trans (hna₁ a (by omega)), fun j hj => ?_⟩
      by_cases hjk : j.val = k
      · have hjeq : j = jk := Fin.ext hjk
        subst hjeq
        exact (hna₂ (cnt * ar + k) (by omega)).trans hat₁
      · exact hdone₂ j (by omega)
  rcases hloop 0 (Nat.zero_le ar) s2
      ((hs2_reg 5 (by omega)).trans h5) ((hs2_reg 6 (by omega)).trans h6)
      (by simpa using hs2_7) with
    ⟨s3, t_l, hex_l, htl, hr3, hkr3, hkm3, hnb3, hna3, hdone3⟩
  let s4 := (URAMInstr.kOne 0).step ops s3
  let s5 := (URAMInstr.kStore bank 4 0).step ops s4
  have hex_post : URAMExec ops (URAMStmt.seqList [.instr (.kOne 0), .instr (.kStore bank 4 0)])
      s3 s5 2 := .seq (.instr _ _) (.instr _ _)
  have hfull : URAMExec ops (omvWriteTupProg bank ar args x y) σ s5 ((2 + t_l) + 2) :=
    seqList_append_exec (seqList_append_exec hex_pre (by simpa only [List.drop_zero] using hex_l))
      hex_post
  have hs4_4 : s4.nReg 4 = cnt :=
    (hr3 4 (by omega) (by omega)).trans ((hs2_reg 4 (by omega)).trans h4)
  refine ⟨s5, _, hfull, by omega,
    fun r h7 h8 => (hr3 r h7 h8).trans (hs2_reg r h7),
    fun r hr0 => by
      change (Function.update s3.kReg 0 1) r = σ.kReg r
      rw [Function.update_of_ne hr0, hkr3]; rfl,
    hnb3,
    fun b hb => by
      change (Function.update s4.kMem bank _) b = σ.kMem b
      rw [Function.update_of_ne hb]; exact congrFun hkm3 b,
    fun a ha => hna3 a (by omega),
    fun j => hdone3 j (Nat.zero_le _),
    fun a ha => by
      simp only [s5, URAMInstr.step_eq, URAMState.setKMem_eq, Function.update_self, hs4_4]
      rw [Function.update_of_ne ha]; exact congrFun (congrFun hkm3 bank) a,
    by
      simp only [s5, URAMInstr.step_eq, URAMState.setKMem_eq, Function.update_self, hs4_4]
      simp [s4, URAMInstr.step_eq, URAMState.setKReg_eq]⟩

/-- Fill a single relation `r = L.rels[ri]` into shifted sparse banks (`2 + shiftB` and
`10 + ri + shiftB`) from `nReg 0 = n > 0` and matrix `M` in `nMem 1`. -/
@[expose] public def omvFillRelProg (L : VocLayout Voc) (Q : CQ arity C Voc) (x y : Var)
    (skipRels : List R) (shiftB : ℕ) (ri : Fin L.rels.length) : URAMStmt :=
  let r := L.rels[ri]
  let bank := 10 + ri.val + shiftB
  let lenBank := 2 + shiftB
  if r ∈ skipRels then .skip
  else match findRelArgs Q r with
    | none => .skip
    | some args =>
      let hasX := (List.finRange (arity r)).any fun j => decide (args j = x)
      let hasY := (List.finRange (arity r)).any fun j => decide (args j = y)
      if hasX ∧ hasY then
        let innerBody := URAMStmt.seqList [
          .instr (.nBin .mul 9 1 0), .instr (.nBin .add 9 9 2), .instr (.nLoad 9 1 9),
          .ifnz 9
            (URAMStmt.seqList [
              .instr (.nConst 8 1), .instr (.nBin .add 5 1 8), .instr (.nBin .add 6 2 8),
              omvWriteTupProg bank (arity r) args x y,
              .instr (.nConst 8 1), .instr (.nBin .add 4 4 8)])
            .skip,
          .instr (.nConst 8 1), .instr (.nBin .add 2 2 8), .instr (.nBin .lt 3 2 0)]
        let outerBody := URAMStmt.seqList [
          .instr (.nConst 2 0), .instr (.nBin .lt 3 2 0), .whileNz 3 innerBody,
          .instr (.nConst 8 1), .instr (.nBin .add 1 1 8), .instr (.nBin .lt 10 1 0)]
        URAMStmt.seqList [
          .instr (.nConst 4 0), .instr (.nConst 1 0), .instr (.nBin .lt 10 1 0),
          .whileNz 10 outerBody,
          .instr (.nConst 8 ri.val), .instr (.nStore lenBank 8 4)]
      else if hasX then
        let body := URAMStmt.seqList [
          .instr (.nConst 8 1), .instr (.nBin .add 5 4 8), .instr (.nConst 6 1),
          omvWriteTupProg bank (arity r) args x y,
          .instr (.nConst 8 1), .instr (.nBin .add 4 4 8), .instr (.nBin .lt 3 4 0)]
        URAMStmt.seqList [
          .instr (.nConst 4 0), .instr (.nBin .lt 3 4 0), .whileNz 3 body,
          .instr (.nConst 8 ri.val), .instr (.nStore lenBank 8 4)]
      else if hasY then
        let body := URAMStmt.seqList [
          .instr (.nConst 8 1), .instr (.nConst 5 1), .instr (.nBin .add 6 4 8),
          omvWriteTupProg bank (arity r) args x y,
          .instr (.nConst 8 1), .instr (.nBin .add 4 4 8), .instr (.nBin .lt 3 4 0)]
        URAMStmt.seqList [
          .instr (.nConst 4 0), .instr (.nBin .lt 3 4 0), .whileNz 3 body,
          .instr (.nConst 8 ri.val), .instr (.nStore lenBank 8 4)]
      else
        URAMStmt.seqList [
          .instr (.nConst 4 0), .instr (.nConst 5 1), .instr (.nConst 6 1),
          omvWriteTupProg bank (arity r) args x y,
          .instr (.nConst 4 1), .instr (.nConst 8 ri.val), .instr (.nStore lenBank 8 4)]

public theorem omvFillRelProg_valid (L : VocLayout Voc) (Q : CQ arity C Voc) (x y : Var)
    (skipRels : List R) (shiftB : ℕ) (ri : Fin L.rels.length) :
    (omvFillRelProg L Q x y skipRels shiftB ri).Valid (URAMOps.standard BoolSemiring) := by
  dsimp only [omvFillRelProg]
  split_ifs
  · trivial
  · cases findRelArgs Q L.rels[ri] with
    | none => trivial
    | some args =>
      dsimp only
      split_ifs <;>
        repeat (first | exact omvWriteTupProg_valid _ _ _ _ _ | trivial | constructor)

/-- Helper: preserve bank-prefix entries when appending one tuple at `acc.length`. -/
private lemma bank_entries_append {ar : ℕ} (bank : ℕ) (u₁ u₂ : URAMState BoolSemiring)
    (acc : List (Fin ar → ℕ+)) (t_new : Fin ar → ℕ+)
    (hpre : ∀ idx : Fin acc.length,
      u₁.kMem bank idx.val = 1 ∧
      ∀ j : Fin ar, u₁.nMem bank (idx.val * ar + j.val) = (acc[idx] j).val)
    (hpres_n : ∀ a < acc.length * ar, u₂.nMem bank a = u₁.nMem bank a)
    (hnew_n : ∀ j : Fin ar, u₂.nMem bank (acc.length * ar + j.val) = (t_new j).val)
    (hpres_k : ∀ a ≠ acc.length, u₂.kMem bank a = u₁.kMem bank a)
    (hnew_k : u₂.kMem bank acc.length = 1) :
    ∀ idx : Fin (acc ++ [t_new]).length,
      u₂.kMem bank idx.val = 1 ∧
      ∀ j : Fin ar, u₂.nMem bank (idx.val * ar + j.val) = ((acc ++ [t_new])[idx] j).val := by
  intro idx
  have hlen : (acc ++ [t_new]).length = acc.length + 1 := by simp
  by_cases hlt : idx.val < acc.length
  · have hget : (acc ++ [t_new])[idx] = acc[idx.val]'hlt := List.getElem_append_left hlt
    refine ⟨(hpres_k idx.val (by omega)).trans (hpre ⟨idx.val, hlt⟩).1, fun j => ?_⟩
    have hmul : idx.val * ar + j.val < acc.length * ar := by
      have h1 : (idx.val + 1) * ar ≤ acc.length * ar := Nat.mul_le_mul_right ar hlt
      have h2 : (idx.val + 1) * ar = idx.val * ar + ar := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hpres_n _ hmul, hget]
    exact (hpre ⟨idx.val, hlt⟩).2 j
  · have heq : idx.val = acc.length := by omega
    have hget : (acc ++ [t_new])[idx] = t_new := by
      change (acc ++ [t_new])[idx.val]'idx.isLt = t_new
      rw [List.getElem_append_right (by omega)]
      simp [heq]
    refine ⟨by rw [heq]; exact hnew_k, fun j => ?_⟩
    rw [hget, heq]
    exact hnew_n j

/-- Helper: execution of the 1D fill loop (`hasX ∧ ¬ hasY` or `¬ hasX ∧ hasY`). -/
private theorem omvFill1D_exec (bank lenBank riVal ar : ℕ) (args : Fin ar → Var) (x y : Var)
    (isX : Bool) (hdisj : bank ≠ lenBank) {n : ℕ} (_hn : 0 < n) (σ : URAMState BoolSemiring)
    (h0 : σ.nReg 0 = n) :
    let body := URAMStmt.seqList [
      .instr (.nConst 8 1),
      if isX then .instr (.nBin .add 5 4 8) else .instr (.nConst 5 1),
      if isX then .instr (.nConst 6 1) else .instr (.nBin .add 6 4 8),
      omvWriteTupProg bank ar args x y,
      .instr (.nConst 8 1), .instr (.nBin .add 4 4 8), .instr (.nBin .lt 3 4 0)]
    let prog := URAMStmt.seqList [
      .instr (.nConst 4 0), .instr (.nBin .lt 3 4 0), .whileNz 3 body,
      .instr (.nConst 8 riVal), .instr (.nStore lenBank 8 4)]
    let mkT : Fin n → (Fin ar → ℕ+) := fun i =>
      if isX then mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ 1
      else mkPairTup x y args 1 ⟨i.val + 1, Nat.succ_pos _⟩
    let ts := (List.finRange n).map mkT
    ∃ σ' t, URAMExec (URAMOps.standard BoolSemiring) prog σ σ' t ∧
      t ≤ (4 * ar + 15) * n + 6 ∧
      σ'.nReg 0 = n ∧
      (∀ reg ≥ 11, σ'.nReg reg = σ.nReg reg) ∧
      (∀ reg ≥ 1, σ'.kReg reg = σ.kReg reg) ∧
      (∀ b, b ≠ bank → b ≠ lenBank → σ'.nMem b = σ.nMem b) ∧
      (∀ a, a ≠ riVal → σ'.nMem lenBank a = σ.nMem lenBank a) ∧
      (∀ b, b ≠ bank → σ'.kMem b = σ.kMem b) ∧
      σ'.nMem lenBank riVal = ts.length ∧
      ∀ idx : Fin ts.length,
        σ'.kMem bank idx.val = 1 ∧
        ∀ j : Fin ar, σ'.nMem bank (idx.val * ar + j.val) = (ts[idx] j).val := by
  intro body prog mkT ts
  let ops := URAMOps.standard BoolSemiring
  have hloop : ∀ (rem : ℕ) (c : ℕ) (u : URAMState BoolSemiring) (hcn : c + rem = n),
      u.nReg 0 = n → u.nReg 4 = c → u.nReg 3 = (if c < n then 1 else 0) →
      (∀ idx : Fin c, u.kMem bank idx.val = 1 ∧
        ∀ j : Fin ar, u.nMem bank (idx.val * ar + j.val) =
          (mkT ⟨idx.val, by have := idx.isLt; omega⟩ j).val) →
      ∃ u' t, URAMExec ops (.whileNz 3 body) u u' t ∧
        t ≤ (4 * ar + 15) * rem + 1 ∧
        u'.nReg 0 = n ∧ u'.nReg 4 = n ∧
        (∀ reg ≥ 11, u'.nReg reg = u.nReg reg) ∧
        (∀ reg ≥ 1, u'.kReg reg = u.kReg reg) ∧
        (∀ b, b ≠ bank → u'.nMem b = u.nMem b) ∧
        (∀ b, b ≠ bank → u'.kMem b = u.kMem b) ∧
        ∀ idx : Fin n, u'.kMem bank idx.val = 1 ∧
          ∀ j : Fin ar, u'.nMem bank (idx.val * ar + j.val) = (mkT idx j).val := by
    intro rem
    induction rem with
    | zero =>
      intro c u hcn hu0 hu4 hu3 hpre
      have hc_eq : c = n := by omega
      have h3z : u.nReg 3 = 0 := by rw [hu3]; simp [show ¬ c < n by omega]
      refine ⟨u, 1, .while_false h3z, by omega, hu0, hc_eq ▸ hu4,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun idx => ?_⟩
      have hlt : idx.val < c := by have := idx.isLt; omega
      simpa [hc_eq] using hpre ⟨idx.val, hlt⟩
    | succ rem ih =>
      intro c u hcn hu0 hu4 hu3 hpre
      have hclt : c < n := by omega
      have h3nz : u.nReg 3 ≠ 0 := by rw [hu3, ite_eq_left hclt]; exact one_ne_zero
      let u1 := (URAMInstr.nConst 8 1).step ops u
      let u2 := (if isX then URAMInstr.nBin .add 5 4 8 else URAMInstr.nConst 5 1).step ops u1
      let u3 := (if isX then URAMInstr.nConst 6 1 else URAMInstr.nBin .add 6 4 8).step ops u2
      have hex123 : URAMExec ops (URAMStmt.seqList [
          .instr (.nConst 8 1),
          if isX then .instr (.nBin .add 5 4 8) else .instr (.nConst 5 1),
          if isX then .instr (.nConst 6 1) else .instr (.nBin .add 6 4 8)]) u u3 3 := by
        cases isX <;> exact .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      have hu3_4 : u3.nReg 4 = c := by
        cases isX <;> simp [u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, hu4]
      let vx : ℕ+ := if isX then ⟨c + 1, Nat.succ_pos _⟩ else 1
      let vy : ℕ+ := if isX then 1 else ⟨c + 1, Nat.succ_pos _⟩
      have hu3_5 : u3.nReg 5 = vx.val := by
        cases isX <;> simp [u3, u2, u1, vx, URAMInstr.step_eq, URAMState.setNReg_eq,
          NBinOp.eval_eq, hu4]
      have hu3_6 : u3.nReg 6 = vy.val := by
        cases isX <;> simp [u3, u2, u1, vy, URAMInstr.step_eq, URAMState.setNReg_eq,
          NBinOp.eval_eq, hu4]
      have hu3_reg : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 8 → u3.nReg r = u.nReg r := fun r h5 h6 h8 => by
        cases isX <;> simp [u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne h5, Function.update_of_ne h6, Function.update_of_ne h8]
      have hu3_kr : u3.kReg = u.kReg := by cases isX <;> rfl
      have hu3_nm : u3.nMem = u.nMem := by cases isX <;> rfl
      have hu3_km : u3.kMem = u.kMem := by cases isX <;> rfl
      rcases omvWriteTupProg_exec bank ar args x y u3 c vx vy hu3_4 hu3_5 hu3_6 with
        ⟨u4, tw, hexw, htw, hrw, hkrw, hnbw, hkbw, hnprew, hneww, hkprew, hknew⟩
      let u5 := (URAMInstr.nConst 8 1).step ops u4
      let u6 := (URAMInstr.nBin .add 4 4 8).step ops u5
      let u7 := (URAMInstr.nBin .lt 3 4 0).step ops u6
      have hex_tail : URAMExec ops (URAMStmt.seqList [
          omvWriteTupProg bank ar args x y,
          .instr (.nConst 8 1), .instr (.nBin .add 4 4 8), .instr (.nBin .lt 3 4 0)])
          u3 u7 (tw + (1 + (1 + 1))) :=
        .seq hexw (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
      have hbody : URAMExec ops body u u7 (3 + (tw + (1 + (1 + 1)))) :=
        seqList_append_exec hex123 hex_tail
      have hu7_0 : u7.nReg 0 = n := by
        simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, hrw 0 (by omega) (by omega),
          hu3_reg 0 (by omega) (by omega) (by omega), hu0]
      have hu7_4 : u7.nReg 4 = c + 1 := by
        simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          hrw 4 (by omega) (by omega), hu3_4]
      have hu7_3 : u7.nReg 3 = if c + 1 < n then 1 else 0 := by
        simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          hrw 0 (by omega) (by omega), hrw 4 (by omega) (by omega),
          hu3_reg 0 (by omega) (by omega) (by omega), hu0, hu3_4]
      have hu7_pre : ∀ idx : Fin (c + 1), u7.kMem bank idx.val = 1 ∧
          ∀ j : Fin ar, u7.nMem bank (idx.val * ar + j.val) =
            (mkT ⟨idx.val, by have := idx.isLt; omega⟩ j).val := by
        intro idx
        by_cases hlt : idx.val < c
        · refine ⟨(hkprew idx.val (by omega)).trans (hu3_km ▸ (hpre ⟨idx.val, hlt⟩).1), fun j => ?_⟩
          have hmul : idx.val * ar + j.val < c * ar := by
            have h1 : (idx.val + 1) * ar ≤ c * ar := Nat.mul_le_mul_right ar hlt
            have h2 : (idx.val + 1) * ar = idx.val * ar + ar := by rw [Nat.add_mul, Nat.one_mul]
            omega
          exact (hnprew _ hmul).trans (hu3_nm ▸ (hpre ⟨idx.val, hlt⟩).2 j)
        · have heq : idx.val = c := by omega
          refine ⟨by rw [heq]; exact hknew, fun j => ?_⟩
          have hmk : mkPairTup x y args vx vy j = mkT ⟨c, hclt⟩ j := by
            cases isX <;> rfl
          have hfin : (⟨idx.val, by have := idx.isLt; omega⟩ : Fin n) = ⟨c, hclt⟩ := Fin.ext heq
          rw [hfin, heq]
          exact (hneww j).trans (congrArg PNat.val hmk)
      rcases ih (c + 1) u7 (by omega) hu7_0 hu7_4 hu7_3 hu7_pre with
        ⟨u', t', hex', ht', hu'0, hu'4, hr', hkr', hnb', hkb', hdone'⟩
      have hmul : (4 * ar + 15) * (rem + 1) = (4 * ar + 15) * rem + (4 * ar + 15) :=
        Nat.mul_succ _ _
      refine ⟨u', (3 + (tw + (1 + (1 + 1)))) + t' + 1, .while_true h3nz hbody hex',
        by rw [hmul]; omega, hu'0, hu'4,
        fun reg hreg => (hr' reg hreg).trans (by
          simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (by omega : reg ≠ 3),
            Function.update_of_ne (by omega : reg ≠ 4),
            Function.update_of_ne (by omega : reg ≠ 8),
            hrw reg (by omega) (by omega), hu3_reg reg (by omega) (by omega) (by omega)]),
        fun reg hreg => (hkr' reg hreg).trans ((hkrw reg (by omega)).trans (congrFun hu3_kr reg)),
        fun b hb => (hnb' b hb).trans ((hnbw b hb).trans (congrFun hu3_nm b)),
        fun b hb => (hkb' b hb).trans ((hkbw b hb).trans (congrFun hu3_km b)), hdone'⟩
  let s1 := (URAMInstr.nConst 4 0).step ops σ
  let s2 := (URAMInstr.nBin .lt 3 4 0).step ops s1
  have hs2_0 : s2.nReg 0 = n := by simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h0]
  have hs2_4 : s2.nReg 4 = 0 := by simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
  have hs2_3 : s2.nReg 3 = if 0 < n then 1 else 0 := by
    simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h0]
  rcases hloop n 0 s2 (Nat.zero_add n) hs2_0 hs2_4 hs2_3 (fun idx => nomatch idx) with
    ⟨s3, tl, hexl, htl, hs3_0, hs3_4, hr3, hkr3, hnb3, hkb3, hdone3⟩
  let s4 := (URAMInstr.nConst 8 riVal).step ops s3
  let s5 := (URAMInstr.nStore lenBank 8 4).step ops s4
  have hfull : URAMExec ops prog σ s5 (1 + (1 + (tl + (1 + 1)))) :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq hexl (.seq (.instr _ _) (.instr _ _))))
  refine ⟨s5, _, hfull, by omega,
    by
      change (Function.update s3.nReg 8 riVal) 0 = n
      rw [Function.update_of_ne (by omega), hs3_0],
    fun reg hreg => by
      change (Function.update s3.nReg 8 riVal) reg = σ.nReg reg
      rw [Function.update_of_ne (by omega : reg ≠ 8), hr3 reg hreg]
      simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : reg ≠ 3), Function.update_of_ne (by omega : reg ≠ 4)],
    fun reg hreg => hkr3 reg hreg,
    fun b hb1 hb2 => by
      change (Function.update s4.nMem lenBank _) b = σ.nMem b
      rw [Function.update_of_ne hb2]; exact hnb3 b hb1,
    fun a ha => by
      simp only [s5, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self]
      have hs4_8 : s4.nReg 8 = riVal := by simp [s4, URAMInstr.step_eq, URAMState.setNReg_eq]
      rw [hs4_8, Function.update_of_ne ha]; exact congrFun (hnb3 lenBank hdisj.symm) a,
    fun b hb => hkb3 b hb,
    by
      simp only [s5, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self]
      have hs4_8 : s4.nReg 8 = riVal := by simp [s4, URAMInstr.step_eq, URAMState.setNReg_eq]
      have hs4_4 : s4.nReg 4 = n := by
        simp [s4, URAMInstr.step_eq, URAMState.setNReg_eq, hs3_4]
      rw [hs4_8, Function.update_self, hs4_4]; simp [ts],
    fun idx => ?_⟩
  have hlen_ts : ts.length = n := by simp [ts]
  have h1 := hdone3 ⟨idx.val, hlen_ts ▸ idx.isLt⟩
  refine ⟨h1.1, fun j => ?_⟩
  have hnm : s5.nMem bank = s3.nMem bank := by
    simp only [s5, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_of_ne hdisj]; rfl
  rw [hnm, h1.2 j]
  simp [ts]

/-- Transport per-index bank contents across list equality without dependent-motive issues. -/
private lemma bank_list_transport {ar : ℕ} {l₁ l₂ : List (Fin ar → ℕ+)} (h : l₁ = l₂)
    (u : URAMState BoolSemiring) (bank : ℕ)
    (h₁ : ∀ idx : Fin l₁.length, u.kMem bank idx.val = 1 ∧
      ∀ j : Fin ar, u.nMem bank (idx.val * ar + j.val) = (l₁[idx] j).val) :
    ∀ idx : Fin l₂.length, u.kMem bank idx.val = 1 ∧
      ∀ j : Fin ar, u.nMem bank (idx.val * ar + j.val) = (l₂[idx] j).val := by
  subst h; exact h₁

/-- Execution specification of `omvFillRelProg`. -/
public theorem omvFillRelProg_exec (L : VocLayout Voc) (Q : CQ arity C Voc) (x y : Var)
    (skipRels : List R) (shiftB : ℕ) (hsB : 10 ≤ shiftB)
    (ri : Fin L.rels.length) {n : ℕ} (hn : 0 < n) (M : Fin n → Fin n → Bool)
    (σ : URAMState BoolSemiring) (h0 : σ.nReg 0 = n)
    (hM : ∀ i j : Fin n, σ.nMem 1 (i.val * n + j.val) = if M i j then 1 else 0)
    (hzero_len : σ.nMem (2 + shiftB) ri.val = 0) :
    let r := L.rels[ri]
    let ts := omvRelTuples Q x y skipRels M r
    ∃ σ' t, URAMExec (URAMOps.standard BoolSemiring) (omvFillRelProg L Q x y skipRels shiftB ri)
        σ σ' t ∧
      t ≤ (4 * arity r + 30) * (n * n + 1) ∧
      σ'.nReg 0 = n ∧
      (∀ reg ≥ 11, σ'.nReg reg = σ.nReg reg) ∧
      (∀ reg ≥ 1, σ'.kReg reg = σ.kReg reg) ∧
      (∀ b, b ≠ 10 + ri.val + shiftB → b ≠ 2 + shiftB → σ'.nMem b = σ.nMem b) ∧
      (∀ a, a ≠ ri.val → σ'.nMem (2 + shiftB) a = σ.nMem (2 + shiftB) a) ∧
      (∀ b, b ≠ 10 + ri.val + shiftB → σ'.kMem b = σ.kMem b) ∧
      σ'.nMem (2 + shiftB) ri.val = ts.length ∧
      ∀ idx : Fin ts.length,
        σ'.kMem (10 + ri.val + shiftB) idx.val = 1 ∧
        ∀ j : Fin (arity r),
          σ'.nMem (10 + ri.val + shiftB) (idx.val * arity r + j.val) = (ts[idx] j).val := by
  intro r ts
  let ops := URAMOps.standard BoolSemiring
  let bank := 10 + ri.val + shiftB
  let lenBank := 2 + shiftB
  have hne_bl : bank ≠ lenBank := by omega
  have hne_b1 : bank ≠ 1 := by omega
  have hn_le_nn : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  by_cases hsk : r ∈ skipRels
  · have hprog : omvFillRelProg L Q x y skipRels shiftB ri = .skip := by
      dsimp only [omvFillRelProg, r]; rw [ite_eq_left hsk]
    have hts : ([] : List (Fin (arity r) → ℕ+)) = ts := by
      simp [ts, omvRelTuples_eq, hsk]
    rw [hprog]
    exact ⟨σ, 0, .skip σ, Nat.zero_le _, h0, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by rw [← hts]; exact hzero_len,
      bank_list_transport hts σ bank (fun idx => Fin.elim0 idx)⟩
  · have hfind_cases : findRelArgs Q r = none ∨ ∃ args, findRelArgs Q r = some args := by
      cases findRelArgs Q r <;> simp
    rcases hfind_cases with hfind | ⟨args, hfind⟩
    · have hprog : omvFillRelProg L Q x y skipRels shiftB ri = .skip := by
        dsimp only [omvFillRelProg, r]; rw [ite_eq_right hsk, hfind]
      have hts : ([] : List (Fin (arity r) → ℕ+)) = ts := by
        simp [ts, omvRelTuples_eq, hsk, hfind]
      rw [hprog]
      exact ⟨σ, 0, .skip σ, Nat.zero_le _, h0, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by rw [← hts]; exact hzero_len,
        bank_list_transport hts σ bank (fun idx => Fin.elim0 idx)⟩
    · let hasX := (List.finRange (arity r)).any fun j => decide (args j = x)
      let hasY := (List.finRange (arity r)).any fun j => decide (args j = y)
      by_cases hXY : hasX ∧ hasY
      · let innerBody := URAMStmt.seqList [
          .instr (.nBin .mul 9 1 0), .instr (.nBin .add 9 9 2), .instr (.nLoad 9 1 9),
          .ifnz 9
            (URAMStmt.seqList [
              .instr (.nConst 8 1), .instr (.nBin .add 5 1 8), .instr (.nBin .add 6 2 8),
              omvWriteTupProg bank (arity r) args x y,
              .instr (.nConst 8 1), .instr (.nBin .add 4 4 8)])
            .skip,
          .instr (.nConst 8 1), .instr (.nBin .add 2 2 8), .instr (.nBin .lt 3 2 0)]
        let outerBody := URAMStmt.seqList [
          .instr (.nConst 2 0), .instr (.nBin .lt 3 2 0), .whileNz 3 innerBody,
          .instr (.nConst 8 1), .instr (.nBin .add 1 1 8), .instr (.nBin .lt 10 1 0)]
        have hprog : omvFillRelProg L Q x y skipRels shiftB ri = URAMStmt.seqList [
            .instr (.nConst 4 0), .instr (.nConst 1 0), .instr (.nBin .lt 10 1 0),
            .whileNz 10 outerBody,
            .instr (.nConst 8 ri.val), .instr (.nStore lenBank 8 4)] := by
          dsimp only [omvFillRelProg, outerBody, innerBody, bank, lenBank, r]
          rw [ite_eq_right hsk, hfind]
          dsimp only
          rw [ite_eq_left hXY]
        let mkRow : Fin n → List (Fin (arity r) → ℕ+) := fun i =>
          ((List.finRange n).filter fun j => M i j).map fun j =>
            mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j.val + 1, Nat.succ_pos _⟩
        have hts : ([] ++ (List.finRange n).flatMap mkRow) = ts := by
          simp only [ts, omvRelTuples_eq, mkRow]
          rw [ite_eq_right hsk, hfind]
          dsimp only
          rw [ite_eq_left hXY, List.nil_append]
        have hinner : ∀ (rem : ℕ) (i : Fin n) (j : ℕ) (acc : List (Fin (arity r) → ℕ+))
            (u : URAMState BoolSemiring),
            j + rem = n → u.nReg 0 = n → u.nReg 1 = i.val → u.nReg 2 = j →
            u.nReg 3 = (if j < n then 1 else 0) → u.nReg 4 = acc.length →
            (∀ a, u.nMem 1 a = σ.nMem 1 a) →
            (∀ idx : Fin acc.length, u.kMem bank idx.val = 1 ∧
              ∀ k : Fin (arity r),
                u.nMem bank (idx.val * arity r + k.val) = (acc[idx] k).val) →
            let tail := (((List.finRange n).drop j).filter fun j' => M i j').map fun j' =>
              mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j'.val + 1, Nat.succ_pos _⟩
            ∃ u' t, URAMExec ops (.whileNz 3 innerBody) u u' t ∧
              t ≤ (4 * arity r + 20) * rem + 1 ∧
              u'.nReg 0 = n ∧ u'.nReg 1 = i.val ∧ u'.nReg 4 = (acc ++ tail).length ∧
              (∀ reg ≥ 11, u'.nReg reg = u.nReg reg) ∧
              (∀ reg ≥ 1, u'.kReg reg = u.kReg reg) ∧
              (∀ b, b ≠ bank → u'.nMem b = u.nMem b) ∧
              (∀ b, b ≠ bank → u'.kMem b = u.kMem b) ∧
              ∀ idx : Fin (acc ++ tail).length, u'.kMem bank idx.val = 1 ∧
                ∀ k : Fin (arity r),
                  u'.nMem bank (idx.val * arity r + k.val) = ((acc ++ tail)[idx] k).val := by
          intro rem
          induction rem with
          | zero =>
            intro i j acc u hjn hu0 hu1 hu2 hu3 hu4 _ hpre tail
            have h3z : u.nReg 3 = 0 := by rw [hu3]; simp [show ¬ j < n by omega]
            have hdrop : (List.finRange n).drop j = [] := by
              rw [List.drop_eq_nil_iff, List.length_finRange]; omega
            have htail : acc = acc ++ tail := by simp [tail, hdrop]
            refine ⟨u, 1, .while_false h3z, by omega, hu0, hu1, by rw [← htail]; exact hu4,
              fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
              bank_list_transport htail u bank hpre⟩
          | succ rem ih =>
            intro i j acc u hjn hu0 hu1 hu2 hu3 hu4 hM_u hpre tail
            have hjlt : j < n := by omega
            have h3nz : u.nReg 3 ≠ 0 := by rw [hu3, ite_eq_left hjlt]; exact one_ne_zero
            let jf : Fin n := ⟨j, hjlt⟩
            have hdrop : (List.finRange n).drop j = jf :: (List.finRange n).drop (j + 1) := by
              rw [List.drop_eq_getElem_cons (by simp [hjlt])]; simp [jf]
            let u1 := (URAMInstr.nBin .mul 9 1 0).step ops u
            let u2 := (URAMInstr.nBin .add 9 9 2).step ops u1
            let u3 := (URAMInstr.nLoad 9 1 9).step ops u2
            have hu1_9 : u1.nReg 9 = i.val * n := by
              simp [u1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hu1, hu0]
            have hu2_9 : u2.nReg 9 = i.val * n + j := by
              simp only [u2, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
                Function.update_self,
                hu1_9]
              have hu1_2 : u1.nReg 2 = j := by
                simp only [u1, URAMInstr.step_eq, URAMState.setNReg_eq]
                rw [Function.update_of_ne (by omega : (2 : ℕ) ≠ 9), hu2]
              rw [hu1_2]
            have hu3_9 : u3.nReg 9 = if M i jf then 1 else 0 := by
              simp only [u3, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hu2_9]
              exact (hM_u (i.val * n + j)).trans (hM i jf)
            have hu3_reg : ∀ reg, reg ≠ 9 → u3.nReg reg = u.nReg reg := fun reg hne => by
              simp [u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hne]
            let t_ij := mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j + 1, Nat.succ_pos _⟩
            let acc_next := if M i jf then acc ++ [t_ij] else acc
            have hif : ∃ u4 t4,
                URAMExec ops (.ifnz 9
                  (URAMStmt.seqList [
                    .instr (.nConst 8 1), .instr (.nBin .add 5 1 8), .instr (.nBin .add 6 2 8),
                    omvWriteTupProg bank (arity r) args x y,
                    .instr (.nConst 8 1), .instr (.nBin .add 4 4 8)]) .skip) u3 u4 t4 ∧
                t4 ≤ 4 * arity r + 13 ∧
                u4.nReg 0 = n ∧ u4.nReg 1 = i.val ∧ u4.nReg 2 = j ∧
                u4.nReg 4 = acc_next.length ∧
                (∀ reg ≥ 11, u4.nReg reg = u.nReg reg) ∧
                (∀ reg ≥ 1, u4.kReg reg = u.kReg reg) ∧
                (∀ b, b ≠ bank → u4.nMem b = u.nMem b) ∧
                (∀ b, b ≠ bank → u4.kMem b = u.kMem b) ∧
                ∀ idx : Fin acc_next.length, u4.kMem bank idx.val = 1 ∧
                  ∀ k : Fin (arity r),
                    u4.nMem bank (idx.val * arity r + k.val) = (acc_next[idx] k).val := by
              rcases (Bool.eq_false_or_eq_true (M i jf)).symm with hMij | hMij
              · have h9z : u3.nReg 9 = 0 := by simp [hu3_9, hMij]
                have hacc : acc = acc_next := by simp [acc_next, hMij]
                refine ⟨u3, 1, .ifnz_false h9z (.skip _), by omega,
                  (hu3_reg 0 (by omega)).trans hu0, (hu3_reg 1 (by omega)).trans hu1,
                  (hu3_reg 2 (by omega)).trans hu2,
                  by rw [← hacc]; exact (hu3_reg 4 (by omega)).trans hu4,
                  fun reg hreg => hu3_reg reg (by omega), fun _ _ => rfl,
                  fun _ _ => rfl, fun _ _ => rfl,
                  bank_list_transport hacc u3 bank hpre⟩
              · have h9nz : u3.nReg 9 ≠ 0 := by simp [hu3_9, hMij]
                let a1 := (URAMInstr.nConst 8 1).step ops u3
                let a2 := (URAMInstr.nBin .add 5 1 8).step ops a1
                let a3 := (URAMInstr.nBin .add 6 2 8).step ops a2
                have ha3_4 : a3.nReg 4 = acc.length := by
                  simp [a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
                    hu3_reg 4 (by omega), hu4]
                have ha3_5 : a3.nReg 5 = i.val + 1 := by
                  simp [a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
                    hu3_reg 1 (by omega), hu1]
                have ha3_6 : a3.nReg 6 = j + 1 := by
                  simp [a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
                    hu3_reg 2 (by omega), hu2]
                have ha3_reg : ∀ reg, reg ≠ 5 → reg ≠ 6 → reg ≠ 8 → reg ≠ 9 →
                    a3.nReg reg = u.nReg reg := fun reg h5 h6 h8 h9 => by
                  simp [a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
                    Function.update_of_ne h5, Function.update_of_ne h6,
                    Function.update_of_ne h8, hu3_reg reg h9]
                rcases omvWriteTupProg_exec bank (arity r) args x y a3 acc.length
                    ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j + 1, Nat.succ_pos _⟩
                    ha3_4 ha3_5 ha3_6 with
                  ⟨a4, tw, hexw, htw, hrw, hkrw, hnbw, hkbw, hnprew, hneww, hkprew, hknew⟩
                let a5 := (URAMInstr.nConst 8 1).step ops a4
                let a6 := (URAMInstr.nBin .add 4 4 8).step ops a5
                have hex_in : URAMExec ops (.ifnz 9 (URAMStmt.seqList [
                    .instr (.nConst 8 1), .instr (.nBin .add 5 1 8), .instr (.nBin .add 6 2 8),
                    omvWriteTupProg bank (arity r) args x y,
                    .instr (.nConst 8 1), .instr (.nBin .add 4 4 8)]) .skip)
                    u3 a6 ((1 + (1 + (1 + (tw + (1 + 1))))) + 1) :=
                  .ifnz_true h9nz (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                    (.seq hexw (.seq (.instr _ _) (.instr _ _))))))
                have hacc_eq : acc ++ [t_ij] = acc_next := by simp [acc_next, hMij]
                have hpre_next := bank_entries_append bank u a6 acc t_ij hpre
                  hnprew hneww hkprew hknew
                refine ⟨a6, _, hex_in, by omega,
                  by simp [a6, a5, URAMInstr.step_eq, URAMState.setNReg_eq,
                    hrw 0 (by omega) (by omega),
                    ha3_reg 0 (by omega) (by omega) (by omega) (by omega), hu0],
                  by simp [a6, a5, URAMInstr.step_eq, URAMState.setNReg_eq,
                    hrw 1 (by omega) (by omega),
                    ha3_reg 1 (by omega) (by omega) (by omega) (by omega), hu1],
                  by simp [a6, a5, URAMInstr.step_eq, URAMState.setNReg_eq,
                    hrw 2 (by omega) (by omega),
                    ha3_reg 2 (by omega) (by omega) (by omega) (by omega), hu2],
                  by rw [← hacc_eq]
                     simp [a6, a5, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
                       hrw 4 (by omega) (by omega), ha3_4],
                  fun reg hreg => by
                    simp [a6, a5, URAMInstr.step_eq, URAMState.setNReg_eq,
                      Function.update_of_ne (by omega : reg ≠ 4),
                      Function.update_of_ne (by omega : reg ≠ 8),
                      hrw reg (by omega) (by omega),
                      ha3_reg reg (by omega) (by omega) (by omega) (by omega)],
                  fun reg hreg => hkrw reg (by omega), hnbw, hkbw,
                  bank_list_transport hacc_eq a6 bank hpre_next⟩
            rcases hif with ⟨u4, t4, hex4, ht4, hu4_0, hu4_1, hu4_2, hu4_4, hr4, hkr4,
              hnb4, hkb4, hpre4⟩
            let u5 := (URAMInstr.nConst 8 1).step ops u4
            let u6 := (URAMInstr.nBin .add 2 2 8).step ops u5
            let u7 := (URAMInstr.nBin .lt 3 2 0).step ops u6
            have hbody : URAMExec ops innerBody u u7 (1 + (1 + (1 + (t4 + (1 + (1 + 1)))))) :=
              .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                (.seq hex4 (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
            have hu7_0 : u7.nReg 0 = n := by
              simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, hu4_0]
            have hu7_1 : u7.nReg 1 = i.val := by
              simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, hu4_1]
            have hu7_2 : u7.nReg 2 = j + 1 := by
              simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hu4_2]
            have hu7_3 : u7.nReg 3 = if j + 1 < n then 1 else 0 := by
              simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hu4_0,
                hu4_2]
            have hu7_4 : u7.nReg 4 = acc_next.length := by
              simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq, hu4_4]
            rcases ih i (j + 1) acc_next u7 (by omega) hu7_0 hu7_1 hu7_2 hu7_3 hu7_4
                (fun a => (congrFun (hnb4 1 hne_b1.symm) a).trans (hM_u a)) hpre4 with
              ⟨u', t', hex', ht', hu'0, hu'1, hu'4, hr', hkr', hnb', hkb', hdone'⟩
            have hmul : (4 * arity r + 20) * (rem + 1) =
                (4 * arity r + 20) * rem + (4 * arity r + 20) := Nat.mul_succ _ _
            have hacc_tail : acc_next ++
                ((((List.finRange n).drop (j + 1)).filter fun j' => M i j').map fun j' =>
                  mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j'.val + 1, Nat.succ_pos _⟩) =
                acc ++ tail := by
              dsimp only [tail, acc_next, t_ij]
              rw [hdrop, List.filter_cons]
              cases hMij : M i jf <;> simp [List.append_assoc, jf]
            refine ⟨u', (1 + (1 + (1 + (t4 + (1 + (1 + 1)))))) + t' + 1,
              .while_true h3nz hbody hex', by rw [hmul]; omega, hu'0, hu'1,
              hacc_tail ▸ hu'4,
              fun reg hreg => (hr' reg hreg).trans (by
                simp [u7, u6, u5, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (by omega : reg ≠ 3),
                  Function.update_of_ne (by omega : reg ≠ 2),
                  Function.update_of_ne (by omega : reg ≠ 8), hr4 reg hreg]),
              fun reg hreg => (hkr' reg hreg).trans (hkr4 reg hreg),
              fun b hb => (hnb' b hb).trans (hnb4 b hb),
              fun b hb => (hkb' b hb).trans (hkb4 b hb),
              bank_list_transport hacc_tail u' bank hdone'⟩
        have houter : ∀ (rem : ℕ) (i : ℕ) (acc : List (Fin (arity r) → ℕ+))
            (u : URAMState BoolSemiring),
            i + rem = n → u.nReg 0 = n → u.nReg 1 = i → u.nReg 4 = acc.length →
            u.nReg 10 = (if i < n then 1 else 0) →
            (∀ a, u.nMem 1 a = σ.nMem 1 a) →
            (∀ idx : Fin acc.length, u.kMem bank idx.val = 1 ∧
              ∀ k : Fin (arity r),
                u.nMem bank (idx.val * arity r + k.val) = (acc[idx] k).val) →
            let tail := ((List.finRange n).drop i).flatMap mkRow
            ∃ u' t, URAMExec ops (.whileNz 10 outerBody) u u' t ∧
              t ≤ ((4 * arity r + 20) * n + 7) * rem + 1 ∧
              u'.nReg 0 = n ∧ u'.nReg 4 = (acc ++ tail).length ∧
              (∀ reg ≥ 11, u'.nReg reg = u.nReg reg) ∧
              (∀ reg ≥ 1, u'.kReg reg = u.kReg reg) ∧
              (∀ b, b ≠ bank → u'.nMem b = u.nMem b) ∧
              (∀ b, b ≠ bank → u'.kMem b = u.kMem b) ∧
              ∀ idx : Fin (acc ++ tail).length, u'.kMem bank idx.val = 1 ∧
                ∀ k : Fin (arity r),
                  u'.nMem bank (idx.val * arity r + k.val) = ((acc ++ tail)[idx] k).val := by
          intro rem
          induction rem with
          | zero =>
            intro i acc u hin hu0 _ hu4 hu10 _ hpre tail
            have h10z : u.nReg 10 = 0 := by rw [hu10]; simp [show ¬ i < n by omega]
            have hdrop : (List.finRange n).drop i = [] := by
              rw [List.drop_eq_nil_iff, List.length_finRange]; omega
            have htail : acc = acc ++ tail := by simp [tail, hdrop]
            refine ⟨u, 1, .while_false h10z, by omega, hu0, by rw [← htail]; exact hu4,
              fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
              bank_list_transport htail u bank hpre⟩
          | succ rem ih =>
            intro i acc u hin hu0 hu1 hu4 hu10 hM_u hpre tail
            have hilt : i < n := by omega
            have h10nz : u.nReg 10 ≠ 0 := by rw [hu10, ite_eq_left hilt]; exact one_ne_zero
            let ifin : Fin n := ⟨i, hilt⟩
            have hdrop : (List.finRange n).drop i = ifin :: (List.finRange n).drop (i + 1) := by
              rw [List.drop_eq_getElem_cons (by simp [hilt])]; simp [ifin]
            let u1 := (URAMInstr.nConst 2 0).step ops u
            let u2 := (URAMInstr.nBin .lt 3 2 0).step ops u1
            have hu2_0 : u2.nReg 0 = n := by simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq,
              hu0]
            have hu2_1 : u2.nReg 1 = i := by simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq,
              hu1]
            have hu2_2 : u2.nReg 2 = 0 := by simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq]
            have hu2_3 : u2.nReg 3 = if 0 < n then 1 else 0 := by
              simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hu0]
            have hu2_4 : u2.nReg 4 = acc.length := by
              simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, hu4]
            rcases hinner n ifin 0 acc u2 (Nat.zero_add n) hu2_0 hu2_1 hu2_2 hu2_3 hu2_4
                hM_u hpre with
              ⟨u3, ti, hexi, hti, hu3_0, hu3_1, hu3_4, hr3, hkr3, hnb3, hkb3, hpre3⟩
            let u4 := (URAMInstr.nConst 8 1).step ops u3
            let u5 := (URAMInstr.nBin .add 1 1 8).step ops u4
            let u6 := (URAMInstr.nBin .lt 10 1 0).step ops u5
            have hbody : URAMExec ops outerBody u u6 (1 + (1 + (ti + (1 + (1 + 1))))) :=
              .seq (.instr _ _) (.seq (.instr _ _) (.seq hexi
                (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))
            have hu6_0 : u6.nReg 0 = n := by
              simp only [u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq]
              rw [Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
                  Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
                  Function.update_of_ne (by omega : (0 : ℕ) ≠ 8), hu3_0]
            have hu5_1 : u5.nReg 1 = i + 1 := by
              simp only [u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
                Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 8), hu3_1]
              rfl
            have hu6_1 : u6.nReg 1 = i + 1 := by
              simp only [u6, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (by omega : (1 : ℕ) ≠ 10), hu5_1]
            have hrow_eq : acc ++ ((((List.finRange n).drop 0).filter fun j' => M ifin j').map
                fun j' => mkPairTup x y args ⟨ifin.val + 1, Nat.succ_pos _⟩
                  ⟨j'.val + 1, Nat.succ_pos _⟩) = acc ++ mkRow ifin := by
              simp [mkRow]
            have hu6_4 : u6.nReg 4 = (acc ++ mkRow ifin).length := by
              have h4 : u6.nReg 4 = u3.nReg 4 := by
                simp only [u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (by omega : (4 : ℕ) ≠ 10),
                  Function.update_of_ne (by omega : (4 : ℕ) ≠ 1),
                  Function.update_of_ne (by omega : (4 : ℕ) ≠ 8)]
              rw [h4, hu3_4, hrow_eq]
            have hu6_10 : u6.nReg 10 = if i + 1 < n then 1 else 0 := by
              have hu5_0 : u5.nReg 0 = n := by
                simp only [u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
                  Function.update_of_ne (by omega : (0 : ℕ) ≠ 8), hu3_0]
              simp only [u6, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
                Function.update_self,
                hu5_1, hu5_0]
            rcases ih (i + 1) (acc ++ mkRow ifin) u6 (by omega) hu6_0 hu6_1 hu6_4 hu6_10
                (fun a => (congrFun (hnb3 1 hne_b1.symm) a).trans (hM_u a))
                (bank_list_transport hrow_eq u6 bank hpre3) with
              ⟨u', t', hex', ht', hu'0, hu'4, hr', hkr', hnb', hkb', hdone'⟩
            have hmul : ((4 * arity r + 20) * n + 7) * (rem + 1) =
                ((4 * arity r + 20) * n + 7) * rem + ((4 * arity r + 20) * n + 7) :=
              Nat.mul_succ _ _
            have hacc_tail : (acc ++ mkRow ifin) ++ ((List.finRange n).drop (i + 1)).flatMap mkRow =
                acc ++ tail := by
              simp [tail, hdrop, List.flatMap_cons, List.append_assoc]
            refine ⟨u', (1 + (1 + (ti + (1 + (1 + 1))))) + t' + 1,
              .while_true h10nz hbody hex', by rw [hmul]; omega, hu'0, hacc_tail ▸ hu'4,
              fun reg hreg => (hr' reg hreg).trans (by
                simp [u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (by omega : reg ≠ 10),
                  Function.update_of_ne (by omega : reg ≠ 1),
                  Function.update_of_ne (by omega : reg ≠ 8), hr3 reg hreg, u2, u1,
                  Function.update_of_ne (by omega : reg ≠ 3),
                  Function.update_of_ne (by omega : reg ≠ 2)]),
              fun reg hreg => (hkr' reg hreg).trans (hkr3 reg hreg),
              fun b hb => (hnb' b hb).trans (hnb3 b hb),
              fun b hb => (hkb' b hb).trans (hkb3 b hb),
              bank_list_transport hacc_tail u' bank hdone'⟩
        let s1 := (URAMInstr.nConst 4 0).step ops σ
        let s2 := (URAMInstr.nConst 1 0).step ops s1
        let s3 := (URAMInstr.nBin .lt 10 1 0).step ops s2
        have hs3_0 : s3.nReg 0 = n := by simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          h0]
        have hs3_1 : s3.nReg 1 = 0 := by simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
        have hs3_4 : s3.nReg 4 = 0 := by simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
        have hs3_10 : s3.nReg 10 = if 0 < n then 1 else 0 := by
          simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h0]
        rcases houter n 0 [] s3 (Nat.zero_add n) hs3_0 hs3_1 hs3_4 hs3_10
            (fun _ => rfl) (fun idx => Fin.elim0 idx) with
          ⟨s4, to_, hexo, hto, hs4_0, hs4_4, hr4, hkr4, hnb4, hkb4, hdone4⟩
        let s5 := (URAMInstr.nConst 8 ri.val).step ops s4
        let s6 := (URAMInstr.nStore lenBank 8 4).step ops s5
        have hfull : URAMExec ops (omvFillRelProg L Q x y skipRels shiftB ri)
            σ s6 (1 + (1 + (1 + (to_ + (1 + 1))))) := by
          rw [hprog]
          exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq hexo (.seq (.instr _ _) (.instr _ _)))))
        have ht_bound : 1 + (1 + (1 + (to_ + (1 + 1)))) ≤ (4 * arity r + 30) * (n * n + 1) := by
          have h1 : ((4 * arity r + 20) * n + 7) * n =
              (4 * arity r + 20) * (n * n) + 7 * n := by
            rw [Nat.add_mul, Nat.mul_assoc]
          have h2 : (4 * arity r + 30) * (n * n + 1) =
              (4 * arity r + 20) * (n * n) + 10 * (n * n) + (4 * arity r + 30) := by
            rw [Nat.mul_add, Nat.mul_one, show 4 * arity r + 30 = (4 * arity r + 20) + 10 by omega,
              Nat.add_mul]
          omega
        have hnm : s6.nMem bank = s4.nMem bank := by
          simp only [s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
          exact Function.update_of_ne hne_bl _ _
        refine ⟨s6, _, hfull, ht_bound,
          by
            simp only [s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
            rw [Function.update_of_ne (by omega : (0 : ℕ) ≠ 8), hs4_0],
          fun reg hreg => by
            simp only [s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
            rw [Function.update_of_ne (by omega : reg ≠ 8), hr4 reg hreg]
            simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
            rw [Function.update_of_ne (by omega : reg ≠ 10),
                Function.update_of_ne (by omega : reg ≠ 1),
                Function.update_of_ne (by omega : reg ≠ 4)],
          fun reg hreg => hkr4 reg hreg,
          fun b hb1 hb2 => by
            simp only [s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
            rw [Function.update_of_ne hb2]; exact hnb4 b hb1,
          fun a ha => by
            simp only [s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              lenBank, Function.update_self]
            rw [Function.update_of_ne ha]; exact congrFun (hnb4 lenBank hne_bl.symm) a,
          fun b hb => hkb4 b hb,
          by
            simp only [s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              lenBank, Function.update_self, Function.update_of_ne (by omega : (4 : ℕ) ≠ 8)]
            rw [← hts]; simpa using hs4_4,
          bank_list_transport hts s6 bank (fun idx => by rw [hnm]; exact hdone4 idx)⟩
      · by_cases hX : hasX
        · have hprog : omvFillRelProg L Q x y skipRels shiftB ri = URAMStmt.seqList [
              .instr (.nConst 4 0), .instr (.nBin .lt 3 4 0),
              .whileNz 3 (URAMStmt.seqList [
                .instr (.nConst 8 1), .instr (.nBin .add 5 4 8), .instr (.nConst 6 1),
                omvWriteTupProg bank (arity r) args x y,
                .instr (.nConst 8 1), .instr (.nBin .add 4 4 8), .instr (.nBin .lt 3 4 0)]),
              .instr (.nConst 8 ri.val), .instr (.nStore lenBank 8 4)] := by
            dsimp only [omvFillRelProg, bank, lenBank, r]
            rw [ite_eq_right hsk, hfind]
            dsimp only
            rw [ite_eq_right hXY, ite_eq_left hX]
          have hts : ((List.finRange n).map fun i =>
              mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ 1) = ts := by
            simp only [ts, omvRelTuples_eq]
            rw [ite_eq_right hsk, hfind]
            dsimp only
            rw [ite_eq_right hXY, ite_eq_left hX]
          rcases omvFill1D_exec bank lenBank ri.val (arity r) args x y true hne_bl hn σ h0 with
            ⟨σ', t, hex, ht, h0', hr', hkr', hnb', hlen_ne', hkb', hlen', hdone'⟩
          have ht_b : t ≤ (4 * arity r + 30) * (n * n + 1) := by
            have h1 : (4 * arity r + 15) * n ≤ (4 * arity r + 15) * (n * n) :=
              Nat.mul_le_mul_left _ hn_le_nn
            have h2 : (4 * arity r + 15) * (n * n) + 6 ≤ (4 * arity r + 30) * (n * n + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              have h3 : (4 * arity r + 15) * (n * n) ≤ (4 * arity r + 30) * (n * n) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            omega
          have hdone'' : ∀ idx : Fin ((List.finRange n).map fun i =>
              mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ 1).length,
              σ'.kMem bank idx.val = 1 ∧
              ∀ j : Fin (arity r), σ'.nMem bank (idx.val * arity r + j.val) =
                (((List.finRange n).map fun i =>
                  mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ 1)[idx] j).val := by
            simpa using hdone'
          rw [hprog]
          exact ⟨σ', t, hex, ht_b, h0', hr', hkr', hnb', hlen_ne', hkb',
            by rw [← hts]; simpa using hlen',
            bank_list_transport hts σ' bank hdone''⟩
        · by_cases hY : hasY
          · have hprog : omvFillRelProg L Q x y skipRels shiftB ri = URAMStmt.seqList [
                .instr (.nConst 4 0), .instr (.nBin .lt 3 4 0),
                .whileNz 3 (URAMStmt.seqList [
                  .instr (.nConst 8 1), .instr (.nConst 5 1), .instr (.nBin .add 6 4 8),
                  omvWriteTupProg bank (arity r) args x y,
                  .instr (.nConst 8 1), .instr (.nBin .add 4 4 8), .instr (.nBin .lt 3 4 0)]),
                .instr (.nConst 8 ri.val), .instr (.nStore lenBank 8 4)] := by
              dsimp only [omvFillRelProg, bank, lenBank, r]
              rw [ite_eq_right hsk, hfind]
              dsimp only
              rw [ite_eq_right hXY, ite_eq_right hX, ite_eq_left hY]
            have hts : ((List.finRange n).map fun j =>
                mkPairTup x y args 1 ⟨j.val + 1, Nat.succ_pos _⟩) = ts := by
              simp only [ts, omvRelTuples_eq]
              rw [ite_eq_right hsk, hfind]
              dsimp only
              rw [ite_eq_right hXY, ite_eq_right hX, ite_eq_left hY]
            rcases omvFill1D_exec bank lenBank ri.val (arity r) args x y false hne_bl hn σ h0 with
              ⟨σ', t, hex, ht, h0', hr', hkr', hnb', hlen_ne', hkb', hlen', hdone'⟩
            have ht_b : t ≤ (4 * arity r + 30) * (n * n + 1) := by
              have h1 : (4 * arity r + 15) * n ≤ (4 * arity r + 15) * (n * n) :=
                Nat.mul_le_mul_left _ hn_le_nn
              have h2 : (4 * arity r + 15) * (n * n) + 6 ≤ (4 * arity r + 30) * (n * n + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                have h3 : (4 * arity r + 15) * (n * n) ≤ (4 * arity r + 30) * (n * n) :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              omega
            have hdone'' : ∀ idx : Fin ((List.finRange n).map fun j =>
                mkPairTup x y args 1 ⟨j.val + 1, Nat.succ_pos _⟩).length,
                σ'.kMem bank idx.val = 1 ∧
                ∀ j : Fin (arity r), σ'.nMem bank (idx.val * arity r + j.val) =
                  (((List.finRange n).map fun j =>
                    mkPairTup x y args 1 ⟨j.val + 1, Nat.succ_pos _⟩)[idx] j).val := by
              simpa using hdone'
            rw [hprog]
            exact ⟨σ', t, hex, ht_b, h0', hr', hkr', hnb', hlen_ne', hkb',
              by rw [← hts]; simpa using hlen',
              bank_list_transport hts σ' bank hdone''⟩
          · have hprog : omvFillRelProg L Q x y skipRels shiftB ri = URAMStmt.seqList [
                .instr (.nConst 4 0), .instr (.nConst 5 1), .instr (.nConst 6 1),
                omvWriteTupProg bank (arity r) args x y,
                .instr (.nConst 4 1), .instr (.nConst 8 ri.val),
                .instr (.nStore lenBank 8 4)] := by
              dsimp only [omvFillRelProg, bank, lenBank, r]
              rw [ite_eq_right hsk, hfind]
              dsimp only
              rw [ite_eq_right hXY, ite_eq_right hX, ite_eq_right hY]
            have hts : [mkPairTup x y args 1 1] = ts := by
              simp only [ts, omvRelTuples_eq]
              rw [ite_eq_right hsk, hfind]
              dsimp only
              rw [ite_eq_right hXY, ite_eq_right hX, ite_eq_right hY]
            let s1 := (URAMInstr.nConst 4 0).step ops σ
            let s2 := (URAMInstr.nConst 5 1).step ops s1
            let s3 := (URAMInstr.nConst 6 1).step ops s2
            have hs3_4 : s3.nReg 4 = 0 := by simp [s3, s2, s1, URAMInstr.step_eq,
              URAMState.setNReg_eq]
            have hs3_5 : s3.nReg 5 = (1 : ℕ+).val := by
              simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
            have hs3_6 : s3.nReg 6 = (1 : ℕ+).val := by
              simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
            rcases omvWriteTupProg_exec bank (arity r) args x y s3 0 1 1 hs3_4 hs3_5 hs3_6 with
              ⟨s4, tw, hexw, htw, hrw, hkrw, hnbw, hkbw, _, hneww, _, hknew⟩
            let s5 := (URAMInstr.nConst 4 1).step ops s4
            let s6 := (URAMInstr.nConst 8 ri.val).step ops s5
            let s7 := (URAMInstr.nStore lenBank 8 4).step ops s6
            have hfull : URAMExec ops (omvFillRelProg L Q x y skipRels shiftB ri)
                σ s7 (1 + (1 + (1 + (tw + (1 + (1 + 1)))))) := by
              rw [hprog]
              exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                (.seq hexw (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
            have ht_b : 1 + (1 + (1 + (tw + (1 + (1 + 1))))) ≤
                (4 * arity r + 30) * (n * n + 1) := by
              have h1 : (4 * arity r + 30) * 1 ≤ (4 * arity r + 30) * (n * n + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            have hnm : s7.nMem bank = s4.nMem bank := by
              simp only [s7, s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
              exact Function.update_of_ne hne_bl _ _
            refine ⟨s7, _, hfull, ht_b,
              by
                simp only [s7, s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq,
                  URAMState.setNReg_eq]
                rw [Function.update_of_ne (by omega : (0 : ℕ) ≠ 8),
                    Function.update_of_ne (by omega : (0 : ℕ) ≠ 4),
                    hrw 0 (by omega) (by omega)]
                simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
                rw [Function.update_of_ne (by omega : (0 : ℕ) ≠ 6),
                    Function.update_of_ne (by omega : (0 : ℕ) ≠ 5),
                    Function.update_of_ne (by omega : (0 : ℕ) ≠ 4), h0],
              fun reg hreg => by
                simp only [s7, s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq,
                  URAMState.setNReg_eq]
                rw [Function.update_of_ne (by omega : reg ≠ 8),
                    Function.update_of_ne (by omega : reg ≠ 4),
                    hrw reg (by omega) (by omega)]
                simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
                rw [Function.update_of_ne (by omega : reg ≠ 6),
                    Function.update_of_ne (by omega : reg ≠ 5),
                    Function.update_of_ne (by omega : reg ≠ 4)],
              fun reg hreg => hkrw reg (by omega),
              fun b hb1 hb2 => by
                simp only [s7, s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq,
                  URAMState.setNReg_eq]
                rw [Function.update_of_ne hb2]; exact hnbw b hb1,
              fun a ha => by
                simp only [s7, s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq,
                  URAMState.setNReg_eq,
                  lenBank, Function.update_self]
                rw [Function.update_of_ne ha]; exact congrFun (hnbw lenBank hne_bl.symm) a,
              fun b hb => hkbw b hb,
              by
                rw [← hts]
                simp only [s7, s6, s5, URAMInstr.step_eq, URAMState.setNMem_eq,
                  URAMState.setNReg_eq,
                  lenBank, Function.update_self, Function.update_of_ne (by omega : (4 : ℕ) ≠ 8),
                  List.length_singleton],
              bank_list_transport hts s7 bank (fun ⟨v, hv⟩ => by
                have hv0 : v = 0 := by simp at hv; omega
                subst hv0
                exact ⟨hknew, fun j => by rw [hnm]; exact hneww j⟩)⟩

/-- Full OMv preprocessing database builder: saves `n` in `nMem 0 0`, populates shifted banks
`1 + shiftB`, `2 + shiftB`, `10 + ri + shiftB` with `omvDb Q x y skipRels M`, and copies `n` into
`nReg sh`. -/
@[expose] public def omvBuildDbProg (L : VocLayout Voc) (Q : CQ arity C Voc) (x y : Var)
    (skipRels : List R) (sh shiftB : ℕ) : URAMStmt :=
  URAMStmt.seqList (
    [.instr (.nConst 8 0), .instr (.nStore 0 8 0), .instr (.nCopy sh 0)] ++
    ((List.finRange L.consts.length).map fun ci =>
      URAMStmt.seqList [.instr (.nConst 8 ci.val), .instr (.nConst 7 1),
        .instr (.nStore (1 + shiftB) 8 7)]) ++
    ((List.finRange L.rels.length).map fun ri =>
      omvFillRelProg L Q x y skipRels shiftB ri)
  )

public theorem omvBuildDbProg_valid (L : VocLayout Voc) (Q : CQ arity C Voc) (x y : Var)
    (skipRels : List R) (sh shiftB : ℕ) :
    (omvBuildDbProg L Q x y skipRels sh shiftB).Valid (URAMOps.standard BoolSemiring) := by
  refine URAMStmt.seqList_valid _ fun s hs => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs
  rcases hs with ((rfl | rfl | rfl) | ⟨ci, _, rfl⟩) | ⟨ri, _, rfl⟩
  · trivial
  · trivial
  · trivial
  · repeat constructor
  · exact omvFillRelProg_valid L Q x y skipRels shiftB ri

/-- Execution specification of `omvBuildDbProg`: from an OMv initial state `σ_init` with `0 < n`,
runs in `O(n² + 1)` steps, saves `n` in `nMem 0 0`, preserves `nMem 1..3` and `kMem 0..3`, and
establishes `ParamSparseEncodes L ⟨n, hn⟩ (omvDb Q x y skipRels M) (σ'.shiftedView sh shiftB)`. -/
public theorem omvBuildDbProg_exec (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (x y : Var) (hxy : x ≠ y) (skipRels : List R)
    (sh shiftB : ℕ) (hsh : 11 ≤ sh) (hsB : 10 ≤ shiftB)
    {n : ℕ} (hn : 0 < n) (M : Fin n → Fin n → Bool) (σ_init : URAMState BoolSemiring)
    (hnr0 : σ_init.nReg 0 = n) (hnr_hi : ∀ r > 0, σ_init.nReg r = 0)
    (hkr : ∀ r, σ_init.kReg r = 0)
    (hM : ∀ i j : Fin n, σ_init.nMem 1 (i.val * n + j.val) = if M i j then 1 else 0)
    (hnm_zero : ∀ b, b ≠ 1 → ∀ a, σ_init.nMem b a = 0)
    (hkm_zero : ∀ b a, σ_init.kMem b a = 0) :
    ∃ σ' t,
      URAMExec (URAMOps.standard BoolSemiring) (omvBuildDbProg L Q x y skipRels sh shiftB)
        σ_init σ' t ∧
      t ≤ (3 + 3 * L.consts.length + L.rels.length * (4 * maxRelAr + 30)) * (n * n + 1) ∧
      σ'.nMem 0 0 = n ∧
      (∀ b, 1 ≤ b → b < shiftB → σ'.nMem b = σ_init.nMem b) ∧
      (∀ b < shiftB, σ'.kMem b = σ_init.kMem b) ∧
      ParamSparseEncodes L ⟨n, hn⟩ (omvDb Q x y skipRels M) (σ'.shiftedView sh shiftB) := by
  let ops := URAMOps.standard BoolSemiring
  let s1 := (URAMInstr.nConst 8 0).step ops σ_init
  let s2 := (URAMInstr.nStore 0 8 0).step ops s1
  let s3 := (URAMInstr.nCopy sh 0).step ops s2
  have hex_pre : URAMExec ops (URAMStmt.seqList [
      .instr (.nConst 8 0), .instr (.nStore 0 8 0), .instr (.nCopy sh 0)]) σ_init s3 3 :=
    .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
  have hs3_0 : s3.nReg 0 = n := by
    simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
    rw [Function.update_of_ne (by omega : (0 : ℕ) ≠ sh),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 8), hnr0]
  have hs3_sh : s3.nReg sh = n := by
    simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
    rw [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 8), hnr0]
  have hs3_hi : ∀ r ≥ 11, r ≠ sh → s3.nReg r = 0 := fun r hr hne => by
    simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
    rw [Function.update_of_ne hne, Function.update_of_ne (by omega : r ≠ 8), hnr_hi r (by omega)]
  have hs3_n00 : s3.nMem 0 0 = n := by
    simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
    rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 8), hnr0]
  have hs3_nm_ne0 : ∀ b ≠ 0, s3.nMem b = σ_init.nMem b := fun b hb => by
    simp only [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
    exact Function.update_of_ne hb _ _
  -- Phase 2: write constants `1` into `1 + shiftB`
  let mkC : Fin L.consts.length → URAMStmt := fun ci =>
    URAMStmt.seqList [.instr (.nConst 8 ci.val), .instr (.nConst 7 1),
      .instr (.nStore (1 + shiftB) 8 7)]
  have hconsts : ∀ (k : ℕ) (hk : k ≤ L.consts.length) (u : URAMState BoolSemiring),
      ∃ u' t, URAMExec ops (URAMStmt.seqList (((List.finRange L.consts.length).drop k).map mkC))
          u u' t ∧
        t ≤ 3 * (L.consts.length - k) ∧
        (∀ r, r ≠ 7 → r ≠ 8 → u'.nReg r = u.nReg r) ∧
        u'.kReg = u.kReg ∧ u'.kMem = u.kMem ∧
        (∀ b, b ≠ 1 + shiftB → u'.nMem b = u.nMem b) ∧
        (∀ ci : Fin L.consts.length, k ≤ ci.val → u'.nMem (1 + shiftB) ci.val = 1) := by
    intro k hk
    induction hrem : L.consts.length - k generalizing k with
    | zero =>
      intro u
      have hd : (List.finRange L.consts.length).drop k = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]; omega
      rw [hd, List.map_nil]
      exact ⟨u, 0, .skip u, by omega, fun _ _ _ => rfl, rfl, rfl, fun _ _ => rfl,
        fun ci hci => by omega⟩
    | succ rem ih =>
      intro u
      have hklt : k < L.consts.length := by omega
      let ck : Fin L.consts.length := ⟨k, hklt⟩
      have hd : (List.finRange L.consts.length).drop k =
          ck :: (List.finRange L.consts.length).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hklt])]; simp [ck]
      let u1 := (URAMInstr.nConst 8 k).step ops u
      let u2 := (URAMInstr.nConst 7 1).step ops u1
      let u3 := (URAMInstr.nStore (1 + shiftB) 8 7).step ops u2
      have hex1 : URAMExec ops (mkC ck) u u3 3 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      rcases ih (k + 1) (by omega) (by omega) u3 with
        ⟨u', t', hex', ht', hr', hkr', hkm', hnb', hdone'⟩
      rw [hd, List.map_cons]
      have hseq : URAMExec ops
          (URAMStmt.seqList (mkC ck :: ((List.finRange L.consts.length).drop (k + 1)).map mkC))
          u u' (3 + t') := by
        cases htail : ((List.finRange L.consts.length).drop (k + 1)).map mkC with
        | nil => rw [htail] at hex'; cases hex'; simpa  using hex1
        | cons b bs => rw [htail] at hex'; simpa  using URAMExec.seq hex1 hex'
      refine ⟨u', 3 + t', hseq, by omega,
        fun r h7 h8 => (hr' r h7 h8).trans (by
          simp only [u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
          rw [Function.update_of_ne h7, Function.update_of_ne h8]),
        hkr', hkm',
        fun b hb => (hnb' b hb).trans (by
          simp only [u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
          exact Function.update_of_ne hb _ _),
        fun ci hci => ?_⟩
      by_cases hck : ci.val = k
      · have heq : ci = ck := Fin.ext hck
        subst heq
        -- Prove `u'.nMem (1 + shiftB) k = 1` by tracking unaffected indices
        have hpres : ∀ (j : ℕ) (hj : j ≤ L.consts.length) (w : URAMState BoolSemiring)
            (w' : URAMState BoolSemiring) (tw : ℕ),
            URAMExec ops (URAMStmt.seqList (((List.finRange L.consts.length).drop j).map mkC))
              w w' tw → ∀ a < j, w'.nMem (1 + shiftB) a = w.nMem (1 + shiftB) a := by
          intro j hj
          induction hrj : L.consts.length - j generalizing j with
          | zero =>
            intro w w' tw hexw a _
            have hdn : (List.finRange L.consts.length).drop j = [] := by
              rw [List.drop_eq_nil_iff, List.length_finRange]; omega
            rw [hdn, List.map_nil] at hexw; cases hexw; rfl
          | succ rj ihr =>
            intro w w' tw hexw a ha
            have hjlt : j < L.consts.length := by omega
            have hdc : (List.finRange L.consts.length).drop j =
                ⟨j, hjlt⟩ :: (List.finRange L.consts.length).drop (j + 1) := by
              rw [List.drop_eq_getElem_cons (by simp [hjlt])]; simp
            rw [hdc, List.map_cons] at hexw
            cases htl : ((List.finRange L.consts.length).drop (j + 1)).map mkC with
            | nil =>
              rw [htl] at hexw; simp only [URAMStmt.seqList_singleton] at hexw
              cases hexw with
              | seq h1 h23 =>
                cases h1; cases h23 with
                | seq h2 h3 =>
                  cases h2; cases h3
                  simp [URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
                    Function.update_of_ne (by omega : a ≠ j)]
            | cons b bs =>
              rw [htl] at hexw; simp only [URAMStmt.seqList_cons_cons] at hexw
              cases hexw with
              | seq h1 hrest =>
                cases h1 with
                | seq h1a h1bc =>
                  cases h1a; cases h1bc with
                  | seq h1b h1c =>
                    cases h1b; cases h1c
                    have hrest' := ihr (j + 1) (by omega) (by omega) _ w' _
                      (by rw [htl]; exact hrest) a (by omega)
                    exact hrest'.trans (by
                      simp [URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
                        Function.update_of_ne (by omega : a ≠ j)])
        have hkeep := hpres (k + 1) (by omega) u3 u' t' hex' k (by omega)
        exact hkeep.trans (by
          simp [u3, u2, u1, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq])
      · exact hdone' ci (by omega)
  rcases hconsts 0 (Nat.zero_le _) s3 with ⟨s4, tc, hexc, htc, hrc, hkrc, hkmc, hnbc, hdonec⟩
  -- Phase 3: fill all relations
  let mkR : Fin L.rels.length → URAMStmt := fun ri => omvFillRelProg L Q x y skipRels shiftB ri
  have hrels : ∀ (k : ℕ) (hk : k ≤ L.rels.length) (u : URAMState BoolSemiring),
      u.nReg 0 = n →
      (∀ i j : Fin n, u.nMem 1 (i.val * n + j.val) = if M i j then 1 else 0) →
      (∀ ri : Fin L.rels.length, k ≤ ri.val → u.nMem (2 + shiftB) ri.val = 0) →
      ∃ u' t, URAMExec ops (URAMStmt.seqList (((List.finRange L.rels.length).drop k).map mkR))
          u u' t ∧
        t ≤ (L.rels.length - k) * ((4 * maxRelAr + 30) * (n * n + 1)) ∧
        u'.nReg 0 = n ∧
        (∀ reg ≥ 11, u'.nReg reg = u.nReg reg) ∧
        (∀ reg ≥ 1, u'.kReg reg = u.kReg reg) ∧
        (∀ b, b < shiftB ∨ b = 1 + shiftB ∨ b ≥ 10 + L.rels.length + shiftB →
          u'.nMem b = u.nMem b ∧ u'.kMem b = u.kMem b) ∧
        (∀ ri : Fin L.rels.length, ri.val < k →
          u'.nMem (2 + shiftB) ri.val = u.nMem (2 + shiftB) ri.val ∧
          u'.nMem (10 + ri.val + shiftB) = u.nMem (10 + ri.val + shiftB) ∧
          u'.kMem (10 + ri.val + shiftB) = u.kMem (10 + ri.val + shiftB)) ∧
        (∀ ri : Fin L.rels.length, k ≤ ri.val →
          let r := L.rels[ri]
          let ts := omvRelTuples Q x y skipRels M r
          u'.nMem (2 + shiftB) ri.val = ts.length ∧
          ∀ idx : Fin ts.length,
            u'.kMem (10 + ri.val + shiftB) idx.val = 1 ∧
            ∀ j : Fin (arity r),
              u'.nMem (10 + ri.val + shiftB) (idx.val * arity r + j.val) = (ts[idx] j).val) := by
    intro k hk
    induction hrem : L.rels.length - k generalizing k with
    | zero =>
      intro u hu0 _ _
      have hd : (List.finRange L.rels.length).drop k = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]; omega
      rw [hd, List.map_nil]
      exact ⟨u, 0, .skip u, by omega, hu0, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun ri hri => by omega⟩
    | succ rem ih =>
      intro u hu0 hMu hlen0
      have hklt : k < L.rels.length := by omega
      let rk : Fin L.rels.length := ⟨k, hklt⟩
      have hrk_val : rk.val = k := rfl
      have hd : (List.finRange L.rels.length).drop k =
          rk :: (List.finRange L.rels.length).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hklt])]; simp [rk]
      rcases omvFillRelProg_exec L Q x y skipRels shiftB hsB rk hn M u hu0 hMu
          (hlen0 rk le_rfl) with
        ⟨u1, t1, hex1, ht1, hu1_0, hr1, hkr1, hnb1, hlen_ne1, hkb1, hlen1, hdone1⟩
      have har_le : arity L.rels[rk] ≤ maxRelAr :=
        hmax _ ((L.rels_mem _).mp (List.getElem_mem rk.isLt))
      have ht1' : t1 ≤ (4 * maxRelAr + 30) * (n * n + 1) :=
        ht1.trans (Nat.mul_le_mul_right _ (by omega))
      rcases ih (k + 1) (by omega) (by omega) u1 hu1_0
          (fun i j => (congrFun (hnb1 1 (by omega) (by omega)) _).trans (hMu i j))
          (fun ri hri => (hlen_ne1 ri.val (by change ri.val ≠ k; omega)).trans
            (hlen0 ri (by omega))) with
        ⟨u2, t2, hex2, ht2, hu2_0, hr2, hkr2, hsafe2, hlt2, hge2⟩
      rw [hd, List.map_cons]
      have hseq : URAMExec ops
          (URAMStmt.seqList (mkR rk :: ((List.finRange L.rels.length).drop (k + 1)).map mkR))
          u u2 (t1 + t2) := by
        cases htail : ((List.finRange L.rels.length).drop (k + 1)).map mkR with
        | nil => rw [htail] at hex2; cases hex2; simpa  using hex1
        | cons b bs => rw [htail] at hex2; simpa  using URAMExec.seq hex1 hex2
      have hmul : (rem + 1) * ((4 * maxRelAr + 30) * (n * n + 1)) =
          rem * ((4 * maxRelAr + 30) * (n * n + 1)) + (4 * maxRelAr + 30) * (n * n + 1) :=
        Nat.succ_mul _ _
      refine ⟨u2, t1 + t2, hseq, by rw [hmul]; omega, hu2_0,
        fun reg hreg => (hr2 reg hreg).trans (hr1 reg hreg),
        fun reg hreg => (hkr2 reg hreg).trans (hkr1 reg hreg),
        fun b hb => ⟨(hsafe2 b hb).1.trans (hnb1 b (by omega) (by omega)),
          (hsafe2 b hb).2.trans (hkb1 b (by omega))⟩,
        fun ri hri => ⟨(hlt2 ri (by omega)).1.trans (hlen_ne1 ri.val (by omega)),
          (hlt2 ri (by omega)).2.1.trans (hnb1 _ (by omega) (by omega)),
          (hlt2 ri (by omega)).2.2.trans (hkb1 _ (by omega))⟩,
        fun ri hri => ?_⟩
      by_cases hrk : ri.val = k
      · have heq : ri = rk := Fin.ext hrk
        subst heq
        have hkeep := hlt2 rk (by omega)
        refine ⟨hkeep.1.trans hlen1, fun idx => ?_⟩
        rw [hkeep.2.2, hkeep.2.1]
        exact hdone1 idx
      · exact hge2 ri (by omega)
  have hs4_0 : s4.nReg 0 = n := (hrc 0 (by omega) (by omega)).trans hs3_0
  have hs4_M : ∀ i j : Fin n, s4.nMem 1 (i.val * n + j.val) = if M i j then 1 else 0 :=
    fun i j => by
      rw [hnbc 1 (by omega), hs3_nm_ne0 1 (by omega)]; exact hM i j
  have hs4_len0 : ∀ ri : Fin L.rels.length, 0 ≤ ri.val → s4.nMem (2 + shiftB) ri.val = 0 :=
    fun ri _ => by
      rw [hnbc (2 + shiftB) (by omega), hs3_nm_ne0 (2 + shiftB) (by omega)]
      exact hnm_zero (2 + shiftB) (by omega) ri.val
  rcases hrels 0 (Nat.zero_le _) s4 hs4_0 hs4_M hs4_len0 with
    ⟨σ', tr, hexr, htr, _, hr', hkr', hsafe', _, hdone_r⟩
  have hfull : URAMExec ops (omvBuildDbProg L Q x y skipRels sh shiftB) σ_init σ' ((3 + tc) + tr) :=
    seqList_append_exec
      (seqList_append_exec hex_pre (by simpa only [List.drop_zero] using hexc))
      (by simpa only [List.drop_zero] using hexr)
  have ht_tot : (3 + tc) + tr ≤
      (3 + 3 * L.consts.length + L.rels.length * (4 * maxRelAr + 30)) * (n * n + 1) := by
    rw [Nat.sub_zero] at htc htr
    have h1 : (3 + 3 * L.consts.length) * 1 ≤ (3 + 3 * L.consts.length) * (n * n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (3 + 3 * L.consts.length + L.rels.length * (4 * maxRelAr + 30)) * (n * n + 1) =
        (3 + 3 * L.consts.length) * (n * n + 1) +
        L.rels.length * ((4 * maxRelAr + 30) * (n * n + 1)) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨σ', _, hfull, ht_tot, ?_, ?_, ?_, ?_⟩
  · rw [(hsafe' 0 (Or.inl (by omega))).1, hnbc 0 (by omega)]; exact hs3_n00
  · intro b hb1 hb2
    rw [(hsafe' b (Or.inl hb2)).1, hnbc b (by omega), hs3_nm_ne0 b (by omega)]
  · intro b hb
    rw [(hsafe' b (Or.inl hb)).2, hkmc]; rfl
  · -- Prove `ParamSparseEncodes`
    refine ⟨?_, ?_, ?_⟩
    · simp only [URAMState.shiftedView_eq, Nat.zero_add]
      rw [hr' sh hsh, hrc sh (by omega) (by omega)]; exact hs3_sh
    · intro r hr0
      simp only [URAMState.shiftedView_eq]
      rw [hr' (r + sh) (by omega), hrc (r + sh) (by omega) (by omega)]
      exact hs3_hi (r + sh) (by omega) (by omega)
    · refine ⟨fun _ => rfl, fun r => ?_, fun b hb a => ?_, fun ci => ?_, fun ri => ?_⟩
      · simp only [URAMState.shiftedView_eq]
        rw [hkr' (r + sh) (by omega), hkrc]; exact hkr (r + sh)
      · simp only [URAMState.shiftedView_eq]
        have hs := hsafe' (b + shiftB) (Or.inr (Or.inr (by omega)))
        refine ⟨?_, ?_⟩
        · rw [hs.1, hnbc (b + shiftB) (by omega), hs3_nm_ne0 (b + shiftB) (by omega)]
          exact hnm_zero (b + shiftB) (by omega) a
        · rw [hs.2, hkmc]; exact hkm_zero (b + shiftB) a
      · simp only [URAMState.shiftedView_eq, omvDb_constVal]
        rw [(hsafe' (1 + shiftB) (Or.inr (Or.inl rfl))).1]
        exact hdonec ci (Nat.zero_le _)
      · let r := L.rels[ri]
        let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem ri.isLt)
        let ts := omvRelTuples Q x y skipRels M r
        have hdr := hdone_r ri (Nat.zero_le _)
        refine ⟨ts, omvRelTuples_nodup Q x y hxy skipRels M r, fun d => ?_, hdr.1, fun t => ?_⟩
        · simp only [omvDb_relVal, listToRel_apply, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false,
            Decidable.not_not]
          rfl
        · refine ⟨?_, fun j => (hdr.2 t).2 j⟩
          have hmem : ts[t] ∈ ts := List.getElem_mem t.isLt
          have hval : (omvDb Q x y skipRels M).relVal r hr ts[t] = 1 := by
            simp only [omvDb_relVal, listToRel_apply]; exact ite_eq_left hmem
          rw [hval]
          exact (hdr.2 t).1

end OMvProg

end

end Papers.arxiv_2310_04118
