module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15567.Soundness
import Mathlib.Data.Finset.Insert

/-!
# Section 2 Certified Countdown Example and Joint Non-Vacuity / Sharpness Witnesses

This module formalizes Section 2 of Stefan Wils and Bart Jacobs, *"Certifying C program
correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`), together with
non-degenerate joint-hypothesis witnesses and negative undefined-behavior sharpness theorems.

## Main definitions

- `countdownVfStmt`, `countdownCh2oStmt`, `countdownPost`: VeriFast Cx and CH2O Core C ASTs
  of `tests/coq/test_countdown.c` (`main.tex:125-400`, Fig. 1).
- `divergeVfStmt`, `divergeCh2oStmt`: non-terminating loop (`while (1) {}`) certified UB-free.
- `minFuncVfStmt`, `minFuncCh2oStmt`: 2-parameter function (`min(a, b)`) with nontrivial
  argument permutation `["b", "a"] ~ ["a", "b"]`.
- `divZeroCh2oStmt`, `overflowCh2oStmt`, `seqPointCh2oStmt`, `readWriteRaceCh2oStmt`,
  `seqOkCh2oStmt`: well-typed C programs witnessing division-by-zero, LP64 signed-overflow,
  unsequenced write-write / read-write sequence-point UB, and sequenced write acceptance.

## Main results

- `countdown_stmt_rel`, `countdown_symexec_correct`, `countdown_ch2o_rs_correct`: full
  end-to-end certified verification of `test_countdown.c` under `lp64`.
- `diverge_ch2o_rs_correct`: UB-freedom of a diverging program via coinductive `cbsem`.
- `minFunc_ch2o_rs_correct`: joint non-vacuity of the 3 function-level soundness theorems with
  `n = 2` parameters and nontrivial `List.Perm`.
- `not_ch2oRsExecProgCorrect_divZero`, `not_ch2oRsExecProgCorrect_overflow`,
  `not_ch2oRsExecProgCorrect_seqPoint`, `not_ch2oRsExecProgCorrect_readWriteRace`,
  `seqOk_ch2o_rs_correct`: sharpness proofs confirming that UB programs (division by zero,
  LP64 signed overflow, unsequenced write-write and read-write races via sequence-point
  locksets) are rejected by `ch2oRsExecProgCorrect lp64`, while sequenced writes succeed.
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Section 2 Certified Example: `tests/coq/test_countdown.c` (`main.tex:125-400`) -/

/-- Postcondition `result == 0` for `test_countdown.c` (`main.tex:194`). -/
def countdownPost : VfcxExpr :=
  .eBinOp .eq (.eVar "result") (.eInt 0)

/-- VeriFast Cx AST of `test_countdown.c` (`main.tex:159-260`, Fig. 1):
```c
int x = 32767;
//@ invariant 0 <= x;
while (0 < x) { x = x - 1; }
return x;
``` -/
def countdownVfStmt : VfcxStmt :=
  .sLet "x" (.eInt 32767)
    (.sSeq
      (.sWhile
        (.eBinOp .lt (.eInt 0) (.eVar "x"))
        (.eBinOp .le (.eInt 0) (.eVar "x"))
        (.sAssign "x" (.eBinOp .sub (.eVar "x") (.eInt 1))))
      (.sReturn (.eVar "x")))

/-- CH2O Core C AST of `test_countdown.c` (`main.tex:339-354`). -/
def countdownCh2oStmt : CStmt :=
  .sLocal .int
    (.sComp
      (.sDo (.eAssign (.eVar 0) ((CExpr.eVal (.vInt 32767)).shift 0)))
      (.sComp
        (.sCatch
          (.sLoop
            (.sIf
              (.eBinOp .lt (.eVal (.vInt 0)) (.eLoad (.eVar 0)))
              (.sDo (.eAssign (.eVar 0)
                (.eBinOp .sub (.eLoad (.eVar 0)) (.eVal (.vInt 1)))))
              (.sThrow 0))))
        (.sReturn (some (.eLoad (.eVar 0))))))

/-- Establishing `StmtRel` between the VeriFast Cx and CH2O Core C ASTs of `test_countdown.c`
(Section 2.4.4, `main.tex:346-354`). -/
theorem countdown_stmt_rel : StmtRel [] countdownVfStmt countdownCh2oStmt := by
  refine .letStmt (by simp) .int ?_
  refine .seq ?_ (.ret (.var rfl))
  refine .whileStmt (.lt .int (.var rfl)) ?_
  exact .assign rfl (.sub (.var rfl) .int)

/-- Static typing proof that `countdownCh2oStmt` is a well-typed 0-parameter Core C body
under `lp64`. -/
theorem countdown_typed : CStmtTyped lp64 0 countdownCh2oStmt := by
  unfold countdownCh2oStmt
  rw [CExpr.shift_eVal]
  refine .localInt (.comp (.doExpr (.assignVar (by omega) (.val ?_))) ?_)
  · rw [lp64_inRange_iff]; omega
  · refine .comp (.catchStmt (.loop (.ifStmt ?_ ?_ .throw))) (.ret (.loadVar (by omega)))
    · exact .binOp (.val (lp64.inRange_zero)) (.loadVar (by omega))
    · exact .doExpr (.assignVar (by omega)
        (.binOp (.loadVar (by omega)) (.val (lp64.inRange_one))))

/-- Discharging the Symbolic Execution Proposition (SEP) for `test_countdown.c` under `lp64`
(Section 2.4.5, `main.tex:387-399`, mirroring Figure 1). -/
theorem countdown_symexec_correct :
    vfcxSymExecProgCorrect lp64 countdownVfStmt countdownPost := by
  rw [vfcxSymExecProgCorrect_iff]
  unfold countdownVfStmt countdownPost
  rw [vfcxSymExecStmt_let]
  have h32767 : lp64.inRange 32767 := (lp64_inRange_iff _).mpr ⟨by omega, by omega⟩
  refine ⟨by simp, 32767, by simp [h32767], ?_⟩
  rw [vfcxSymExecStmt_seq, vfcxSymExecStmt_while]
  refine ⟨?_, ?_⟩
  · rw [vfcxEvalProp_le]
    exact ⟨0, 32767, vfcxEvalMathInt_eInt _ 0, by simp, by omega⟩
  · rw [modVars_assign, forZsInDom_cons]
    have hxdom : "x" ∈ (VfcxStore.empty.insert "x" 32767).dom := by simp
    simp only [hxdom, ↓reduceIte]
    intro ς hς
    rw [forZsInDom_nil]
    have hςb : -2147483648 ≤ ς ∧ ς ≤ 2147483647 := (lp64_inRange_iff ς).mp hς
    intro hinv
    rw [vfcxEvalProp_le] at hinv
    rcases hinv with ⟨z1, z2, hz1, hz2, hle⟩
    simp only [vfcxEvalMathInt_eInt, Option.some.injEq] at hz1
    simp only [vfcxEvalMathInt_eVar, VfcxStore.lookup_insert_self, Option.some.injEq] at hz2
    subst hz1 hz2
    refine ⟨decide (0 < ς), ?_, ?_, ?_⟩
    · simp [lp64.inRange_zero, hς]
    · intro htrue
      have hpos : 0 < ς := of_decide_eq_true htrue
      rw [vfcxSymExecStmt_assign]
      refine ⟨by simp, ς - 1, ?_, ?_⟩
      · simp only [vfcxEvalInt_eBinOp_sub, vfcxEvalInt_eVar, VfcxStore.lookup_insert_self,
          hς, ↓reduceIte, vfcxEvalInt_eInt, lp64.inRange_one]
        exact evalCBinOp_sub_of_inRange hς lp64.inRange_one
          ((lp64_inRange_iff _).mpr ⟨by omega, by omega⟩)
      · rw [vfcxEvalProp_le]
        exact ⟨0, ς - 1, vfcxEvalMathInt_eInt _ 0, by simp, by omega⟩
    · intro hfalse
      have hle0 : ¬ (0 < ς) := of_decide_eq_false hfalse
      rw [vfcxSymExecStmt_return]
      refine ⟨ς, by simp [hς], ?_⟩
      rw [vfcxEvalProp_eq]
      exact ⟨ς, 0, by simp, vfcxEvalMathInt_eInt _ 0, by omega⟩

/-- **Certified End-to-End Correctness of `test_countdown.c`** (Section 2.4.5,
`main.tex:356-399`): proved by applying the three soundness theorems in reverse. -/
theorem countdown_ch2o_rs_correct : ch2oRsExecProgCorrect lp64 countdownCh2oStmt := by
  apply ch2o_cbsem_to_ch2o_rs_exec_prog lp64 countdownCh2oStmt
  apply vfcx_cbsem_to_ch2o_cbsem_exec_prog lp64 countdownVfStmt countdownPost countdownCh2oStmt
    countdown_stmt_rel
  exact vfcx_symexec_exec_prog_sound lp64 countdownVfStmt countdownPost countdown_symexec_correct

/-! ### Non-Terminating Program Certificate (`while (1) {}`) -/

/-- Diverging VeriFast Cx loop `while (true) {}` with loop invariant `true`. -/
def divergeVfStmt : VfcxStmt :=
  .sWhile (.eBool true) (.eBool true) .sSkip

/-- Corresponding CH2O Core C loop `catch (loop (if 1 then skip else throw 0))`. -/
def divergeCh2oStmt : CStmt :=
  .sCatch (.sLoop (.sIf (.eVal (.vInt 1)) .sSkip (.sThrow 0)))

/-- `StmtRel` witness for the diverging loop. -/
theorem diverge_stmt_rel : StmtRel [] divergeVfStmt divergeCh2oStmt :=
  .whileStmt .boolTrue .skip

/-- Symbolic execution accepts the diverging loop as UB-free. -/
theorem diverge_symexec_correct :
    vfcxSymExecProgCorrect lp64 divergeVfStmt (.eBool true) := by
  rw [vfcxSymExecProgCorrect_iff]
  unfold divergeVfStmt
  rw [vfcxSymExecStmt_while]
  refine ⟨by simp, ?_⟩
  rw [modVars_skip, forZsInDom_nil]
  intro _
  refine ⟨true, vfcxEvalBool_eBool _ _ _, ?_, fun h => by cases h⟩
  intro _
  rw [vfcxSymExecStmt_skip]
  simp

/-- Certified CH2O small-step UB-freedom of the diverging loop (`while (1) {}`). -/
theorem diverge_ch2o_rs_correct : ch2oRsExecProgCorrect lp64 divergeCh2oStmt :=
  vfcx_symexec_to_ch2o_rs_exec_prog lp64 divergeVfStmt (.eBool true) divergeCh2oStmt
    diverge_stmt_rel diverge_symexec_correct

/-! ### Multi-Parameter Joint Non-Vacuity Witness (`n = 2`, Nontrivial Permutation) -/

/-- VeriFast Cx 2-parameter function body computing `min(a, b)` (`if (a < b) return a; else
return b;`). -/
def minFuncVfStmt : VfcxStmt :=
  .sIf (.eBinOp .lt (.eVar "a") (.eVar "b")) (.sReturn (.eVar "a")) (.sReturn (.eVar "b"))

/-- CH2O Core C 2-parameter function body with parameter order `["b", "a"]` (so `"b"` is index 0
and `"a"` is index 1). -/
def minFuncCh2oStmt : CStmt :=
  .sIf (.eBinOp .lt (.eLoad (.eVar 1)) (.eLoad (.eVar 0)))
    (.sReturn (some (.eLoad (.eVar 1))))
    (.sReturn (some (.eLoad (.eVar 0))))

/-- Permutational equivalence `["b", "a"] ~ ({"a", "b"} : Finset String).toList`. -/
theorem minFunc_perm : ["b", "a"].Perm (["a", "b"].toFinset.toList) := by
  have h1 : ["b", "a"].Perm ["a", "b"] := List.Perm.swap "a" "b" []
  have h2 : ["a", "b"].Nodup := by decide
  have h3 : ["a", "b"].Perm (["a", "b"].toFinset.toList) := by
    refine (List.perm_ext_iff_of_nodup h2 (Finset.nodup_toList _)).mpr ?_
    intro x
    simp
  exact h1.trans h3

/-- `StmtRel` witness for the 2-parameter `min` function under permuted stack `["b", "a"]`. -/
theorem minFunc_stmt_rel : StmtRel ["b", "a"] minFuncVfStmt minFuncCh2oStmt :=
  .ifStmt (.lt (.var rfl) (.var rfl)) (.ret (.var rfl)) (.ret (.var rfl))

/-- Symbolic execution correctness of the 2-parameter `min` function under `lp64`. -/
theorem minFunc_symexec_correct :
    vfcxSymExecFuncCorrect lp64 ["a", "b"].toFinset (.eBool true) minFuncVfStmt (.eBool true) := by
  rw [vfcxSymExecFuncCorrect_iff]
  refine forZsSet_of_forall (VfcxStore.wb_empty lp64) fun σ hwb _ hdom _ => ?_
  obtain ⟨za, hza⟩ := VfcxStore.lookup_of_mem_dom (hdom "a" (by simp))
  obtain ⟨zb, hzb⟩ := VfcxStore.lookup_of_mem_dom (hdom "b" (by simp))
  have har := hwb.inRange hza
  have hbr := hwb.inRange hzb
  unfold minFuncVfStmt
  rw [vfcxSymExecStmt_if]
  refine ⟨decide (za < zb), ?_, ?_, ?_⟩
  · simp [hza, hzb, har, hbr]
  · intro _
    rw [vfcxSymExecStmt_return]
    exact ⟨za, by simp [hza, har], by simp⟩
  · intro _
    rw [vfcxSymExecStmt_return]
    exact ⟨zb, by simp [hzb, hbr], by simp⟩

/-- Joint end-to-end correctness of the 2-parameter `min` function exercising all three
function-level soundness theorems (`vfcx_symexec_exec_func_sound`,
`vfcx_cbsem_to_ch2o_cbsem_exec_func`, `ch2o_cbsem_to_ch2o_rs_exec_func`). -/
theorem minFunc_ch2o_rs_correct : ch2oRsExecFuncCorrect lp64 2 minFuncCh2oStmt := by
  have hcb : vfcxCbsemExecFuncCorrect lp64 ["a", "b"].toFinset (.eBool true) minFuncVfStmt
      (.eBool true) :=
    vfcx_symexec_exec_func_sound lp64 ["a", "b"].toFinset (.eBool true) minFuncVfStmt (.eBool true)
      minFunc_symexec_correct
  have hch2o : ch2oCbsemExecFuncCorrect lp64 ["b", "a"].length minFuncCh2oStmt :=
    vfcx_cbsem_to_ch2o_cbsem_exec_func lp64 ["a", "b"].toFinset ["b", "a"] minFuncVfStmt
      (.eBool true) minFuncCh2oStmt minFunc_perm minFunc_stmt_rel hcb
  exact ch2o_cbsem_to_ch2o_rs_exec_func lp64 2 minFuncCh2oStmt hch2o

/-- Non-empty valid type environment declaring `main` and `min`. -/
def exampleTypeEnv : TypeEnv where
  compounds := fun _ => none
  funs
    | "main" => some ⟨[], .int⟩
    | "min" => some ⟨[.int, .int], .int⟩
    | _ => none

/-- Non-empty valid function environment containing `countdownCh2oStmt` and `minFuncCh2oStmt`. -/
def exampleFunEnv : FunEnv
  | "main" => some countdownCh2oStmt
  | "min" => some minFuncCh2oStmt
  | _ => none

/-- `exampleTypeEnv` is valid (`✓ Γ`). -/
theorem exampleTypeEnv_valid : exampleTypeEnv.Valid :=
  TypeEnv.Valid.of_forall fun _ _ h => by simp [exampleTypeEnv] at h

/-- `minFuncCh2oStmt` is well-typed with 2 `int` parameters under `lp64`. -/
theorem minFunc_typed : CStmtTyped lp64 2 minFuncCh2oStmt :=
  .ifStmt (.binOp (.loadVar (by omega)) (.loadVar (by omega)))
    (.ret (.loadVar (by omega))) (.ret (.loadVar (by omega)))

/-- `exampleFunEnv` is valid under `exampleTypeEnv` (`Γ ⊢ δ`). -/
theorem exampleFunEnv_valid : exampleFunEnv.Valid lp64 exampleTypeEnv := by
  refine FunEnv.Valid.of_forall fun f s hf => ?_
  unfold exampleFunEnv at hf
  split at hf
  · cases hf
    exact ⟨⟨[], .int⟩, rfl, countdown_typed⟩
  · cases hf
    exact ⟨⟨[.int, .int], .int⟩, rfl, minFunc_typed⟩
  · cases hf

/-- Concrete 2-variable heap initialization witness for `HeapStackInit lp64 2`. -/
theorem heapStackInit_two_witness :
    HeapStackInit lp64 2 [10, 20]
      ((Mem.empty.insert 10 (.vInt 42)).insert 20 (.vInt (-7))) := by
  refine HeapStackInit.of_parts rfl (by decide) ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨42, ?_, (lp64_inRange_iff 42).mpr ⟨by omega, by omega⟩⟩
    rw [Mem.cells_insert_of_ne _ (by decide), Mem.cells_insert_self]
  · refine ⟨-7, Mem.cells_insert_self _ _ _, (lp64_inRange_iff (-7)).mpr ⟨by omega, by omega⟩⟩

/-! ### Sharpness Witnesses: Undefined Behavior Programs Are Rejected -/

/-- Well-typed Core C program performing division by zero (`return 1 / 0;`). -/
def divZeroCh2oStmt : CStmt :=
  .sReturn (some (.eBinOp .div (.eVal (.vInt 1)) (.eVal (.vInt 0))))

/-- `divZeroCh2oStmt` is statically well-typed under `lp64`. -/
theorem divZero_typed : CStmtTyped lp64 0 divZeroCh2oStmt :=
  .ret (.binOp (.val lp64.inRange_one) (.val lp64.inRange_zero))

/-- Sharpness witness: division by zero gets stuck immediately in `RCStep`, so
`divZeroCh2oStmt` is **not** `ch2oRsExecProgCorrect lp64`. -/
theorem not_ch2oRsExecProgCorrect_divZero : ¬ ch2oRsExecProgCorrect lp64 divZeroCh2oStmt := by
  intro hcorr
  rw [ch2oRsExecProgCorrect_iff] at hcorr
  have hres := hcorr TypeEnv.empty FunEnv.empty Mem.empty TypeEnv.valid_empty
    (FunEnv.valid_empty lp64 TypeEnv.empty) divZero_typed
    (CState.init divZeroCh2oStmt Mem.empty) Relation.ReflTransGen.refl
  rcases hres with ⟨S', hstep⟩ | ⟨z, m, _, heq⟩
  · rw [CState.init_eq] at hstep
    cases hstep with
    | retExpr he =>
      cases he with
      | binOpCongrL h => exact not_eStep_eVal _ _ _ _ _ _ _ _ h
      | binOpCongrR h => exact not_eStep_eVal _ _ _ _ _ _ _ _ h
      | binOpVal hcb => simp [evalCBinOp_div_zero] at hcb
    | call0 _ hΓ _ _ => simp at hΓ
    | call1 _ hΓ _ _ _ _ => simp at hΓ
  · rw [CState.init_eq, CState.retVal_eq] at heq
    cases heq

/-- Well-typed Core C program exhibiting signed integer overflow (`return 2147483647 + 1;`)
under `lp64`. -/
def overflowCh2oStmt : CStmt :=
  .sReturn (some (.eBinOp .add (.eVal (.vInt 2147483647)) (.eVal (.vInt 1))))

/-- `overflowCh2oStmt` is statically well-typed under `lp64`. -/
theorem overflow_typed : CStmtTyped lp64 0 overflowCh2oStmt :=
  .ret (.binOp (.val ((lp64_inRange_iff 2147483647).mpr ⟨by omega, by omega⟩))
    (.val lp64.inRange_one))

/-- Sharpness witness: LP64 signed overflow (`2147483647 + 1`) gets stuck in `RCStep`, so
`overflowCh2oStmt` is **not** `ch2oRsExecProgCorrect lp64`. -/
theorem not_ch2oRsExecProgCorrect_overflow : ¬ ch2oRsExecProgCorrect lp64 overflowCh2oStmt := by
  intro hcorr
  rw [ch2oRsExecProgCorrect_iff] at hcorr
  have hres := hcorr TypeEnv.empty FunEnv.empty Mem.empty TypeEnv.valid_empty
    (FunEnv.valid_empty lp64 TypeEnv.empty) overflow_typed
    (CState.init overflowCh2oStmt Mem.empty) Relation.ReflTransGen.refl
  rcases hres with ⟨S', hstep⟩ | ⟨z, m, _, heq⟩
  · rw [CState.init_eq] at hstep
    cases hstep with
    | retExpr he =>
      cases he with
      | binOpCongrL h => exact not_eStep_eVal _ _ _ _ _ _ _ _ h
      | binOpCongrR h => exact not_eStep_eVal _ _ _ _ _ _ _ _ h
      | binOpVal hcb =>
        have hnot : ¬ lp64.inRange (2147483647 + 1) := by rw [lp64_inRange_iff]; omega
        simp [evalCBinOp_add_of_not_inRange hnot] at hcb
    | call0 _ hΓ _ _ => simp at hΓ
    | call1 _ hΓ _ _ _ _ => simp at hΓ
  · rw [CState.init_eq, CState.retVal_eq] at heq
    cases heq

/-- Well-typed Core C program performing two unsequenced writes to the same local variable
followed by a valid return (`int x; (x = 1) + (x = 2); return x;`), violating C11
sequence-point rules. -/
def seqPointCh2oStmt : CStmt :=
  .sLocal .int
    (.sComp
      (.sDo (.eBinOp .add
        (.eAssign (.eVar 0) (.eVal (.vInt 1)))
        (.eAssign (.eVar 0) (.eVal (.vInt 2)))))
      (.sReturn (some (.eLoad (.eVar 0)))))

/-- `seqPointCh2oStmt` is statically well-typed under `lp64`. -/
theorem seqPoint_typed : CStmtTyped lp64 0 seqPointCh2oStmt :=
  .localInt (.comp
    (.doExpr (.binOp
      (.assignVar (by omega) (.val lp64.inRange_one))
      (.assignVar (by omega) (.val ((lp64_inRange_iff 2).mpr ⟨by omega, by omega⟩)))))
    (.ret (.loadVar (by omega))))

/-- Sharpness witness: unsequenced writes `(x = 1) + (x = 2)` get stuck on the second write
strictly because `x`'s address is in `CState.lockset`, so `seqPointCh2oStmt` is **not**
`ch2oRsExecProgCorrect lp64`. -/
theorem not_ch2oRsExecProgCorrect_seqPoint : ¬ ch2oRsExecProgCorrect lp64 seqPointCh2oStmt := by
  intro hcorr
  rw [ch2oRsExecProgCorrect_iff] at hcorr
  let sBody := CStmt.sDo (.eBinOp .add
    (.eAssign (.eVar 0) (.eVal (.vInt 1)))
    (.eAssign (.eVar 0) (.eVal (.vInt 2))))
  let sRet := CStmt.sReturn (some (.eLoad (.eVar 0)))
  let k : StmtCtx := [.kCompL sBody sRet, .kLocal 0 .int]
  let m0 : Mem := Mem.empty.insert 0 .vIndet
  let m1 : Mem := m0.insert 0 (.vInt 1)
  have hstep1 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      (CState.init seqPointCh2oStmt Mem.empty)
      ⟨[.kLocal 0 .int], .down (.sComp sBody sRet), m0, ∅⟩ := by
    rw [CState.init_eq]
    exact RCStep.localDown (Mem.trees_empty 0)
  have hstep2 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kLocal 0 .int], .down (.sComp sBody sRet), m0, ∅⟩ ⟨k, .down sBody, m0, ∅⟩ :=
    RCStep.compDown
  have hstep3 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨k, .down sBody, m0, ∅⟩
      ⟨k, .down (.sDo (.eBinOp .add
        (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 1)))
        (.eAssign (.eVar 0) (.eVal (.vInt 2))))), m0, ∅⟩ :=
    RCStep.doExpr (.binOpCongrL (.assignL (.var (by simp [k]))))
  have hstep4 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨k, .down (.sDo (.eBinOp .add
        (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 1)))
        (.eAssign (.eVar 0) (.eVal (.vInt 2))))), m0, ∅⟩
      ⟨k, .down (.sDo (.eBinOp .add
        (.eVal (.vInt 1))
        (.eAssign (.eVar 0) (.eVal (.vInt 2))))), m1, insert 0 ∅⟩ :=
    RCStep.doExpr (.binOpCongrL (.assignVal (by simp) (by simp [m0])
      (Val.defined_vInt.mpr lp64.inRange_one)))
  have hstep5 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨k, .down (.sDo (.eBinOp .add
        (.eVal (.vInt 1))
        (.eAssign (.eVar 0) (.eVal (.vInt 2))))), m1, insert 0 ∅⟩
      ⟨k, .down (.sDo (.eBinOp .add
        (.eVal (.vInt 1))
        (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 2))))), m1, insert 0 ∅⟩ :=
    RCStep.doExpr (.binOpCongrR (.assignL (.var (by simp [k]))))
  have hstar : RCStepStar lp64 TypeEnv.empty FunEnv.empty []
      (CState.init seqPointCh2oStmt Mem.empty)
      ⟨k, .down (.sDo (.eBinOp .add
        (.eVal (.vInt 1))
        (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 2))))), m1, insert 0 ∅⟩ :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2)
          hstep3) hstep4) hstep5
  have hres := hcorr TypeEnv.empty FunEnv.empty Mem.empty TypeEnv.valid_empty
    (FunEnv.valid_empty lp64 TypeEnv.empty) seqPoint_typed _ hstar
  dsimp only [k] at hres
  rcases hres with ⟨S', hstep⟩ | ⟨z, m, _, heq⟩
  · cases hstep with
    | doExpr he =>
      cases he with
      | binOpCongrL hl => exact not_eStep_eVal _ _ _ _ _ _ _ _ hl
      | binOpCongrR hr =>
        cases hr with
        | assignL hl => exact not_eStep_eVal _ _ _ _ _ _ _ _ hl
        | assignR hr' => exact not_eStep_eVal _ _ _ _ _ _ _ _ hr'
        | assignVal hnotin => exact hnotin (Finset.mem_insert_self 0 ∅)
    | call0 _ hΓ _ _ => simp at hΓ
    | call1 _ hΓ _ _ _ _ => simp at hΓ
  · rw [CState.retVal_eq] at heq
    cases heq

/-- Well-typed Core C program performing an unsequenced read-write race
(`int x = 0; return x + (x = 1);`), violating C11 sequence-point rules under nondeterministic
subexpression evaluation order. -/
def readWriteRaceCh2oStmt : CStmt :=
  .sLocal .int
    (.sComp
      (.sDo (.eAssign (.eVar 0) (.eVal (.vInt 0))))
      (.sReturn (some (.eBinOp .add
        (.eLoad (.eVar 0))
        (.eAssign (.eVar 0) (.eVal (.vInt 1)))))))

/-- `readWriteRaceCh2oStmt` is statically well-typed under `lp64`. -/
theorem readWriteRace_typed : CStmtTyped lp64 0 readWriteRaceCh2oStmt :=
  .localInt (.comp
    (.doExpr (.assignVar (by omega) (.val lp64.inRange_zero)))
    (.ret (.binOp (.loadVar (by omega)) (.assignVar (by omega) (.val lp64.inRange_one)))))

/-- Sharpness witness: an unsequenced read-write race `return x + (x = 1)` gets stuck when
the RHS write executes first and locks `x`, so `readWriteRaceCh2oStmt` is **not**
`ch2oRsExecProgCorrect lp64`. -/
theorem not_ch2oRsExecProgCorrect_readWriteRace :
    ¬ ch2oRsExecProgCorrect lp64 readWriteRaceCh2oStmt := by
  intro hcorr
  rw [ch2oRsExecProgCorrect_iff] at hcorr
  let sInit := CStmt.sDo (.eAssign (.eVar 0) (.eVal (.vInt 0)))
  let eRet := CExpr.eBinOp .add (.eLoad (.eVar 0)) (.eAssign (.eVar 0) (.eVal (.vInt 1)))
  let sRet := CStmt.sReturn (some eRet)
  let m0 : Mem := Mem.empty.insert 0 .vIndet
  let m1 : Mem := m0.insert 0 (.vInt 0)
  let m2 : Mem := m1.insert 0 (.vInt 1)
  have hs1 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      (CState.init readWriteRaceCh2oStmt Mem.empty)
      ⟨[.kLocal 0 .int], .down (.sComp sInit sRet), m0, ∅⟩ := by
    rw [CState.init_eq]
    exact RCStep.localDown (Mem.trees_empty 0)
  have hs2 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kLocal 0 .int], .down (.sComp sInit sRet), m0, ∅⟩
      ⟨[.kCompL sInit sRet, .kLocal 0 .int], .down sInit, m0, ∅⟩ :=
    RCStep.compDown
  have hs3 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kCompL sInit sRet, .kLocal 0 .int], .down sInit, m0, ∅⟩
      ⟨[.kCompL sInit sRet, .kLocal 0 .int],
        .down (.sDo (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 0)))), m0, ∅⟩ :=
    RCStep.doExpr (.assignL (.var (by simp)))
  have hs4 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kCompL sInit sRet, .kLocal 0 .int],
        .down (.sDo (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 0)))), m0, ∅⟩
      ⟨[.kCompL sInit sRet, .kLocal 0 .int], .down (.sDo (.eVal (.vInt 0))), m1, insert 0 ∅⟩ :=
    RCStep.doExpr (.assignVal (by simp) (by simp [m0]) (Val.defined_vInt.mpr lp64.inRange_zero))
  have hs5 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kCompL sInit sRet, .kLocal 0 .int], .down (.sDo (.eVal (.vInt 0))), m1, insert 0 ∅⟩
      ⟨[.kCompL sInit sRet, .kLocal 0 .int], .up, m1, ∅⟩ :=
    RCStep.doVal
  have hs6 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kCompL sInit sRet, .kLocal 0 .int], .up, m1, ∅⟩
      ⟨[.kCompR sInit sRet, .kLocal 0 .int], .down sRet, m1, ∅⟩ :=
    RCStep.compLUp
  have hs7 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kCompR sInit sRet, .kLocal 0 .int], .down sRet, m1, ∅⟩
      ⟨[.kCompR sInit sRet, .kLocal 0 .int],
        .down (.sReturn (some (.eBinOp .add (.eLoad (.eVar 0))
          (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 1)))))), m1, ∅⟩ :=
    RCStep.retExpr (.binOpCongrR (.assignL (.var (by simp))))
  have hs8 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kCompR sInit sRet, .kLocal 0 .int],
        .down (.sReturn (some (.eBinOp .add (.eLoad (.eVar 0))
          (.eAssign (.eVal (.vPtr 0)) (.eVal (.vInt 1)))))), m1, ∅⟩
      ⟨[.kCompR sInit sRet, .kLocal 0 .int],
        .down (.sReturn (some (.eBinOp .add (.eLoad (.eVar 0)) (.eVal (.vInt 1))))),
        m2, insert 0 ∅⟩ :=
    RCStep.retExpr (.binOpCongrR (.assignVal (by simp) (by simp [m1, m0])
      (Val.defined_vInt.mpr lp64.inRange_one)))
  have hs9 : RCStep lp64 TypeEnv.empty FunEnv.empty []
      ⟨[.kCompR sInit sRet, .kLocal 0 .int],
        .down (.sReturn (some (.eBinOp .add (.eLoad (.eVar 0)) (.eVal (.vInt 1))))),
        m2, insert 0 ∅⟩
      ⟨[.kCompR sInit sRet, .kLocal 0 .int],
        .down (.sReturn (some (.eBinOp .add (.eLoad (.eVal (.vPtr 0))) (.eVal (.vInt 1))))),
        m2, insert 0 ∅⟩ :=
    RCStep.retExpr (.binOpCongrL (.loadCongr (.var (by simp))))
  have hstar : RCStepStar lp64 TypeEnv.empty FunEnv.empty []
      (CState.init readWriteRaceCh2oStmt Mem.empty)
      ⟨[.kCompR sInit sRet, .kLocal 0 .int],
        .down (.sReturn (some (.eBinOp .add (.eLoad (.eVal (.vPtr 0))) (.eVal (.vInt 1))))),
        m2, insert 0 ∅⟩ :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail
              (Relation.ReflTransGen.tail
                (Relation.ReflTransGen.tail
                  (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hs1) hs2)
                  hs3) hs4) hs5) hs6) hs7) hs8) hs9
  have hres := hcorr TypeEnv.empty FunEnv.empty Mem.empty TypeEnv.valid_empty
    (FunEnv.valid_empty lp64 TypeEnv.empty) readWriteRace_typed _ hstar
  rcases hres with ⟨S', hstep⟩ | ⟨z, m, _, heq⟩
  · cases hstep with
    | retExpr he =>
      cases he with
      | binOpCongrL hl =>
        cases hl with
        | loadCongr hptr => exact not_eStep_eVal _ _ _ _ _ _ _ _ hptr
        | loadVal hnotin => exact hnotin (Finset.mem_insert_self 0 ∅)
      | binOpCongrR hr => exact not_eStep_eVal _ _ _ _ _ _ _ _ hr
    | call0 _ hΓ _ _ => simp at hΓ
    | call1 _ hΓ _ _ _ _ => simp at hΓ
  · rw [CState.retVal_eq] at heq
    cases heq

/-- Contrast witness in VeriFast Cx: sequenced writes (`int x = 1; x = 2; return x;`). -/
def seqOkVfStmt : VfcxStmt :=
  .sLet "x" (.eInt 1) (.sSeq (.sAssign "x" (.eInt 2)) (.sReturn (.eVar "x")))

/-- Contrast witness in CH2O Core C: sequenced writes (`int x = 1; x = 2; return x;`). -/
def seqOkCh2oStmt : CStmt :=
  .sLocal .int
    (.sComp
      (.sDo (.eAssign (.eVar 0) ((CExpr.eVal (.vInt 1)).shift 0)))
      (.sComp
        (.sDo (.eAssign (.eVar 0) (.eVal (.vInt 2))))
        (.sReturn (some (.eLoad (.eVar 0))))))

/-- `seqOkVfStmt` and `seqOkCh2oStmt` are related by `StmtRel`. -/
theorem seqOk_stmt_rel : StmtRel [] seqOkVfStmt seqOkCh2oStmt := by
  refine .letStmt (by simp) .int ?_
  exact .seq (.assign rfl .int) (.ret (.var rfl))

/-- `seqOkCh2oStmt` is statically well-typed under `lp64`. -/
theorem seqOk_typed : CStmtTyped lp64 0 seqOkCh2oStmt := by
  unfold seqOkCh2oStmt
  rw [CExpr.shift_eVal]
  exact .localInt (.comp
    (.doExpr (.assignVar (by omega) (.val lp64.inRange_one)))
    (.comp
      (.doExpr (.assignVar (by omega) (.val ((lp64_inRange_iff 2).mpr ⟨by omega, by omega⟩))))
      (.ret (.loadVar (by omega)))))

/-- Symbolic execution succeeds on `seqOkVfStmt` with trivial postcondition `true`. -/
theorem seqOk_symexec_correct :
    vfcxSymExecProgCorrect lp64 seqOkVfStmt (.eBool true) := by
  rw [vfcxSymExecProgCorrect_iff]
  unfold seqOkVfStmt
  rw [vfcxSymExecStmt_let]
  refine ⟨by simp, 1, by simp [lp64.inRange_one], ?_⟩
  rw [vfcxSymExecStmt_seq, vfcxSymExecStmt_assign]
  have h2 : lp64.inRange 2 := (lp64_inRange_iff 2).mpr ⟨by omega, by omega⟩
  refine ⟨by simp, 2, by simp [h2], ?_⟩
  rw [vfcxSymExecStmt_return]
  exact ⟨2, by simp [h2], by simp⟩

/-- Sequenced writes (`int x = 1; x = 2; return x;`) satisfy `ch2oRsExecProgCorrect lp64`. -/
theorem seqOk_ch2o_rs_correct : ch2oRsExecProgCorrect lp64 seqOkCh2oStmt :=
  vfcx_symexec_to_ch2o_rs_exec_prog lp64 seqOkVfStmt (.eBool true) seqOkCh2oStmt
    seqOk_stmt_rel seqOk_symexec_correct

end Papers.arxiv_2308_15567
