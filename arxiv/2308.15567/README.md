# Certifying C Program Correctness with Respect to CH2O with VeriFast (`arXiv:2308.15567`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Stefan Wils and Bart Jacobs, *"Certifying C program correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Certifying C program correctness with respect to CH2O with VeriFast*
- **Author(s)**: Stefan Wils, Bart Jacobs
- **Copyright**: Copyright © 2023 Stefan Wils, Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15567 (`arXiv:2308.15567v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Overview

All declarations live inside `namespace Papers.arxiv_2308_15567` across the following modules:

- `Papers/arxiv_2308_15567/CoreCMem.lean`: C11 integer-rank architecture model (`Arch`, `lp64`), Core C types/type environments (`CType`, `FunSig`, `TypeEnv`, `TypeEnv.Valid`), runtime values (`Val`, `Val.Defined`), checked C11 arithmetic (`evalCUnOp`, `evalCBinOp`), and CH2O bit/tree-level heap memory (`PBit`, `MTree`, `natToBits`, `bitsToNat`, `encodeVal`, `decodeVal`, `Mem` via `trees : ℕ → Option MTree`) with derived scalar `Val`-cell view (`Mem.cells`), separation algebra, and fresh-address allocation (`Mem.exists_fresh`).
- `Papers/arxiv_2308_15567/CoreC.lean`: Core C syntax (`CExpr`, `CStmt`, `CStmt.hasLabel`, `CStmt.hasCase`, `FunEnv`, `FunEnv.Valid`, `CExprTyped`, `CStmtTyped`), small-step expression semantics (`EStep`) with nondeterministic subexpression evaluation order and sequence-point locksets (`Lockset`), expression call slots (`ExprHole`, `StmtExprSlot`), `ρ`-extended small-step statement semantics (`RCStep`, `RCStepStar`, `rcStepLTS` via `Cslib.LTS`) including `eCall0`/`eCall1` calls (`kCall`), `kIfL`/`kIfR` frames, `goto`/`findLabel`, and `switch`/`case` dispatch (`findCase`), and small-step correctness (`ch2oRsExecFuncCorrect`, `ch2oRsExecProgCorrect`).
- `Papers/arxiv_2308_15567/CoreCAxiomatic.lean`: de Bruijn list store (`CH2OStore`), shallowly embedded separation logic (`Assert`, `assertStack`), step-indexed and full axiomatic semantics (`SafeN`, `ContSafeN`, `AxStmtN`, `AxStmt`) with `(R, J, T, C)` non-local control environments, loop unrolling (`ax_loop_unroll_step`, `ax_loop_unroll`), and small-step adequacy (`ax_stmt_adequate`).
- `Papers/arxiv_2308_15567/Vfcx.lean`: finite VeriFast Cx stores (`VfcxStore`), expressions (`VfcxExpr`), statements (`VfcxStmt`, `simplifyVfStmt`), checked and mathematical expression evaluation, and shallow symbolic execution (`forZs`, `forZsSet`, `produce`, `consume`, `vfcxSymExecStmt`, `vfcxSymExecFuncCorrect`, `vfcxSymExecProgCorrect`).
- `Papers/arxiv_2308_15567/VfcxCBSem.lean`: inductive terminating big-step semantics (`VfcxExecStmt`), coinductive diverging big-step semantics via `OrderHom.gfp` (`VfcxExecInfStmt`), `cbsem` correctness (`vfcxCbsemExecFuncCorrect`, `vfcxCbsemExecProgCorrect`), symbolic execution soundness (`vfcx_symexec_exec_func_sound`, `vfcx_symexec_exec_prog_sound`), and `simplifyVfStmt_exec_iff` / `simplifyVfStmt_execInf_iff`.
- `Papers/arxiv_2308_15567/CH2OCBSem.lean`: CH2O Core C big-step expression evaluation (`UnopOk`, `BinopOk`, `CH2OEval`), terminating (`CH2OExecStmt`) and coinductive diverging (`CH2OExecInfStmt`) big-step semantics, and `ch2oCbsemExecFuncCorrect` / `ch2oCbsemExecProgCorrect`.
- `Papers/arxiv_2308_15567/Soundness.lean`: store/expression/statement relations (`StoreRel`, `ExprRelInt`, `ExprRelBool`, `StmtRel`), soundness of VeriFast `cbsem` with respect to CH2O big-step semantics (`vfcx_cbsem_to_ch2o_cbsem_exec_func`, `vfcx_cbsem_to_ch2o_cbsem_exec_prog`), soundness of CH2O big-step semantics with respect to CH2O small-step semantics (`ch2o_cbsem_to_ch2o_rs_exec_func`, `ch2o_cbsem_to_ch2o_rs_exec_prog`), and the end-to-end chain `vfcx_symexec_to_ch2o_rs_exec_prog`.
- `Papers/arxiv_2308_15567/Example.lean`: Section 2 certified `test_countdown.c` example (`countdown_ch2o_rs_correct`), certified diverging loop (`diverge_ch2o_rs_correct`), 2-parameter permuted-argument witness (`minFunc_ch2o_rs_correct`), contrast sequenced-writes witness (`seqOk_ch2o_rs_correct`), and undefined-behavior sharpness theorems (`not_ch2oRsExecProgCorrect_divZero`, `not_ch2oRsExecProgCorrect_overflow`, `not_ch2oRsExecProgCorrect_seqPoint`, `not_ch2oRsExecProgCorrect_readWriteRace`).

## Correspondence with Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2308_15567.*`) |
| :--- | :--- |
| Section 2 (`test_countdown.c`, L120–400) | `countdownVfStmt`, `countdownCh2oStmt`, `countdown_stmt_rel`, `countdown_symexec_correct`, `countdown_ch2o_rs_correct` |
| `simplify_vf_stmt` (L327) | `simplifyVfStmt`, `simplifyVfStmt_exec_iff`, `simplifyVfStmt_execInf_iff` |
| Def `def:vfcx.expr` (L412–423) | `VfcxExpr`, `VfcxUnOp`, `VfcxBinOp` |
| Def `def:vfcx.stmt` (L425–453) | `VfcxStmt` |
| Def `def:store.store` (L460–469) | `VfcxStore` |
| Def `def:vfcx_symexec.exec_func_correct` (L475–485) | `vfcxSymExecFuncCorrect` |
| Def `def:vfcx_symexec.exec_prog_correct` (L487–496) | `vfcxSymExecProgCorrect` |
| Def `def:vfcx_cbsem.exec_stmt` (L506–516) | `VfcxExecStmt`, `VfcxOutcome` |
| Def `def:vfcx_cbsem.execinf_stmt` (L518–529) | `VfcxExecInfStmt` |
| Def `def:vfcx_cbsem.exec_func_correct` (L531–551) | `vfcxCbsemExecFuncCorrect` |
| Def `def:vfcx_cbsem.exec_prog_correct` (L552–561) | `vfcxCbsemExecProgCorrect` |
| Thm `thm:vfcx_symexec__vfcx_cbsem.exec_func_sound` (L565–575) | `vfcx_symexec_exec_func_sound` |
| Thm `thm:vfcx_symexec__vfcx_cbsem.exec_prog_sound` (L577–586) | `vfcx_symexec_exec_prog_sound` |
| Def `def:ch2o_store.store` (L599–608) | `CH2OStore` |
| Def `def:ch2o_cbsem.eval` (L612–636) | `CH2OEval`, `UnopOk`, `BinopOk` |
| Def `def:ch2o_cbsem.exec_stmt` (L640–655) | `CH2OExecStmt`, `CH2OOutcome` |
| Def `def:ch2o_cbsem.execinf_stmt` (L657–666) | `CH2OExecInfStmt` |
| Def `def:ch2o_cbsem.exec_func_correct` (L668–678) | `ch2oCbsemExecFuncCorrect`, `CH2OStoreTyped` |
| Def `def:ch2o_cbsem.exec_prog_correct` (L680–689) | `ch2oCbsemExecProgCorrect` |
| Def `store_rel` (L695–704) | `StoreRel` |
| Def `def:vfcx_cbsem__ch2o_cbsem.stmt_rel` (L708–731) | `StmtRel`, `ExprRelInt`, `ExprRelBool` |
| Thm `thm:vfcx_cbsem__ch2o_cbsem.exec_func` (L734–747) | `vfcx_cbsem_to_ch2o_cbsem_exec_func` |
| Thm `thm:vfcx_cbsem__ch2o_cbsem.exec_prog` (L749–759) | `vfcx_cbsem_to_ch2o_cbsem_exec_prog` |
| Def `def:ch2o_rs.exec_func_correct` (L771–785) | `ch2oRsExecFuncCorrect`, `RCStep`, `RCStepStar` |
| Def `def:ch2o_rs.exec_prog_correct` (L786–795) | `ch2oRsExecProgCorrect` |
| Thm `thm:ch2o_cbsem__ch2o_rs.exec_func` (L797–806) | `ch2o_cbsem_to_ch2o_rs_exec_func` |
| Def `def:assert_stack` (L809–818) | `assertStack` |
| Lemma (Loop unrolling in CH2O axiomatic semantics, L820–829) | `ax_loop_unroll`, `ax_loop_unroll_step` |
| Thm `thm:ch2o_cbsem__ch2o_rs.exec_prog` (L831–840) | `ch2o_cbsem_to_ch2o_rs_exec_prog` |

## Formalization Notes

- **Self-contained CH2O Core C mechanization**: In `main.tex`, the Coq definitions and statements are included via `\lstinputlisting` references to external `.v` files from the Zenodo artifact (`10.5281/zenodo.7479859`) and Robbert Krebbers's CH2O C11 Coq development. To make this Lean 4 formalization completely self-contained and unconditionally proved under standard Lean axioms, `CoreCMem.lean`, `CoreC.lean`, and `CoreCAxiomatic.lean` formalize the C11 integer-rank model (`Arch`, `lp64`), Core C expressions/statements (`CExpr`, `CStmt`, `CExprTyped`, `CStmtTyped`), CH2O bit/tree-level heap memory (`PBit`, `MTree`, `Mem.trees`, `encodeVal`/`decodeVal`) with derived scalar `Mem.cells` lookup and indeterminate local initialization (`Val.vIndet`), small-step expression semantics (`EStep`) with nondeterministic evaluation order and sequence-point locksets (`Lockset`, `CState.lockset`), `ρ`-extended small-step statement semantics (`RCStep`) with label-aware `goto`/`findLabel` propagation (`CStmt.hasLabel`, `Focus.findLabel`, `kIfL`/`kIfR`), `switch`/`case` dispatch (`CStmt.hasCase`, `Focus.findCase`, `kSwitch`), 0- and 1-argument function calls (`eCall0`/`eCall1` inspecting `Γ`/`δ` via `kCall`), shallowly embedded separation logic (`Assert`, `assertStack`, `(R, J, T, C)` continuations), loop unrolling (`ax_loop_unroll`), and small-step adequacy (`ax_stmt_adequate`). Memory operations in `EStep`/`RCStep` read and write scalar `MTree.mVal` cells without CH2O byte-level permissions or struct/union field-offset operations, and `CExprTyped`/`CStmtTyped` omit `eCall*` because `CStmtTyped` does not carry `Γ`; both match Krebbers's semantics on the `int`-only, function-call-free VeriFast Cx fragment.
- **Set-valued function parameters (`xs : Finset String`)**: Matching `main.tex:484` (`def:vfcx_symexec.exec_func_correct`), `forZsSet`, `vfcxSymExecFuncCorrect`, and `vfcx_symexec_exec_func_sound` take parameter sets `xs : Finset String` directly.
- **Coinductive divergence via greatest fixed points**: Both diverging big-step relations (`VfcxExecInfStmt` and `CH2OExecInfStmt`) are defined as greatest fixed points (`OrderHom.gfp`) of monotone one-step generators, avoiding any extra axioms while providing standard coinduction and unfolding principles.
- **Precondition `true` on `vfcx_cbsem_to_ch2o_cbsem_exec_func`**: Because CH2O big-step and small-step function correctness (`ch2oCbsemExecFuncCorrect` / `ch2oRsExecFuncCorrect`) quantify over all well-typed initial stores without a VeriFast precondition `p`, `vfcx_cbsem_to_ch2o_cbsem_exec_func` instantiates the VeriFast precondition to `VfcxExpr.eBool true` (matching Section 2.1, `main.tex:268`).
- **Non-vacuity and sharpness**: `Example.lean` verifies the Section 2 countdown program (`countdown_ch2o_rs_correct`), a diverging loop (`diverge_ch2o_rs_correct`), a 2-parameter permuted-argument function (`minFunc_ch2o_rs_correct` with `["b", "a"] ~ ["a", "b"]` and concrete valid `TypeEnv`/`FunEnv`/`HeapStackInit`), sequenced writes (`seqOk_ch2o_rs_correct`), and negative sharpness witnesses showing that division by zero (`not_ch2oRsExecProgCorrect_divZero`), LP64 signed overflow (`not_ch2oRsExecProgCorrect_overflow`), unsequenced writes violating sequence-point locksets (`not_ch2oRsExecProgCorrect_seqPoint`, with trailing `return`), and unsequenced read-write races (`not_ch2oRsExecProgCorrect_readWriteRace`) are rejected by `ch2oRsExecProgCorrect lp64`.
