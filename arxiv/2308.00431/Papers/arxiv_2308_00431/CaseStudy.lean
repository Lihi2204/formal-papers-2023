module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Coward, Emiliano Morini, Bryan Tan,
   Theo Drane, George Constantinides, "Datapath Verification via Word-Level E-Graph Rewriting",
   arXiv:2308.00431, https://arxiv.org/abs/2308.00431. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.List.IsChainFromTo
public import Papers.arxiv_2308_00431.BitwidthRewrites
public import Papers.arxiv_2308_00431.Defs
public import Papers.arxiv_2308_00431.Extraction
public import Papers.arxiv_2308_00431.IntervalAnalysis
public import Papers.arxiv_2308_00431.Waterfall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verilog Case Study, Denormal Mantissas, and Non-Vacuity Witnesses (`arXiv:2308.00431`)

This module formalizes the motivational Verilog equivalence-checking example of Figure 1
(`main.tex:104-148`) and Section 4 (`main.tex:462-501`), including:
1. Exact 16-bit / 4-bit / 31-bit / 32-bit / 5-bit / 63-bit Verilog designs `spec` and `impl`
   (`fig:orig_verilog`, `fig:opt_verilog`), both directly on `BitVec` and in `RTLExpr`.
2. The three-step word-level rewrite waterfall (`Unmerge Left-Shift`, `Left-Shift Mult`,
   `Left-Shift Mult`, `main.tex:492-497`) plus standardized 63-bitwidth intermediate lifting
   (`main.tex:499`), proved via `waterfall_sound` and our exact bitwidth rewrite theorems.
3. The arbitrary-bitwidth generalization `renorm_mul_equiv_general` and the denormal
   floating-point mantissa renormalization identity (`main.tex:482-486`).
4. An unconditional non-degenerate joint-hypothesis non-vacuity witness
   `nonvacuity_caseStudy_egraph_ilp` inhabiting `EGraph.SemanticallySound`,
   `EGraph.IsMinimalExtraction`, `EGraph.coloring_partition`, and strict ILP objective preference
   on a 6-class, 7-node e-graph over concrete `BitVec 63` datapath values.

## Main results

- `Papers.arxiv_2308_00431.caseStudy_waterfall_chain`,
  `Papers.arxiv_2308_00431.caseStudy_expr_equiv`,
  `Papers.arxiv_2308_00431.caseStudy_verilog_equiv`: end-to-end equivalence of Figure 1's
  `spec` and `impl` Verilog designs via the Section 4 word-level rewrite waterfall
  (`main.tex:104-148, 492-497`).
- `Papers.arxiv_2308_00431.renorm_mul_equiv_general`: arbitrary-bitwidth generalization of the
  renormalization-multiplication commutation identity.
- `Papers.arxiv_2308_00431.denormal_mantissa_product_nat`,
  `Papers.arxiv_2308_00431.denormal_mantissa_verilog_equiv`: denormal floating-point mantissa
  renormalization equivalence (`main.tex:482-486`).
- `Papers.arxiv_2308_00431.nonvacuity_caseStudy_egraph_ilp`: unconditional non-degenerate
  joint-hypothesis witness for e-graph semantic soundness, coloring partition, minimal acyclic
  ILP extraction, and strict lexicographic objective preference.
-/

public section

namespace Papers.arxiv_2308_00431

section VerilogCaseStudy

/-- Primary input signals of the Figure 1 Verilog designs (`main.tex:109-140`). -/
inductive CaseVar : Type
  /-- 16-bit unsigned input `A` (`input [15:0] A`). -/
  | A
  /-- 16-bit unsigned input `B` (`input [15:0] B`). -/
  | B
  /-- 4-bit unsigned shift input `M` (`input [3:0] M`). -/
  | M
  /-- 4-bit unsigned shift input `N` (`input [3:0] N`). -/
  | N
  deriving DecidableEq, Repr

/-- Bitwidth assignment of the Figure 1 primary inputs (`main.tex:110-111, 130-131`). -/
@[expose] def caseWidth : CaseVar → ℕ
  | .A => 16
  | .B => 16
  | .M => 4
  | .N => 4

/-- Specification circuit `spec(A, B, M, N)` from Figure 1a (`main.tex:109-119`):
`D = A << M` (31-bit), `E = B << N` (31-bit), `O = D * E` (63-bit). -/
@[expose] def specCircuit (A B : BitVec 16) (M N : BitVec 4) : BitVec 63 :=
  let D : BitVec 31 := BitVec.zeroExtend 31 A <<< M.toNat
  let E : BitVec 31 := BitVec.zeroExtend 31 B <<< N.toNat
  BitVec.zeroExtend 63 D * BitVec.zeroExtend 63 E

/-- Implementation circuit `impl(A, B, M, N)` from Figure 1b (`main.tex:129-139`):
`C = A * B` (32-bit), `P = M + N` (5-bit), `O = C << P` (63-bit). -/
@[expose] def implCircuit (A B : BitVec 16) (M N : BitVec 4) : BitVec 63 :=
  let C : BitVec 32 := BitVec.zeroExtend 32 A * BitVec.zeroExtend 32 B
  let P : BitVec 5 := BitVec.zeroExtend 5 M + BitVec.zeroExtend 5 N
  BitVec.zeroExtend 63 C <<< P.toNat

/-- `RTLExpr` encoding of the Figure 1a specification design `(A ≪_{31} M) ×_{63} (B ≪_{31} N)`. -/
@[expose] def specExpr : RTLExpr caseWidth :=
  .binOp .mul 63 .unsigned
    .unsigned (.binOp .shl 31 .unsigned .unsigned (.var .A .unsigned) .unsigned (.var .M .unsigned))
    .unsigned (.binOp .shl 31 .unsigned .unsigned (.var .B .unsigned) .unsigned (.var .N .unsigned))

/-- `RTLExpr` encoding of the Figure 1b implementation design `(A ×_{32} B) ≪_{63} (M +_5 N)`. -/
@[expose] def implExpr : RTLExpr caseWidth :=
  .binOp .shl 63 .unsigned
    .unsigned (.binOp .mul 32 .unsigned .unsigned (.var .A .unsigned) .unsigned (.var .B .unsigned))
    .unsigned (.binOp .add 5 .unsigned .unsigned (.var .M .unsigned) .unsigned (.var .N .unsigned))

/-- Section 4 intermediate step 1 (`main.tex:494`, *Unmerge Left-Shift*):
`((A ×_{32} B) ≪_{47} N) ≪_{63} M`. -/
@[expose] def caseStep1 : RTLExpr caseWidth :=
  .binOp .shl 63 .unsigned
    .unsigned (.binOp .shl 47 .unsigned
      .unsigned (.binOp .mul 32 .unsigned .unsigned (.var .A .unsigned)
        .unsigned (.var .B .unsigned))
      .unsigned (.var .N .unsigned))
    .unsigned (.var .M .unsigned)

/-- Section 4 intermediate step 2 (`main.tex:495`, *Left-Shift Mult*):
`(A ×_{47} (B ≪_{31} N)) ≪_{63} M`. -/
@[expose] def caseStep2 : RTLExpr caseWidth :=
  .binOp .shl 63 .unsigned
    .unsigned (.binOp .mul 47 .unsigned
      .unsigned (.var .A .unsigned)
      .unsigned (.binOp .shl 31 .unsigned .unsigned (.var .B .unsigned)
        .unsigned (.var .N .unsigned)))
    .unsigned (.var .M .unsigned)

/-- Standardized 63-bitwidth intermediate design (`main.tex:499`) bridging non-uniform bitwidths
between `caseStep1` and `caseStep2`. -/
@[expose] def caseStepStd : RTLExpr caseWidth :=
  .binOp .shl 63 .unsigned
    .unsigned (.binOp .shl 63 .unsigned
      .unsigned (.binOp .mul 63 .unsigned .unsigned (.var .A .unsigned)
        .unsigned (.var .B .unsigned))
      .unsigned (.var .N .unsigned))
    .unsigned (.var .M .unsigned)

/-- **Section 4 Rewrite Step 1 (`main.tex:493-494`)**:
`(A ×_{32} B) ≪_{63} (M +_5 N) ≅ ((A ×_{32} B) ≪_{47} N) ≪_{63} M`, verified by exact
**Unmerge Shift** (`unmergeShift_iff`) plus commutativity of 5-bit addition `M + N = N + M`. -/
theorem caseStudy_step0_to_step1 : UnconstrainedEquiv implExpr caseStep1 := by
  rw [unconstrainedEquiv_iff_eval_eq (hw := by rfl)]
  intro ρ
  have hcond : unmergeShiftCond 32 4 4 5 47 63 := by
    right; right
    norm_num
  have hunmerge := (unmergeShift_iff .unsigned 32 4 4 5 47 63).mpr hcond
    (BitVec.zeroExtend 32 (ρ .A) * BitVec.zeroExtend 32 (ρ .B)) (ρ .N) (ρ .M)
  change BitVec.zeroExtend 63 (BitVec.zeroExtend 32 (ρ .A) * BitVec.zeroExtend 32 (ρ .B)) <<<
      (BitVec.zeroExtend 5 (ρ .M) + BitVec.zeroExtend 5 (ρ .N)).toNat =
    BitVec.zeroExtend 63
      (BitVec.zeroExtend 47 (BitVec.zeroExtend 32 (ρ .A) * BitVec.zeroExtend 32 (ρ .B)) <<<
        (ρ .N).toNat) <<< (ρ .M).toNat
  rw [add_comm (BitVec.zeroExtend 5 (ρ .M)) (BitVec.zeroExtend 5 (ρ .N))]
  exact hunmerge

/-- **Section 4 Rewrite Step 2 (`main.tex:494-495`)**:
`((A ×_{32} B) ≪_{47} N) ≪_{63} M ≅ (A ×_{47} (B ≪_{31} N)) ≪_{63} M`, verified by
**Mult Left Shift** (`multLeftShift_unsigned_of_bounds`) inside the outer left-shift context. -/
theorem caseStudy_step1_to_step2 : UnconstrainedEquiv caseStep1 caseStep2 := by
  refine equivOn_binOp .shl 63 .unsigned .unsigned .unsigned ?_ (equivOn_refl _)
  rw [equivOn_iff_of_width_eq (hw := by rfl)]
  intro ρ _
  have h := multLeftShift_unsigned_of_bounds
    (wA := 16) (wB := 16) (wC := 4) (w1 := 31) (w2 := 32) (wOut := 47)
    (by norm_num) (by decide) (ρ .A) (ρ .B) (ρ .N)
  exact h.symm

/-- **Section 4 Standardized-Bitwidth Step (`main.tex:499`)**:
lifting `caseStep1` to uniform 63-bit intermediate operations preserves exact equivalence. -/
theorem caseStudy_step1_to_std : UnconstrainedEquiv caseStep1 caseStepStd := by
  rw [unconstrainedEquiv_iff_eval_eq (hw := by rfl)]
  intro ρ
  let a : BitVec 16 := ρ .A
  let b : BitVec 16 := ρ .B
  let m : BitVec 4 := ρ .M
  let n : BitVec 4 := ρ .N
  change BitVec.zeroExtend 63
      (BitVec.zeroExtend 47 (BitVec.zeroExtend 32 a * BitVec.zeroExtend 32 b) <<< n.toNat) <<<
        m.toNat =
    BitVec.zeroExtend 63
      (BitVec.zeroExtend 63 (BitVec.zeroExtend 63 a * BitVec.zeroExtend 63 b) <<< n.toNat) <<<
        m.toNat
  have hshl := standardizeWidth_shl_unsigned
    (wA := 32) (wB := 4) (wMid := 47) (W := 63) (wOut := 63)
    (by norm_num) le_rfl (BitVec.zeroExtend 32 a * BitVec.zeroExtend 32 b) n
  have hmul := standardizeWidth_mul_unsigned
    (wA := 16) (wB := 16) (wMid := 32) (W := 63) (wOut := 63)
    (by decide) le_rfl a b
  have hmid :
      BitVec.zeroExtend 63
        (BitVec.zeroExtend 47 (BitVec.zeroExtend 32 a * BitVec.zeroExtend 32 b) <<< n.toNat) =
      BitVec.zeroExtend 63
        (BitVec.zeroExtend 63 (BitVec.zeroExtend 63 a * BitVec.zeroExtend 63 b) <<< n.toNat) := by
    calc
      BitVec.zeroExtend 63
          (BitVec.zeroExtend 47 (BitVec.zeroExtend 32 a * BitVec.zeroExtend 32 b) <<< n.toNat)
          = BitVec.zeroExtend 63
              (BitVec.zeroExtend 63 (BitVec.zeroExtend 32 a * BitVec.zeroExtend 32 b) <<<
                n.toNat) := hshl
      _ = BitVec.zeroExtend 63
            (BitVec.zeroExtend 63 (BitVec.zeroExtend 63 a * BitVec.zeroExtend 63 b) <<<
              n.toNat) := by rw [hmul]
  rw [hmid]

/-- **Section 4 Rewrite Step 3 (`main.tex:495-496`)**:
`(A ×_{47} (B ≪_{31} N)) ≪_{63} M ≅ (A ≪_{31} M) ×_{63} (B ≪_{31} N)`, verified by symmetric
**Left-Shift Mult** (`leftShiftMult_unsigned_iff`). -/
theorem caseStudy_step2_to_spec : UnconstrainedEquiv caseStep2 specExpr := by
  rw [unconstrainedEquiv_iff_eval_eq (hw := by rfl)]
  intro ρ
  have hcond : multLeftShiftUnsignedCond 31 16 4 31 47 63 := by
    right; right; right; right; right
    refine ⟨by norm_num, by decide⟩
  exact (leftShiftMult_unsigned_iff 16 31 4 31 47 63).mpr hcond
    (ρ .A) (BitVec.zeroExtend 31 (ρ .B) <<< (ρ .N).toNat) (ρ .M)

/-- **Complete Section 4 Verification Waterfall Chain (`main.tex:492-497`)**:
an explicit `List.IsChainFromTo` proof chain `[implExpr, caseStep1, caseStep2, specExpr]`
connecting Figure 1's implementation and specification designs through three local bitwidth
rewrites. -/
theorem caseStudy_waterfall_chain :
    [implExpr, caseStep1, caseStep2, specExpr].IsChainFromTo UnconstrainedEquiv implExpr specExpr :=
  List.IsChainFromTo.cons caseStudy_step0_to_step1
    (List.IsChainFromTo.cons caseStudy_step1_to_step2
      (List.IsChainFromTo.cons caseStudy_step2_to_spec List.isChainFromTo_singleton))

/-- **End-to-End Equivalence of Figure 1 `RTLExpr` Designs (`main.tex:104-148, 492-501`)**:
proved via `waterfall_sound` applied to the three-step rewrite chain `caseStudy_waterfall_chain`. -/
theorem caseStudy_expr_equiv : UnconstrainedEquiv specExpr implExpr :=
  equivOn_symm (waterfall_sound caseStudy_waterfall_chain)

/-- **End-to-End Equivalence of Figure 1 Verilog Circuits (`main.tex:104-148`)**:
for all 16-bit unsigned `A, B` and 4-bit unsigned `M, N`, `specCircuit` and `implCircuit`
produce identical 63-bit outputs. -/
theorem caseStudy_verilog_equiv (A B : BitVec 16) (M N : BitVec 4) :
    specCircuit A B M N = implCircuit A B M N := by
  have heq := (unconstrainedEquiv_iff_eval_eq (hw := by rfl)).mp caseStudy_expr_equiv
    (fun v ↦ match v with | .A => A | .B => B | .M => M | .N => N)
  exact heq

/-- **Generalized Arbitrary-Bitwidth Renormalization-Multiplication Equivalence**:
for arbitrary bitwidths satisfying non-overflow conditions on the intermediate shift, product,
and shift-sum wires, `(A ≪_{wD} M) ×_{wO} (B ≪_{wE} N) = (A ×_{wC} B) ≪_{wO} (M +_{wP} N)`. -/
theorem renorm_mul_equiv_general {wA wB wM wN wD wE wC wP wO : ℕ}
    (hwD : min wO (wA + (2 ^ wM - 1)) ≤ wD)
    (hwE : min wO (wB + (2 ^ wN - 1)) ≤ wE)
    (hwC : min wO (maxProdWidth wA wB) ≤ wC)
    (hwP : (2 ^ wM - 1) + (2 ^ wN - 1) < 2 ^ wP)
    (A : BitVec wA) (B : BitVec wB) (M : BitVec wM) (N : BitVec wN) :
    BitVec.zeroExtend wO (BitVec.zeroExtend wD A <<< M.toNat) *
        BitVec.zeroExtend wO (BitVec.zeroExtend wE B <<< N.toNat) =
      BitVec.zeroExtend wO (BitVec.zeroExtend wC A * BitVec.zeroExtend wC B) <<<
        (BitVec.zeroExtend wP M + BitVec.zeroExtend wP N).toNat := by
  have hunm : BitVec.zeroExtend wO (BitVec.zeroExtend wC A * BitVec.zeroExtend wC B) <<<
      (BitVec.zeroExtend wP M + BitVec.zeroExtend wP N).toNat =
      BitVec.zeroExtend wO
        (BitVec.zeroExtend wO (BitVec.zeroExtend wC A * BitVec.zeroExtend wC B) <<< N.toNat) <<<
        M.toNat := by
    rw [add_comm (BitVec.zeroExtend wP M) (BitVec.zeroExtend wP N)]
    have hcond : unmergeShiftCond wC wN wM wP wO wO :=
      Or.inr (Or.inr ⟨by omega, min_le_left _ _⟩)
    exact (unmergeShift_iff .unsigned wC wN wM wP wO wO).mpr hcond
      (BitVec.zeroExtend wC A * BitVec.zeroExtend wC B) N M
  have hstep2 : BitVec.zeroExtend wO (BitVec.zeroExtend wC A * BitVec.zeroExtend wC B) <<< N.toNat =
      BitVec.zeroExtend wO A * BitVec.zeroExtend wO (BitVec.zeroExtend wE B <<< N.toNat) :=
    (multLeftShift_unsigned_of_bounds hwE hwC A B N).symm
  have hstep3 :
      BitVec.zeroExtend wO (BitVec.zeroExtend wO A *
        BitVec.zeroExtend wO (BitVec.zeroExtend wE B <<< N.toNat)) <<< M.toNat =
      BitVec.zeroExtend wO (BitVec.zeroExtend wD A <<< M.toNat) *
        BitVec.zeroExtend wO (BitVec.zeroExtend wE B <<< N.toNat) := by
    have hcond : multLeftShiftUnsignedCond wE wA wM wD wO wO :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwD, min_le_left _ _⟩))))
    have h := (leftShiftMult_unsigned_iff wA wE wM wD wO wO).mpr hcond
      A (BitVec.zeroExtend wE B <<< N.toNat) M
    simpa [BitVec.zeroExtend] using h
  rw [hunm, hstep2]
  exact hstep3.symm

end VerilogCaseStudy

section DenormalMantissa

private def lzcAux {w : ℕ} (x : BitVec w) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if x.getLsbD k then 0 else 1 + lzcAux x k

private theorem lzcAux_le {w : ℕ} (x : BitVec w) : ∀ k : ℕ, lzcAux x k ≤ k
  | 0 => le_rfl
  | k + 1 => by
      simp only [lzcAux]
      split_ifs
      · exact Nat.zero_le _
      · have ih := lzcAux_le x k
        omega

/-- Leading zero count `lzc(x)` of a `w`-bit unsigned vector (`main.tex:486`), counting
consecutive zero bits starting from the most significant bit `w - 1` downward. -/
def lzc {w : ℕ} (x : BitVec w) : ℕ :=
  lzcAux x w

/-- The leading zero count of a `w`-bit vector never exceeds `w`. -/
theorem lzc_le_width {w : ℕ} (x : BitVec w) : lzc x ≤ w :=
  lzcAux_le x w

/-- **Denormal Floating-Point Mantissa Product Identity (`main.tex:482-486`)**:
for two denormal mantissas with renormalization shifts `m = lzc(mantA) + 1` and
`n = lzc(mantB) + 1`, aligning before multiplying yields the exact same integer product as
multiplying before aligning. -/
theorem denormal_mantissa_product_nat {w : ℕ} (mantA mantB : BitVec w) :
    let m := lzc mantA + 1
    let n := lzc mantB + 1
    (mantA.toNat * 2 ^ m) * (mantB.toNat * 2 ^ n) =
      (mantA.toNat * mantB.toNat) * 2 ^ (m + n) := by
  dsimp only
  rw [pow_add]
  ring

/-- **Bitvector Denormal Mantissa Equivalence (`main.tex:482-486`)**:
for 16-bit denormal mantissas with renormalization shifts `m = lzc(mantA) + 1 < 16` and
`n = lzc(mantB) + 1 < 16`, the Figure 1 `specCircuit` and `implCircuit` produce identical
63-bit renormalized mantissa products. -/
theorem denormal_mantissa_verilog_equiv (mantA mantB : BitVec 16) :
    specCircuit mantA mantB (BitVec.ofNat 4 (lzc mantA + 1)) (BitVec.ofNat 4 (lzc mantB + 1)) =
      implCircuit mantA mantB (BitVec.ofNat 4 (lzc mantA + 1)) (BitVec.ofNat 4 (lzc mantB + 1)) :=
  caseStudy_verilog_equiv mantA mantB _ _

end DenormalMantissa

section NonVacuityWitness

/-- Operator alphabet for the concrete non-degenerate 6-class, 7-node datapath e-graph witness. -/
inductive WitnessOp : Type
  /-- Input `A = 13`. -/
  | varA
  /-- Input `B = 7`. -/
  | varB
  /-- Product `x * y`. -/
  | mul
  /-- Left shift by `2`. -/
  | shl2
  /-- Multiply first arg by second arg shifted left by `3`: `x * (y ≪ 3)`. -/
  | mulShl3
  /-- Left shift by `5` (spec root via shared product). -/
  | shl5
  /-- Left shift by `2 + 3` (impl root via shared product). -/
  | shl2Add3
  deriving DecidableEq, Repr

/-- Concrete `BitVec 63` semantics for `WitnessOp` at `(A = 13, B = 7, M = 2, N = 3)`. -/
@[expose] def evalWitnessOp : WitnessOp → List (BitVec 63) → BitVec 63
  | .varA, _ => BitVec.ofNat 63 13
  | .varB, _ => BitVec.ofNat 63 7
  | .mul, [x, y] => x * y
  | .shl2, [x] => x <<< 2
  | .mulShl3, [x, y] => x * (y <<< 3)
  | .shl5, [x] => x <<< 5
  | .shl2Add3, [x] => x <<< (2 + 3)
  | _, _ => 0

/-- Semantic values of the 6 e-classes in the non-vacuity witness e-graph:
`0 ↦ 13`, `1 ↦ 7`, `2 ↦ 91`, `3 ↦ 52`, `4 ↦ 2912`, `5 ↦ 2912`. -/
@[expose] def witnessSem : Fin 6 → BitVec 63
  | ⟨0, _⟩ => BitVec.ofNat 63 13
  | ⟨1, _⟩ => BitVec.ofNat 63 7
  | ⟨2, _⟩ => BitVec.ofNat 63 91
  | ⟨3, _⟩ => BitVec.ofNat 63 52
  | ⟨4, _⟩ => BitVec.ofNat 63 2912
  | ⟨5, _⟩ => BitVec.ofNat 63 2912

/-- Concrete non-degenerate 6-class, 7-node e-graph with distinct roots `rootS = 4` and
`rootI = 5`, shared e-classes `{0, 1, 2}` (`A`, `B`, `A * B`), spec-only classes `{3, 4}`,
impl-only class `{5}`, and two competing minimal acyclic extractions for `rootS` (unshared node
`4` vs shared-product node `5`). -/
@[expose] def witnessEGraph : EGraph WitnessOp (Fin 6) (Fin 7) where
  eclass
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 4
    | ⟨5, _⟩ => 4
    | ⟨6, _⟩ => 5
  op
    | ⟨0, _⟩ => .varA
    | ⟨1, _⟩ => .varB
    | ⟨2, _⟩ => .mul
    | ⟨3, _⟩ => .shl2
    | ⟨4, _⟩ => .mulShl3
    | ⟨5, _⟩ => .shl5
    | ⟨6, _⟩ => .shl2Add3
  children
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => []
    | ⟨2, _⟩ => [0, 1]
    | ⟨3, _⟩ => [0]
    | ⟨4, _⟩ => [3, 1]
    | ⟨5, _⟩ => [2]
    | ⟨6, _⟩ => [2]

/-- Optimal shared binary selection `{0, 1, 2, 5, 6}` (uses shared product class `2` for both
roots, omitting unshared class `3`). -/
@[expose] def witnessSelOpt : Fin 7 → Bool
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false
  | _ => true

/-- Suboptimal selection `{0, 1, 2, 3, 4, 6}` (uses unshared `A ≪ 2` class `3` for `rootS`). -/
@[expose] def witnessSelAlt : Fin 7 → Bool
  | ⟨5, _⟩ => false
  | _ => true

/-- Topological rank for `witnessEGraph` (`0, 1 ↦ 0`; `2, 3 ↦ 1`; `4, 5 ↦ 2`). -/
@[expose] def witnessTopo : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2

private theorem witness_childRel_mem (c₁ c₂ : Fin 6) :
    witnessEGraph.childRel c₁ c₂ ↔
      (c₁ = 2 ∧ (c₂ = 0 ∨ c₂ = 1)) ∨
      (c₁ = 3 ∧ c₂ = 0) ∨
      (c₁ = 4 ∧ (c₂ = 3 ∨ c₂ = 1 ∨ c₂ = 2)) ∨
      (c₁ = 5 ∧ c₂ = 2) := by
  rw [EGraph.childRel_iff]
  constructor
  · rintro ⟨n, h1, h2⟩
    fin_cases n <;> simp_all [witnessEGraph]
    tauto
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨2, rfl, by simp [witnessEGraph]⟩
    · exact ⟨2, rfl, by simp [witnessEGraph]⟩
    · exact ⟨3, rfl, by simp [witnessEGraph]⟩
    · exact ⟨4, rfl, by simp [witnessEGraph]⟩
    · exact ⟨4, rfl, by simp [witnessEGraph]⟩
    · exact ⟨5, rfl, by simp [witnessEGraph]⟩
    · exact ⟨6, rfl, by simp [witnessEGraph]⟩

private theorem witness_sharedClasses_eq :
    witnessEGraph.sharedClasses 4 5 = {0, 1, 2} := by
  have h20 : witnessEGraph.childRel 2 0 := (witness_childRel_mem 2 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have h21 : witnessEGraph.childRel 2 1 := (witness_childRel_mem 2 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have h42 : witnessEGraph.childRel 4 2 :=
    (witness_childRel_mem 4 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)))
  have h52 : witnessEGraph.childRel 5 2 :=
    (witness_childRel_mem 5 2).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hno5 : ∀ c : Fin 6, Relation.ReflTransGen witnessEGraph.childRel 5 c →
      c = 5 ∨ c = 2 ∨ c = 0 ∨ c = 1 := by
    intro c hrt
    induction hrt with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
        rw [witness_childRel_mem] at hstep
        rcases ih with rfl | rfl | rfl | rfl <;> simp at hstep <;> omega
  have hno4 : ∀ c : Fin 6, Relation.ReflTransGen witnessEGraph.childRel 4 c →
      c ≠ 5 := by
    intro c hrt
    induction hrt with
    | refl => decide
    | tail _ hstep _ =>
        rw [witness_childRel_mem] at hstep
        rcases hstep with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h | h⟩ | ⟨_, h⟩ <;>
          subst h <;> decide
  ext c
  simp only [EGraph.mem_sharedClasses_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h4, h5⟩
    rcases hno5 c h5 with rfl | rfl | rfl | rfl
    · exact False.elim (hno4 5 h4 rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Relation.ReflTransGen.tail (Relation.ReflTransGen.single h42) h20,
        Relation.ReflTransGen.tail (Relation.ReflTransGen.single h52) h20⟩
    · exact ⟨Relation.ReflTransGen.tail (Relation.ReflTransGen.single h42) h21,
        Relation.ReflTransGen.tail (Relation.ReflTransGen.single h52) h21⟩
    · exact ⟨Relation.ReflTransGen.single h42, Relation.ReflTransGen.single h52⟩

private theorem witness_card_opt (c : Fin 6) :
    ((witnessEGraph.classNodes c).filter fun n ↦ witnessSelOpt n = true).card =
      if c = 3 then 0 else 1 := by
  have hset : ((witnessEGraph.classNodes c).filter fun n ↦ witnessSelOpt n = true) =
      match c with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => {1}
      | ⟨2, _⟩ => {2}
      | ⟨3, _⟩ => ∅
      | ⟨4, _⟩ => {5}
      | ⟨5, _⟩ => {6} := by
    fin_cases c <;> ext n <;>
      simp only [Finset.mem_filter, EGraph.mem_classNodes, Finset.mem_singleton,
        Finset.notMem_empty] <;>
      fin_cases n <;> decide
  rw [hset]
  fin_cases c <;> decide

private theorem witness_card_alt (c : Fin 6) :
    ((witnessEGraph.classNodes c).filter fun n ↦ witnessSelAlt n = true).card = 1 := by
  have hset : ((witnessEGraph.classNodes c).filter fun n ↦ witnessSelAlt n = true) =
      match c with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => {1}
      | ⟨2, _⟩ => {2}
      | ⟨3, _⟩ => {3}
      | ⟨4, _⟩ => {4}
      | ⟨5, _⟩ => {6} := by
    fin_cases c <;> ext n <;>
      simp only [Finset.mem_filter, EGraph.mem_classNodes, Finset.mem_singleton] <;>
      fin_cases n <;> decide
  rw [hset]
  fin_cases c <;> decide

private theorem witness_par_card_opt (c : Fin 6) :
    ((witnessEGraph.parentNodes c).filter fun n ↦ witnessSelOpt n = true).card =
      match c with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 2
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => 0
      | ⟨5, _⟩ => 0 := by
  have hset : ((witnessEGraph.parentNodes c).filter fun n ↦ witnessSelOpt n = true) =
      match c with
      | ⟨0, _⟩ => {2}
      | ⟨1, _⟩ => {2}
      | ⟨2, _⟩ => {5, 6}
      | ⟨3, _⟩ => ∅
      | ⟨4, _⟩ => ∅
      | ⟨5, _⟩ => ∅ := by
    fin_cases c <;> ext n <;>
      simp only [Finset.mem_filter, EGraph.mem_parentNodes, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty] <;>
      fin_cases n <;> decide
  rw [hset]
  fin_cases c <;> decide

private theorem witness_par_card_alt (c : Fin 6) :
    ((witnessEGraph.parentNodes c).filter fun n ↦ witnessSelAlt n = true).card =
      match c with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 1
      | ⟨3, _⟩ => 1
      | ⟨4, _⟩ => 0
      | ⟨5, _⟩ => 0 := by
  have hset : ((witnessEGraph.parentNodes c).filter fun n ↦ witnessSelAlt n = true) =
      match c with
      | ⟨0, _⟩ => {2, 3}
      | ⟨1, _⟩ => {2, 4}
      | ⟨2, _⟩ => {6}
      | ⟨3, _⟩ => {4}
      | ⟨4, _⟩ => ∅
      | ⟨5, _⟩ => ∅ := by
    fin_cases c <;> ext n <;>
      simp only [Finset.mem_filter, EGraph.mem_parentNodes, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty] <;>
      fin_cases n <;> decide
  rw [hset]
  fin_cases c <;> decide

private theorem witness_isMinimal_opt :
    witnessEGraph.IsMinimalExtraction {4, 5} witnessSelOpt witnessTopo := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [EGraph.satisfiesChooseChild_iff]
    intro n c hch hnx
    rw [witness_card_opt c]
    fin_cases n <;> simp only [witnessEGraph, witnessSelOpt] at hch hnx <;>
      (try contradiction) <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hch;
       rcases hch with rfl | rfl <;> decide)
  · rw [EGraph.satisfiesAllOutputs_iff]
    intro c hc
    rw [witness_card_opt c]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> decide
  · rw [EGraph.satisfiesAtMostOne_iff]
    intro c
    rw [witness_card_opt c]
    fin_cases c <;> decide
  · rw [EGraph.hasTopoOrder_iff]
    intro n c hnx hch
    fin_cases n <;> simp only [witnessEGraph, witnessSelOpt] at hnx hch <;>
      (try contradiction) <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hch;
       rcases hch with rfl | rfl <;> decide)
  · rw [EGraph.satisfiesParentsNonRoot_iff]
    intro c hcR _
    rw [witness_card_opt c, witness_par_card_opt c]
    fin_cases c <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hcR <;>
      (try exact False.elim (hcR (Or.inl rfl))) <;>
      (try exact False.elim (hcR (Or.inr rfl))) <;> decide

private theorem witness_isMinimal_alt :
    witnessEGraph.IsMinimalExtraction {4, 5} witnessSelAlt witnessTopo := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [EGraph.satisfiesChooseChild_iff]
    intro n c _ _
    rw [witness_card_alt c]
  · rw [EGraph.satisfiesAllOutputs_iff]
    intro c _
    rw [witness_card_alt c]
  · rw [EGraph.satisfiesAtMostOne_iff]
    intro c
    rw [witness_card_alt c]
  · rw [EGraph.hasTopoOrder_iff]
    intro n c hnx hch
    fin_cases n <;> simp only [witnessEGraph, witnessSelAlt] at hnx hch <;>
      (try contradiction) <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hch;
       rcases hch with rfl | rfl <;> decide)
  · rw [EGraph.satisfiesParentsNonRoot_iff]
    intro c hcR _
    rw [witness_card_alt c, witness_par_card_alt c]
    fin_cases c <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hcR <;>
      (try exact False.elim (hcR (Or.inl rfl))) <;>
      (try exact False.elim (hcR (Or.inr rfl))) <;> decide

/-- **Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness**:
simultaneously inhabits on the concrete 6-class, 7-node datapath e-graph `witnessEGraph`
(with distinct roots `4 ≠ 5` and concrete `BitVec 63` values `(A = 13, B = 7, M = 2, N = 3)`):
1. `witnessEGraph.SemanticallySound evalWitnessOp witnessSem`;
2. `witnessEGraph.sharedClasses 4 5 = {0, 1, 2}` (non-trivial shared set);
3. Both `witnessSelOpt` and `witnessSelAlt` satisfy full `IsMinimalExtraction {4, 5} x witnessTopo`;
4. The ILP objective strictly favors the simpler shared extraction
   (`ilpObjective {0, 1, 2} witnessSelAlt < ilpObjective {0, 1, 2} witnessSelOpt`). -/
theorem nonvacuity_caseStudy_egraph_ilp :
    witnessEGraph.SemanticallySound evalWitnessOp witnessSem ∧
    witnessEGraph.sharedClasses 4 5 = {0, 1, 2} ∧
    witnessEGraph.IsMinimalExtraction {4, 5} witnessSelOpt witnessTopo ∧
    witnessEGraph.IsMinimalExtraction {4, 5} witnessSelAlt witnessTopo ∧
    witnessEGraph.ilpObjective (witnessEGraph.sharedClasses 4 5) witnessSelAlt <
      witnessEGraph.ilpObjective (witnessEGraph.sharedClasses 4 5) witnessSelOpt := by
  have hsound : witnessEGraph.SemanticallySound evalWitnessOp witnessSem := by
    rw [EGraph.semanticallySound_iff]
    intro n
    fin_cases n <;> decide
  have hshared := witness_sharedClasses_eq
  have hobj : witnessEGraph.ilpObjective (witnessEGraph.sharedClasses 4 5) witnessSelAlt <
      witnessEGraph.ilpObjective (witnessEGraph.sharedClasses 4 5) witnessSelOpt := by
    rw [hshared]
    decide
  exact ⟨hsound, hshared, witness_isMinimal_opt, witness_isMinimal_alt, hobj⟩

end NonVacuityWitness

end Papers.arxiv_2308_00431
