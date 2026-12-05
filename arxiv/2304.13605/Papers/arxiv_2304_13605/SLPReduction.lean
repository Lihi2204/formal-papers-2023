module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13605.QuadraticDensity
public import Papers.arxiv_2304_13605.SqrtLinearIndep
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Randomized Turing Reduction for $\mathrm{SSR}_{\mathrm{SLP}}$ under GRH

Formalizes Section 4.1 and Section 4.2 of Louis Gaillard and Gorav Jindal, *On the Order of Power
Series and the Sum of Square Roots Problem* (`arXiv:2304.13605`), proving under `DirichletGRH` that:

1. Testing whether a valid integer straight-line program computes a perfect square lies in
   `PromiseCoRP` (`perfectSquareSLP_mem_promiseCoRP_of_grh`, Section 4.2, `arxiv.tex:410-445`).
2. `SSRSLP` reduces via a randomized polynomial-time Turing reduction (Algorithm 1,
   `alg:general_scheme`) to the one-dimensional promise problem `OneDimSSRSLP`
   (`ssrSLP_turing_reducible_oneDimSSRSLP_of_grh`, Theorem 3 / `thm:Turing_reduction`,
   `arxiv.tex:391-409`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with
`DirichletGRH` passed as an explicit `Prop` hypothesis.

## Main definitions

- `encSLPOp`, `encSLPInstr`, `encIntSLP`, `encSSRSLPInstance`: canonical framed binary encodings
  of SLP operations, instructions, programs, and `SSRSLP` instances.

## Main results

- `computableInPolyTime_evalModPos`: modular evaluation `P.evalMod (max m 1)` is computable in
  polynomial time.
- `computableInPolyTime_mulSLP`: SLP multiplication `P.mul Q` is computable in polynomial time.
- `perfectSquareSLP_mem_promiseCoRP_of_grh` (Section 4.2, `pb:perfect_square`): under
  `DirichletGRH`, `PerfectSquareSLP ∈ Cslib.Complexity.PromiseCoRP encIntSLP`.
- `ssrSLP_turing_reducible_oneDimSSRSLP_of_grh` (Theorem 3, `thm:Turing_reduction`, Algorithm 1):
  under `DirichletGRH`,
  `SSRSLP ∈ PromiseBPPWithPromiseOracle OneDimSSRSLP encSSRSLPInstance encSSRSLPInstance`.
-/

public section

namespace Papers.arxiv_2304_13605

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Canonical Encodings for Integer Straight-Line Programs -/

/-- Binary encoding of an SLP arithmetic operation. -/
@[expose] def encSLPOp : SLPOp ↪ List Bool :=
  (⟨fun
    | .add => (false, false)
    | .sub => (false, true)
    | .mul => (true, false), by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h⟩ : SLPOp ↪ Bool × Bool).trans
    (encPair encBool encBool)

/-- Framed binary encoding of an SLP instruction `(op, lhs, rhs)` with binary register indices. -/
@[expose] def encSLPInstr : SLPInstr ↪ List Bool :=
  (⟨fun i => (i.op, (i.lhs, i.rhs)), by
    rintro ⟨o₁, l₁, r₁⟩ ⟨o₂, l₂, r₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl⟩ : SLPInstr ↪ SLPOp × (ℕ × ℕ)).trans
    (encPair encSLPOp (encPair encNat encNat))

/-- Framed list encoding of an integer straight-line program. -/
@[expose] def encIntSLP : IntSLP ↪ List Bool :=
  (⟨IntSLP.steps, fun ⟨_⟩ ⟨_⟩ h => congrArg IntSLP.mk h⟩ : IntSLP ↪ List SLPInstr).trans
    (encList encSLPInstr)

/-- Framed list encoding of an `SSRSLPInstance`. -/
@[expose] def encSSRSLPInstance : SSRSLPInstance ↪ List Bool :=
  (⟨SSRSLPInstance.terms, fun ⟨_⟩ ⟨_⟩ h => congrArg SSRSLPInstance.mk h⟩ :
    SSRSLPInstance ↪ List (IntSLP × Bool)).trans (encList (encPair encIntSLP encBool))

private theorem size_le_length_encIntSLP (P : IntSLP) :
    P.size ≤ (encIntSLP P).length :=
  SizedListEncoding.length_le (encA := encSLPInstr) (encL := encList encSLPInstr) P.steps

private theorem terms_length_le_length_encSSRSLPInstance (inst : SSRSLPInstance) :
    inst.terms.length ≤ (encSSRSLPInstance inst).length :=
  SizedListEncoding.length_le (encA := encPair encIntSLP encBool)
    (encL := encList (encPair encIntSLP encBool)) inst.terms

private theorem length_encIntSLP_mem_le {inst : SSRSLPInstance} {t : IntSLP × Bool}
    (ht : t ∈ inst.terms) :
    (encIntSLP t.1).length ≤ (encSSRSLPInstance inst).length := by
  have h1 := SizedListEncoding.length_elem_le (encA := encPair encIntSLP encBool)
    (encL := encList (encPair encIntSLP encBool)) inst.terms t ht
  have h2 : (encIntSLP t.1).length ≤ (encPair encIntSLP encBool t).length := by
    simp only [length_encPair]; omega
  exact h2.trans h1

/-! ### Polynomial-Time Primitives for Encoded SLPs -/

private theorem poly_instr_op :
    ComputableInPolyTime SLPInstr.op encSLPInstr encSLPOp :=
  (ComputableInPolyTime.fst encSLPOp (encPair encNat encNat)).comp
    (ComputableInPolyTime.of_eq (f := fun i : SLPInstr => (i.op, (i.lhs, i.rhs))) fun _ => rfl)

private theorem poly_instr_lhs :
    ComputableInPolyTime SLPInstr.lhs encSLPInstr encNat :=
  (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encSLPOp (encPair encNat encNat)).comp
      (ComputableInPolyTime.of_eq (f := fun i : SLPInstr => (i.op, (i.lhs, i.rhs)))
        fun _ => rfl))

private theorem poly_instr_rhs :
    ComputableInPolyTime SLPInstr.rhs encSLPInstr encNat :=
  (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encSLPOp (encPair encNat encNat)).comp
      (ComputableInPolyTime.of_eq (f := fun i : SLPInstr => (i.op, (i.lhs, i.rhs)))
        fun _ => rfl))

private theorem poly_instr_mk {α : Type} {encIn : α ↪ List Bool}
    {fop : α → SLPOp} {flhs frhs : α → ℕ}
    (hop : ComputableInPolyTime fop encIn encSLPOp)
    (hlhs : ComputableInPolyTime flhs encIn encNat)
    (hrhs : ComputableInPolyTime frhs encIn encNat) :
    ComputableInPolyTime (fun x => SLPInstr.mk (fop x) (flhs x) (frhs x)) encIn encSLPInstr :=
  (hop.prod (hlhs.prod hrhs)).of_enc_eq fun _ => rfl

private theorem poly_slp_steps :
    ComputableInPolyTime IntSLP.steps encIntSLP (encList encSLPInstr) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_slp_mk :
    ComputableInPolyTime IntSLP.mk (encList encSLPInstr) encIntSLP :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_inst_terms :
    ComputableInPolyTime SSRSLPInstance.terms encSSRSLPInstance
      (encList (encPair encIntSLP encBool)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_inst_mk :
    ComputableInPolyTime SSRSLPInstance.mk
      (encList (encPair encIntSLP encBool)) encSSRSLPInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_max_one :
    ComputableInPolyTime (fun m : ℕ => max m 1) encNat encNat := by
  have hcond : ComputableInPolyTime (fun m : ℕ => m == 0) encNat encBool :=
    ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have hite : ComputableInPolyTime (fun m : ℕ => if m == 0 then 1 else m) encNat encNat :=
    hcond.ite (ComputableInPolyTime.const 1) ComputableInPolyTime.id'
  refine hite.of_enc_eq fun m => congrArg encNat ?_
  cases m <;> simp

private theorem poly_slpOp_evalMod :
    ComputableInPolyTime
      (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.1.evalMod q.2.1 q.2.2.1 q.2.2.2)
      (encPair encSLPOp (encPair encNat (encPair encNat encNat))) encNat := by
  let encIn := encPair encSLPOp (encPair encNat (encPair encNat encNat))
  have hop : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.1) encIn encSLPOp :=
    ComputableInPolyTime.fst _ _
  have hrest : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2) encIn
      (encPair encNat (encPair encNat encNat)) := ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hrest
  have hab : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.2) encIn
      (encPair encNat encNat) := (ComputableInPolyTime.snd _ _).comp hrest
  have ha : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hab
  have hb : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.2.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp hab
  have hadd : ComputableInPolyTime
      (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => (q.2.2.1 + q.2.2.2) % q.2.1) encIn encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' ha hb) hm
  have hsub : ComputableInPolyTime
      (fun q : SLPOp × (ℕ × (ℕ × ℕ)) =>
        (q.2.2.1 + (q.2.1 - q.2.2.2 % q.2.1)) % q.2.1) encIn encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' ha
        (ComputableInPolyTime.binary_sub' hm (ComputableInPolyTime.binary_mod' hb hm))) hm
  have hmul : ComputableInPolyTime
      (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => (q.2.2.1 * q.2.2.2) % q.2.1) encIn encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ha hb) hm
  have hisAdd : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.1 == SLPOp.add)
      encIn encBool :=
    ComputableInPolyTime.beq hop (ComputableInPolyTime.const SLPOp.add)
  have hisSub : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.1 == SLPOp.sub)
      encIn encBool :=
    ComputableInPolyTime.beq hop (ComputableInPolyTime.const SLPOp.sub)
  have hite := hisAdd.ite hadd (hisSub.ite hsub hmul)
  refine hite.of_enc_eq fun q => congrArg encNat ?_
  rcases q with ⟨op, m, a, b⟩
  cases op <;> rfl

private theorem slpOp_evalMod_lt {op : SLPOp} {m a b : ℕ} (hm : 0 < m) :
    op.evalMod m a b < m := by
  cases op <;> exact Nat.mod_lt _ hm

private theorem poly_evalMod_step :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × SLPInstr =>
        q.1.2 ++ [q.2.op.evalMod q.1.1 (q.1.2.getD q.2.lhs 0) (q.1.2.getD q.2.rhs 0)])
      (encPair (encPair encNat (encList encNat)) encSLPInstr) (encList encNat) := by
  let encS := encPair (encPair encNat (encList encNat)) encSLPInstr
  have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.1) encS
      (encPair encNat (encList encNat)) := ComputableInPolyTime.fst _ _
  have hm : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.1.1) encS encNat :=
    (ComputableInPolyTime.fst _ _).comp' h1
  have hregs : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.1.2) encS
      (encList encNat) := (ComputableInPolyTime.snd _ _).comp' h1
  have hinstr : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2) encS
      encSLPInstr := ComputableInPolyTime.snd _ _
  have hop : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2.op) encS
      encSLPOp := poly_instr_op.comp' hinstr
  have hlhs : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2.lhs) encS
      encNat := poly_instr_lhs.comp' hinstr
  have hrhs : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2.rhs) encS
      encNat := poly_instr_rhs.comp' hinstr
  have hv1 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × SLPInstr => q.1.2.getD q.2.lhs 0) encS encNat :=
    ComputableInPolyTime.listGetD_binary 0 hregs hlhs
  have hv2 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × SLPInstr => q.1.2.getD q.2.rhs 0) encS encNat :=
    ComputableInPolyTime.listGetD_binary 0 hregs hrhs
  have hval : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × SLPInstr =>
        q.2.op.evalMod q.1.1 (q.1.2.getD q.2.lhs 0) (q.1.2.getD q.2.rhs 0)) encS encNat :=
    poly_slpOp_evalMod.comp' (hop.prod (hm.prod (hv1.prod hv2)))
  have hsing : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × SLPInstr =>
        [q.2.op.evalMod q.1.1 (q.1.2.getD q.2.lhs 0) (q.1.2.getD q.2.rhs 0)])
      encS (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp' (hval.prod (ComputableInPolyTime.const []))
  exact (ComputableInPolyTime.listAppend encNat).comp' (hregs.prod hsing)

private theorem poly_evalModTablePos :
    ComputableInPolyTime (fun p : IntSLP × ℕ => p.1.evalModTable (max p.2 1))
      (encPair encIntSLP encNat) (encList encNat) := by
  have hpar := poly_max_one.comp' (ComputableInPolyTime.snd encIntSLP encNat)
  have hlist := poly_slp_steps.comp' (ComputableInPolyTime.fst encIntSLP encNat)
  have hmod1 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hpar
  have hinit := (ComputableInPolyTime.cons encNat).comp'
    (hmod1.prod (ComputableInPolyTime.const ([] : List ℕ)))
  have hgrowth_poly :
      PolyBounded (fun p : IntSLP × ℕ => (encPair encIntSLP encNat p).length)
        (fun p => 2 * (encNat (max p.2 1)).length + 1) :=
    ((PolyBounded.const 2).mul hpar.polyBounded_length).add (.const 1)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encSLPInstr)
    (encL := encList encSLPInstr) (encB := encList encNat) (encP := encNat)
    (step := fun m regs instr =>
      regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)])
    hpar hlist hinit poly_evalMod_step hgrowth_poly fun p regs instr _ => by
      have hm_pos : 0 < max p.2 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
      have hval_lt : instr.op.evalMod (max p.2 1) (regs.getD instr.lhs 0)
          (regs.getD instr.rhs 0) < max p.2 1 := slpOp_evalMod_lt hm_pos
      have hbits_le : (encNat (instr.op.evalMod (max p.2 1) (regs.getD instr.lhs 0)
          (regs.getD instr.rhs 0))).length ≤ (encNat (max p.2 1)).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size hval_lt.le
      simp only [encList_append, encList_cons, encList_nil, List.length_append,
        List.length_nil, add_zero, length_frame]
      omega
  exact hfold

/-- Modular evaluation of an integer SLP modulo `max m 1` is computable in polynomial time. -/
theorem computableInPolyTime_evalModPos :
    ComputableInPolyTime (fun p : IntSLP × ℕ => p.1.evalMod (max p.2 1))
      (encPair encIntSLP encNat) encNat := by
  have hrev := (ComputableInPolyTime.listReverse encNat).comp' poly_evalModTablePos
  have hlast := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp' hrev
  exact hlast.of_enc_eq fun p => congrArg encNat (p.1.evalMod_eq_reverse_headD (max p.2 1))

/-- Shifting an SLP instruction by a binary offset is computable in polynomial time. -/
private theorem poly_instr_shift :
    ComputableInPolyTime (fun p : ℕ × SLPInstr => p.2.shift p.1)
      (encPair encNat encSLPInstr) encSLPInstr := by
  let encIn := encPair encNat encSLPInstr
  have hoff : ComputableInPolyTime (fun p : ℕ × SLPInstr => p.1) encIn encNat :=
    ComputableInPolyTime.fst _ _
  have hinstr : ComputableInPolyTime (fun p : ℕ × SLPInstr => p.2) encIn encSLPInstr :=
    ComputableInPolyTime.snd _ _
  have hop : ComputableInPolyTime (fun p : ℕ × SLPInstr => p.2.op) encIn encSLPOp :=
    poly_instr_op.comp hinstr
  have hlhs : ComputableInPolyTime (fun p : ℕ × SLPInstr => p.2.lhs) encIn encNat :=
    poly_instr_lhs.comp hinstr
  have hrhs : ComputableInPolyTime (fun p : ℕ × SLPInstr => p.2.rhs) encIn encNat :=
    poly_instr_rhs.comp hinstr
  have hlhs' : ComputableInPolyTime
      (fun p : ℕ × SLPInstr => if p.2.lhs == 0 then 0 else p.2.lhs + p.1) encIn encNat :=
    (ComputableInPolyTime.beq hlhs (ComputableInPolyTime.const 0)).ite
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.binary_add' hlhs hoff)
  have hrhs' : ComputableInPolyTime
      (fun p : ℕ × SLPInstr => if p.2.rhs == 0 then 0 else p.2.rhs + p.1) encIn encNat :=
    (ComputableInPolyTime.beq hrhs (ComputableInPolyTime.const 0)).ite
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.binary_add' hrhs hoff)
  refine (poly_instr_mk hop hlhs' hrhs').of_enc_eq fun p => congrArg encSLPInstr ?_
  ext <;> simp [beq_iff_eq]

/-- Product of two integer straight-line programs `P.mul Q` is computable in polynomial time. -/
theorem computableInPolyTime_mulSLP :
    ComputableInPolyTime (fun p : IntSLP × IntSLP => p.1.mul p.2)
      (encPair encIntSLP encIntSLP) encIntSLP := by
  have hP := ComputableInPolyTime.fst encIntSLP encIntSLP
  have hQ := ComputableInPolyTime.snd encIntSLP encIntSLP
  have hPsteps := poly_slp_steps.comp' hP
  have hQsteps := poly_slp_steps.comp' hQ
  have hPsizeU := (ComputableInPolyTime.length_list encSLPInstr).comp' hPsteps
  have hQsizeU := (ComputableInPolyTime.length_list encSLPInstr).comp' hQsteps
  have hPsize := ComputableInPolyTime.unary_to_binary.comp' hPsizeU
  have hQsize := ComputableInPolyTime.unary_to_binary.comp' hQsizeU
  have hQshift := ComputableInPolyTime.mapWith poly_instr_shift hPsize hQsteps
  have hlastRhs :=
    (ComputableInPolyTime.beq hQsize (ComputableInPolyTime.const 0)).ite
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.binary_add' hPsize hQsize)
  have hlastInstr := poly_instr_mk (ComputableInPolyTime.const SLPOp.mul) hPsize hlastRhs
  have hlastList := (ComputableInPolyTime.cons encSLPInstr).comp'
    (hlastInstr.prod (ComputableInPolyTime.const ([] : List SLPInstr)))
  have hsteps1 := (ComputableInPolyTime.listAppend encSLPInstr).comp' (hPsteps.prod hQshift)
  have hsteps := (ComputableInPolyTime.listAppend encSLPInstr).comp' (hsteps1.prod hlastList)
  have hcomb := poly_slp_mk.comp' hsteps
  refine hcomb.of_enc_eq fun ⟨⟨sP⟩, ⟨sQ⟩⟩ => congrArg encIntSLP ?_
  ext
  simp [IntSLP.mul_steps, beq_iff_eq]

/-! ### Section 4.2: `PerfectSquareSLP ∈ PromiseCoRP` under GRH -/

/-- Elementary Bernoulli bound `2 * (M - 1) ^ M ≤ M ^ M` for all `M ≥ 2`. -/
private lemma two_mul_pred_pow_le_pow {M : ℕ} (hM : 2 ≤ M) :
    2 * (M - 1) ^ M ≤ M ^ M := by
  have hbin : ∀ (a k : ℕ), 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
    intro a k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have hstep := ih (Nat.succ_pos k)
        calc a ^ (k + 2) + (k + 2) * a ^ (k + 1)
            ≤ (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
              have hpow : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
              have hpow1 : a ^ (k + 1) = a ^ k * a := pow_succ a k
              have hexp : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) =
                  a ^ (k + 1) * a + (k + 1) * (a ^ k * a) + a ^ (k + 1) + (k + 1) * a ^ k := by
                ring
              rw [hexp, hpow, ← hpow1]
              have : (k + 2) * a ^ (k + 1) = (k + 1) * a ^ (k + 1) + a ^ (k + 1) := by ring
              omega
          _ ≤ (a + 1) ^ (k + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) hstep
          _ = (a + 1) ^ (k + 2) := (pow_succ (a + 1) (k + 1)).symm
  have h1 := hbin (M - 1) M (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h1
  have h2 : 2 * (M - 1) ^ M ≤ (M - 1) ^ M + M * (M - 1) ^ (M - 1) := by
    have hpow : (M - 1) ^ M = (M - 1) ^ (M - 1) * (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega]
      exact pow_succ (M - 1) (M - 1)
    have hle : (M - 1) * (M - 1) ^ (M - 1) ≤ M * (M - 1) ^ (M - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm] at hpow
    omega
  exact h2.trans h1

/-- Counting `m`-bit strings whose `binaryValue` satisfies a predicate `P` equals counting
naturals `< 2 ^ m` satisfying `P`. -/
private lemma card_filter_binaryValue_eq (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : Fin m → Bool =>
        P (Cslib.BitString.binaryValue (List.ofFn u))).card =
      ((Finset.range (2 ^ m)).filter P).card := by
  refine Finset.card_bij (fun u _ => Cslib.BitString.binaryValue (List.ofFn u)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hu⟩
    simpa [List.length_ofFn] using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn u)
  · intro u₁ _ u₂ _ heq
    have hlist : List.ofFn u₁ = List.ofFn u₂ :=
      Cslib.BitString.binaryValue_injective_of_length_eq (by simp) heq
    exact List.ofFn_injective hlist
  · intro k hk
    obtain ⟨hk_lt, hkP⟩ := Finset.mem_filter.mp hk
    obtain ⟨u, hu⟩ := Cslib.BitString.exists_binaryValue_eq (Finset.mem_range.mp hk_lt)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm ▸ hkP⟩, hu⟩

private lemma isSquare_toNat_iff {z : ℤ} (hz : 0 < z) :
    IsSquare z.toNat ↔ IsSquare z := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
    rw [← hcast, hk, Nat.cast_mul]
  · rintro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have hcast : ((k.natAbs * k.natAbs : ℕ) : ℤ) = z := by
      rw [Nat.cast_mul, Int.natAbs_mul_self', ← hk]
    exact Int.ofNat.inj (by
      change (z.toNat : ℤ) = ((k.natAbs * k.natAbs : ℕ) : ℤ)
      rw [Int.toNat_of_nonneg hz.le, hcast])

/-- **Section 4.2 (`pb:perfect_square`, `arxiv.tex:410-445`)**: Assuming the Generalized Riemann
Hypothesis for Dirichlet $L$-functions (`DirichletGRH`), testing whether a valid integer
straight-line program computes a perfect square lies in `PromiseCoRP`. -/
theorem perfectSquareSLP_mem_promiseCoRP_of_grh (hGRH : DirichletGRH) :
    PerfectSquareSLP ∈ PromiseCoRP encIntSLP := by
  obtain ⟨q, hq2, hcard⟩ := card_witness_primes_ge_of_grh hGRH
  obtain ⟨isPrime, hisPrime_pt, hisPrime_iff⟩ := Cslib.Complexity.primes_mem_P
  -- Single trial `V₁`: decode random bits as `p`, test whether `p` is an odd prime with
  -- `J(P.evalMod p | p) = -1` (a witness that `P.eval` is not a square).
  let V₁ : IntSLP × List Bool → Bool := fun x =>
    let p := Cslib.BitString.binaryValue x.2
    isPrime p && !(p == 2) && (jacobiSym ((x.1.evalMod (max p 1) : ℕ) : ℤ) p == -1)
  have hV₁ : ComputableInPolyTime V₁ (encPair encIntSLP encBits) encBool := by
    have hP := ComputableInPolyTime.fst encIntSLP encBits
    have hu := ComputableInPolyTime.snd encIntSLP encBits
    have hp := ComputableInPolyTime.bitsBinaryValue.comp' hu
    have hprime := hisPrime_pt.comp' hp
    have hne2 := ComputableInPolyTime.bool_not.comp'
      (ComputableInPolyTime.beq hp (ComputableInPolyTime.const 2))
    have heval := computableInPolyTime_evalModPos.comp' (hP.prod hp)
    have hjac := ComputableInPolyTime.binary_jacobiSym' heval hp
    have hjacNeg := ComputableInPolyTime.beq hjac (ComputableInPolyTime.const (-1 : ℤ))
    have hand1 := ComputableInPolyTime.bool_and.comp' (hprime.prod hne2)
    exact ComputableInPolyTime.bool_and.comp' (hand1.prod hjacNeg)
  -- Repeat `4 * q(|P|)` independent trials of `V₁` to reduce the non-square miss rate to `≤ 1/2`.
  let qTrials : Polynomial ℕ := Polynomial.C 4 * q
  let V_RP : IntSLP × List Bool → Bool := Cslib.Complexity.repeatAny encIntSLP qTrials q V₁
  have hV_RP : ComputableInPolyTime V_RP (encPair encIntSLP encBits) encBool :=
    Cslib.Complexity.computableInPolyTime_repeatAny hV₁ qTrials q
  refine ⟨qTrials * q, V_RP, hV_RP, fun P => ?_⟩
  have hlen_eval : (qTrials * q).eval (encIntSLP P).length =
      qTrials.eval (encIntSLP P).length * q.eval (encIntSLP P).length := Polynomial.eval_mul
  constructor
  · -- `P ∈ PerfectSquareSLPᶜ.yes = PerfectSquareSLP.no`: valid, positive, non-square.
    rintro ⟨hval, hpos, hnsq⟩
    set L : ℕ := (encIntSLP P).length
    set m : ℕ := q.eval L
    have hm2 : 2 ≤ m := hq2 L
    have hqT : qTrials.eval L = 4 * m := by simp [qTrials, m]
    set a : ℕ := P.eval.toNat
    have ha_cast : (a : ℤ) = P.eval := Int.toNat_of_nonneg hpos.le
    have ha_pos : 0 < a := by omega
    have ha_nsq : ¬IsSquare a := fun h => hnsq ((isSquare_toNat_iff hpos).mp h)
    have ha_le : a ≤ 2 ^ (2 ^ L) := by
      have habs := IntSLP.eval_abs_le_two_pow_two_pow hval
      have h1 : P.eval ≤ (2 : ℤ) ^ (2 ^ P.size) := (le_abs_self _).trans habs
      have h2 : a ≤ 2 ^ (2 ^ P.size) := by
        have : (a : ℤ) ≤ ((2 ^ (2 ^ P.size) : ℕ) : ℤ) := by
          rw [ha_cast]; exact_mod_cast h1
        exact_mod_cast this
      exact h2.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (size_le_length_encIntSLP P)))
    have hwit := hcard L a ha_pos ha_nsq ha_le
    -- Match `V₁ (P, List.ofFn u) = true` with the witness-prime predicate on `binaryValue`.
    have hV₁_iff : ∀ u : Fin m → Bool,
        V₁ (P, List.ofFn u) = true ↔
          let p := Cslib.BitString.binaryValue (List.ofFn u)
          p.Prime ∧ p ≠ 2 ∧ jacobiSym (a : ℤ) p = -1 := by
      intro u
      set p := Cslib.BitString.binaryValue (List.ofFn u)
      simp only [V₁, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
      constructor
      · rintro ⟨⟨hp_b, hp2⟩, hJ⟩
        have hp_pr : p.Prime := (hisPrime_iff p).mpr hp_b
        have hmax : max p 1 = p := Nat.max_eq_left hp_pr.one_lt.le
        change jacobiSym ((P.evalMod (max p 1) : ℕ) : ℤ) p = -1 at hJ
        rw [hmax, IntSLP.evalMod_eq_emod hval hp_pr.pos, ← ha_cast, ← jacobiSym.mod_left] at hJ
        exact ⟨hp_pr, hp2, hJ⟩
      · rintro ⟨hp_pr, hp2, hJ⟩
        have hmax : max p 1 = p := Nat.max_eq_left hp_pr.one_lt.le
        refine ⟨⟨(hisPrime_iff p).mp hp_pr, hp2⟩, ?_⟩
        change jacobiSym ((P.evalMod (max p 1) : ℕ) : ℤ) p = -1
        rw [hmax, IntSLP.evalMod_eq_emod hval hp_pr.pos, ← ha_cast, ← jacobiSym.mod_left]
        exact hJ
    set W := ((Finset.range (2 ^ m)).filter
      (fun p => p.Prime ∧ p ≠ 2 ∧ jacobiSym (a : ℤ) p = -1)).card
    set R := (Finset.univ.filter fun u : Fin m → Bool => V₁ (P, List.ofFn u) = false).card
    have hW_eq : (Finset.univ.filter fun u : Fin m → Bool =>
        V₁ (P, List.ofFn u) = true).card = W := by
      dsimp only [W]
      rw [← card_filter_binaryValue_eq m (fun p => p.Prime ∧ p ≠ 2 ∧ jacobiSym (a : ℤ) p = -1)]
      exact congrArg Finset.card (Finset.filter_congr fun u _ => hV₁_iff u)
    have hsum_WR : W + R = 2 ^ m := by
      rw [← hW_eq]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m → Bool)))
        (p := fun u => V₁ (P, List.ofFn u) = true)
      have hcard_univ : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcard_univ] at hpart
      convert hpart using 2
      exact congrArg Finset.card (Finset.filter_congr fun u _ => by simp)
    have hR_bound : 4 * m * R ≤ (4 * m - 1) * 2 ^ m := by
      have hwit' : 2 ^ m ≤ 4 * m * W := hwit
      have h1 : 4 * m * W + 4 * m * R = 4 * m * 2 ^ m := by
        rw [← Nat.mul_add, hsum_WR]
      have h2 : (4 * m - 1) * 2 ^ m + 2 ^ m = 4 * m * 2 ^ m := by
        have h4m : 1 ≤ 4 * m := by omega
        calc (4 * m - 1) * 2 ^ m + 2 ^ m = (4 * m - 1 + 1) * 2 ^ m := by ring
          _ = 4 * m * 2 ^ m := by rw [Nat.sub_add_cancel h4m]
      omega
    have hfail_pow : 2 * R ^ (4 * m) ≤ (2 ^ m) ^ (4 * m) := by
      have hpos_pow : 0 < (4 * m) ^ (4 * m) := Nat.pow_pos (by omega)
      refine Nat.le_of_mul_le_mul_right ?_ hpos_pow
      calc 2 * R ^ (4 * m) * (4 * m) ^ (4 * m)
          = 2 * (4 * m * R) ^ (4 * m) := by rw [mul_assoc, ← mul_pow, Nat.mul_comm R (4 * m)]
        _ ≤ 2 * ((4 * m - 1) * 2 ^ m) ^ (4 * m) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hR_bound (4 * m))
        _ = (2 * (4 * m - 1) ^ (4 * m)) * (2 ^ m) ^ (4 * m) := by rw [mul_pow]; ring
        _ ≤ (4 * m) ^ (4 * m) * (2 ^ m) ^ (4 * m) :=
            Nat.mul_le_mul_right _ (two_mul_pred_pow_le_pow (by omega))
        _ = (2 ^ m) ^ (4 * m) * (4 * m) ^ (4 * m) := Nat.mul_comm _ _
    have hcard_false : (Finset.univ.filter fun x : Fin ((qTrials * q).eval L) → Bool =>
        V_RP (P, List.ofFn x) = false).card = R ^ (4 * m) := by
      have hcast_card : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) (f : List Bool → Bool),
          (Finset.univ.filter fun x : Fin n₁ → Bool => f (List.ofFn x) = false).card =
            (Finset.univ.filter fun x : Fin n₂ → Bool => f (List.ofFn x) = false).card := by
        rintro n₁ _ rfl f; rfl
      rw [hcast_card hlen_eval (fun w => V_RP (P, w))]
      have hrep := Cslib.Complexity.card_filter_repeatAny_eq_false (enc := encIntSLP)
        (q := qTrials) (p := q) (V := V₁) P
      simpa only [V_RP, hqT, L, m, R] using hrep
    have htot := Cslib.Complexity.acceptCount_add_card_filter_eq_false (V := V_RP) (a := P)
      (n := (qTrials * q).eval L)
    rw [hcard_false] at htot
    have hpow_eq : (2 ^ m) ^ (4 * m) = 2 ^ ((qTrials * q).eval L) := by
      rw [← pow_mul, hlen_eval, hqT, Nat.mul_comm m (4 * m)]
    omega
  · -- `P ∈ PerfectSquareSLPᶜ.no = PerfectSquareSLP.yes`: `P.IsValid ∧ 0 < P.eval ∧ IsSquare P.eval`
    rintro ⟨hval, _, ⟨k, hk⟩⟩ x
    have hV₁_false : ∀ u : List Bool, V₁ (P, u) = false := by
      intro u
      by_contra hne
      have ht : V₁ (P, u) = true := Bool.eq_true_of_not_eq_false hne
      set p := Cslib.BitString.binaryValue u
      simp only [V₁, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at ht
      rcases ht with ⟨⟨hp_b, _⟩, hJ⟩
      have hp_pr : p.Prime := (hisPrime_iff p).mpr hp_b
      have hmax : max p 1 = p := Nat.max_eq_left hp_pr.one_lt.le
      change jacobiSym ((P.evalMod (max p 1) : ℕ) : ℤ) p = -1 at hJ
      rw [hmax, IntSLP.evalMod_eq_emod hval hp_pr.pos, ← jacobiSym.mod_left, hk,
        jacobiSym.mul_left] at hJ
      have hnn : 0 ≤ jacobiSym k p * jacobiSym k p := mul_self_nonneg _
      omega
    have hfalse : V_RP (P, List.ofFn x) ≠ true := by
      intro ht
      have ht' : Cslib.Complexity.repeatAny encIntSLP qTrials q V₁ (P, List.ofFn x) = true := ht
      have hex_y : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) (y : Fin n₁ → Bool),
          ∃ z : Fin n₂ → Bool, List.ofFn z = List.ofFn y := by
        rintro n₁ _ rfl y; exact ⟨y, rfl⟩
      obtain ⟨y, hy_eq⟩ := hex_y hlen_eval x
      have hy : Cslib.Complexity.repeatAny encIntSLP qTrials q V₁ (P, List.ofFn y) = true :=
        hy_eq.symm ▸ ht'
      obtain ⟨i, hi⟩ := (Cslib.Complexity.repeatAny_ofFn_eq_true_iff P y).mp hy
      exact absurd (hV₁_false _) (by rw [hi]; decide)
    exact Bool.eq_false_iff.mpr hfalse

/-! ### Section 4.1 (Algorithm 1 & Theorem 3): Turing Reduction `SSRSLP ≤_T OneDimSSRSLP` -/

/-- Default dummy term for total `List.getD` indexing on `SSRSLPInstance.terms`. -/
private def defaultSSRTerm : IntSLP × Bool := (⟨[]⟩, false)

/-- Polynomial-time query generator implementing Algorithm 1 (`alg:general_scheme`,
`arxiv.tex:392-409`): given an `SSRSLPInstance` and random bits `r`, it runs `2L + 2` independent
trials of the one-sided-error non-square tester `V_RP` on each pairwise product `P_i * P_j`,
groups terms by their earliest equivalent representative `j ≤ i`, and emits the encoded
one-dimensional `SSRSLPInstance` for each class. -/
private noncomputable def alg1Queries (p_RP boundMul : Polynomial ℕ)
    (V_RP : IntSLP × List Bool → Bool) (x : SSRSLPInstance × List Bool) : List (List Bool) :=
  let inst := x.1
  let r := x.2
  let L := (encSSRSLPInstance inst).length
  let K := 2 * L + 2
  let W := (p_RP.comp boundMul).eval L
  let rows := Cslib.BitString.listRows K W r
  let n := inst.terms.length
  let isSq (Q : IntSLP) : Bool :=
    !(rows.any fun row => V_RP (Q, row.take (p_RP.eval (encIntSLP Q).length)))
  let rep (i : ℕ) : ℕ :=
    ((List.range (i + 1)).find? fun j =>
      isSq ((inst.terms.getD i defaultSSRTerm).1.mul (inst.terms.getD j defaultSSRTerm).1)).getD i
  let reps := (List.range n).filter fun j => rep j == j
  reps.map fun j =>
    encSSRSLPInstance ⟨((List.range n).filter fun i => rep i == j).map fun i =>
      inst.terms.getD i defaultSSRTerm⟩

/-- `alg1Queries` is computable in polynomial time whenever `V_RP` is. -/
private theorem computableInPolyTime_alg1Queries (p_RP boundMul : Polynomial ℕ)
    {V_RP : IntSLP × List Bool → Bool}
    (hV_RP : ComputableInPolyTime V_RP (encPair encIntSLP encBits) encBool) :
    ComputableInPolyTime (alg1Queries p_RP boundMul V_RP)
      (encPair encSSRSLPInstance encBits) (encList encBits) := by
  let encX := encPair encSSRSLPInstance encBits
  have hinst : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool => x.1) encX
      encSSRSLPInstance := ComputableInPolyTime.fst _ _
  have hr : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool => x.2) encX encBits :=
    ComputableInPolyTime.snd _ _
  have hL : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool =>
      (encSSRSLPInstance x.1).length) encX encUnary :=
    (ComputableInPolyTime.encoding_length encSSRSLPInstance).comp hinst
  have hK : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool =>
      2 * (encSSRSLPInstance x.1).length + 2) encX encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hL)
      (ComputableInPolyTime.const 2)
  have hW : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool =>
      (p_RP.comp boundMul).eval (encSSRSLPInstance x.1).length) encX encUnary :=
    (ComputableInPolyTime.unary_eval (p_RP.comp boundMul)).comp hL
  have hrows : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool =>
      Cslib.BitString.listRows (2 * (encSSRSLPInstance x.1).length + 2)
        ((p_RP.comp boundMul).eval (encSSRSLPInstance x.1).length) x.2)
      encX (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hK hW hr
  have hterms : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool => x.1.terms) encX
      (encList (encPair encIntSLP encBool)) := poly_inst_terms.comp hinst
  have hn : ComputableInPolyTime (fun x : SSRSLPInstance × List Bool => x.1.terms.length)
      encX encUnary :=
    (ComputableInPolyTime.length_list (encPair encIntSLP encBool)).comp hterms
  -- Step 1: `isSq` on `(x, Q)` is polytime.
  let isSqFn : (SSRSLPInstance × List Bool) × IntSLP → Bool := fun p =>
    !((Cslib.BitString.listRows (2 * (encSSRSLPInstance p.1.1).length + 2)
        ((p_RP.comp boundMul).eval (encSSRSLPInstance p.1.1).length) p.1.2).any fun row =>
      V_RP (p.2, row.take (p_RP.eval (encIntSLP p.2).length)))
  have hisSq : ComputableInPolyTime isSqFn (encPair encX encIntSLP) encBool := by
    let encXQ := encPair encX encIntSLP
    have hx' : ComputableInPolyTime (fun p : (SSRSLPInstance × List Bool) × IntSLP => p.1)
        encXQ encX := ComputableInPolyTime.fst _ _
    have hQ' : ComputableInPolyTime (fun p : (SSRSLPInstance × List Bool) × IntSLP => p.2)
        encXQ encIntSLP := ComputableInPolyTime.snd _ _
    have hrows' : ComputableInPolyTime
        (fun p : (SSRSLPInstance × List Bool) × IntSLP =>
          Cslib.BitString.listRows (2 * (encSSRSLPInstance p.1.1).length + 2)
            ((p_RP.comp boundMul).eval (encSSRSLPInstance p.1.1).length) p.1.2)
        encXQ (encList encBits) := hrows.comp hx'
    have htest : ComputableInPolyTime
        (fun q : ((SSRSLPInstance × List Bool) × IntSLP) × List Bool =>
          V_RP (q.1.2, q.2.take (p_RP.eval (encIntSLP q.1.2).length)))
        (encPair encXQ encBits) encBool := by
      let encXQR := encPair encXQ encBits
      have hQ'' : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × IntSLP) × List Bool => q.1.2)
          encXQR encIntSLP := hQ'.comp (ComputableInPolyTime.fst _ _)
      have hrow'' : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × IntSLP) × List Bool => q.2)
          encXQR encBits := ComputableInPolyTime.snd _ _
      have hmQ : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × IntSLP) × List Bool =>
            p_RP.eval (encIntSLP q.1.2).length) encXQR encUnary :=
        (ComputableInPolyTime.unary_eval p_RP).comp
          ((ComputableInPolyTime.encoding_length encIntSLP).comp hQ'')
      have htake : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × IntSLP) × List Bool =>
            q.2.take (p_RP.eval (encIntSLP q.1.2).length)) encXQR encBits :=
        ComputableInPolyTime.bitsTakeWithInput hrow'' hmQ
      exact hV_RP.comp (hQ''.prod htake)
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWithInput hrows' htest)
  -- Step 2: `rep` on `(x, i)` is polytime.
  let repFn : (SSRSLPInstance × List Bool) × ℕ → ℕ := fun p =>
    ((List.range (p.2 + 1)).find? fun j =>
      isSqFn (p.1, (p.1.1.terms.getD p.2 defaultSSRTerm).1.mul
        (p.1.1.terms.getD j defaultSSRTerm).1)).getD p.2
  have hrep : ComputableInPolyTime repFn (encPair encX encUnary) encUnary := by
    let encXI := encPair encX encUnary
    have hx' : ComputableInPolyTime (fun p : (SSRSLPInstance × List Bool) × ℕ => p.1)
        encXI encX := ComputableInPolyTime.fst _ _
    have hi' : ComputableInPolyTime (fun p : (SSRSLPInstance × List Bool) × ℕ => p.2)
        encXI encUnary := ComputableInPolyTime.snd _ _
    have hrange : ComputableInPolyTime
        (fun p : (SSRSLPInstance × List Bool) × ℕ => List.range (p.2 + 1))
        encXI (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hi' (ComputableInPolyTime.const 1))
    have hpred : ComputableInPolyTime
        (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ =>
          isSqFn (q.1.1, (q.1.1.1.terms.getD q.1.2 defaultSSRTerm).1.mul
            (q.1.1.1.terms.getD q.2 defaultSSRTerm).1))
        (encPair encXI encUnary) encBool := by
      let encXIJ := encPair encXI encUnary
      have hq1 : ComputableInPolyTime (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ => q.1)
          encXIJ encXI := ComputableInPolyTime.fst _ _
      have hx'' : ComputableInPolyTime (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ => q.1.1)
          encXIJ encX := hx'.comp hq1
      have hi'' : ComputableInPolyTime (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ => q.1.2)
          encXIJ encUnary := hi'.comp hq1
      have hj'' : ComputableInPolyTime (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ => q.2)
          encXIJ encUnary := ComputableInPolyTime.snd _ _
      have hterms'' : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ => q.1.1.1.terms)
          encXIJ (encList (encPair encIntSLP encBool)) := hterms.comp hx''
      have hti : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ =>
            (q.1.1.1.terms.getD q.1.2 defaultSSRTerm).1) encXIJ encIntSLP :=
        (ComputableInPolyTime.fst encIntSLP encBool).comp
          (ComputableInPolyTime.listGetDWithInput hterms'' hi'' defaultSSRTerm)
      have htj : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ =>
            (q.1.1.1.terms.getD q.2 defaultSSRTerm).1) encXIJ encIntSLP :=
        (ComputableInPolyTime.fst encIntSLP encBool).comp
          (ComputableInPolyTime.listGetDWithInput hterms'' hj'' defaultSSRTerm)
      have hprod : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ =>
            (q.1.1.1.terms.getD q.1.2 defaultSSRTerm).1.mul
              (q.1.1.1.terms.getD q.2 defaultSSRTerm).1) encXIJ encIntSLP :=
        computableInPolyTime_mulSLP.comp (hti.prod htj)
      exact hisSq.comp (hx''.prod hprod)
    exact ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.findWithInput hrange hpred) hi'
  -- Step 3: `reps` and each `subInst` are polytime.
  have hrangeN : ComputableInPolyTime
      (fun x : SSRSLPInstance × List Bool => List.range x.1.terms.length)
      encX (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hreps : ComputableInPolyTime
      (fun x : SSRSLPInstance × List Bool =>
        (List.range x.1.terms.length).filter fun j => repFn (x, j) == j)
      encX (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrangeN
      (ComputableInPolyTime.unary_beq hrep (ComputableInPolyTime.snd encX encUnary))
  have hsubEnc : ComputableInPolyTime
      (fun p : (SSRSLPInstance × List Bool) × ℕ =>
        encSSRSLPInstance
          ⟨((List.range p.1.1.terms.length).filter fun i => repFn (p.1, i) == p.2).map fun i =>
            p.1.1.terms.getD i defaultSSRTerm⟩)
      (encPair encX encUnary) encBits := by
    let encXJ := encPair encX encUnary
    have hx' : ComputableInPolyTime (fun p : (SSRSLPInstance × List Bool) × ℕ => p.1)
        encXJ encX := ComputableInPolyTime.fst _ _
    have hj' : ComputableInPolyTime (fun p : (SSRSLPInstance × List Bool) × ℕ => p.2)
        encXJ encUnary := ComputableInPolyTime.snd _ _
    have hrangeN' : ComputableInPolyTime
        (fun p : (SSRSLPInstance × List Bool) × ℕ => List.range p.1.1.terms.length)
        encXJ (encList encUnary) := hrangeN.comp hx'
    have hfilt : ComputableInPolyTime
        (fun p : (SSRSLPInstance × List Bool) × ℕ =>
          (List.range p.1.1.terms.length).filter fun i => repFn (p.1, i) == p.2)
        encXJ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hrangeN' ?_
      let encXJI := encPair encXJ encUnary
      have hxi : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ => (q.1.1, q.2))
          encXJI (encPair encX encUnary) :=
        (hx'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
      have hj'' : ComputableInPolyTime
          (fun q : ((SSRSLPInstance × List Bool) × ℕ) × ℕ => q.1.2)
          encXJI encUnary := hj'.comp (ComputableInPolyTime.fst _ _)
      exact ComputableInPolyTime.unary_beq (hrep.comp hxi) hj''
    have hmap : ComputableInPolyTime
        (fun p : (SSRSLPInstance × List Bool) × ℕ =>
          ((List.range p.1.1.terms.length).filter fun i => repFn (p.1, i) == p.2).map fun i =>
            p.1.1.terms.getD i defaultSSRTerm)
        encXJ (encList (encPair encIntSLP encBool)) := by
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      exact ComputableInPolyTime.listGetDWithInput
        (hterms.comp (hx'.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) defaultSSRTerm
    exact (ComputableInPolyTime.of_eq (f := encSSRSLPInstance) (encOut := encBits)
      fun _ => rfl).comp (poly_inst_mk.comp hmap)
  exact ComputableInPolyTime.mapWithInput hreps hsubEnc

/-- Helper: elementary `4 * n ^ 2 ≤ 2 ^ (2 * L + 2)` when `n ≤ L`. -/
private lemma four_mul_sq_le_two_pow {n L : ℕ} (hn : n ≤ L) :
    4 * n ^ 2 ≤ 2 ^ (2 * L + 2) := by
  have h1 : n ≤ 2 ^ L := hn.trans (Nat.lt_two_pow_self.le)
  calc 4 * n ^ 2 ≤ 4 * (2 ^ L) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
    _ = 2 ^ 2 * 2 ^ (2 * L) := by rw [← pow_mul, Nat.mul_comm L 2]; norm_num
    _ = 2 ^ (2 * L + 2) := by rw [← pow_add, Nat.add_comm]

/-- Helper: `SSRSLPInstance.sum` on a list indexed by `List.range n` matches a `Fin n` sum. -/
private lemma ssrSLP_sum_eq_fin_sum (inst : SSRSLPInstance) :
    inst.sum = ∑ i : Fin inst.terms.length,
      signReal (inst.terms[i]).2 * Real.sqrt ((inst.terms[i]).1.eval : ℝ) :=
  inst.sum_eq_fin_sum

/-- Helper: `SSRSLPInstance.sum` on a filtered range equals the `Finset.filter` sum. -/
private lemma ssrSLP_sum_filter_range (inst : SSRSLPInstance) (P : ℕ → Bool) :
    (SSRSLPInstance.mk (((List.range inst.terms.length).filter P).map fun i =>
      inst.terms.getD i defaultSSRTerm)).sum =
    ∑ i ∈ Finset.univ.filter (fun i : Fin inst.terms.length => P i.val = true),
      signReal (inst.terms[i]).2 * Real.sqrt ((inst.terms[i]).1.eval : ℝ) := by
  set n := inst.terms.length
  let f : ℕ → ℝ := fun i =>
    signReal (inst.terms.getD i defaultSSRTerm).2 *
      Real.sqrt ((inst.terms.getD i defaultSSRTerm).1.eval : ℝ)
  have h1 : (SSRSLPInstance.mk (((List.range n).filter P).map fun i =>
      inst.terms.getD i defaultSSRTerm)).sum = (((List.range n).filter P).map f).sum :=
    SSRSLPInstance.sum_mk_map _ _
  rw [h1]
  have hnodup : ((List.range n).filter P).Nodup := (List.nodup_range).filter P
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun (k : ℕ) (hk : k ∈ ((List.range n).filter P).toFinset) =>
      (⟨k, by
        have hmem := List.mem_toFinset.mp hk
        exact List.mem_range.mp (List.mem_filter.mp hmem).1⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k hk
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩
  · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
  · intro i hi
    have hPi := (Finset.mem_filter.mp hi).2
    refine ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, hPi⟩),
      rfl⟩
  · intro k hk
    have hlt : k < n := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
    simp only [List.getD_eq_getElem _ _ hlt]
    rfl

/-- Helper: polynomial evaluation on `ℕ` is monotone. -/
private lemma nat_poly_eval_mono {a b : ℕ} (h : a ≤ b) (p : Polynomial ℕ) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

/-- Sub-instances emitted by Algorithm 1 given a pairwise-square oracle `isSq`. -/
private def alg1SubInstances (inst : SSRSLPInstance) (isSq : IntSLP → Bool) :
    List SSRSLPInstance :=
  let n := inst.terms.length
  let rep (i : ℕ) : ℕ :=
    ((List.range (i + 1)).find? fun j =>
      isSq ((inst.terms.getD i defaultSSRTerm).1.mul (inst.terms.getD j defaultSSRTerm).1)).getD i
  let reps := (List.range n).filter fun j => rep j == j
  reps.map fun j =>
    ⟨((List.range n).filter fun i => rep i == j).map fun i => inst.terms.getD i defaultSSRTerm⟩

/-- Correctness of Algorithm 1's partition on a good random tape: whenever `isSq` accurately tests
whether pairwise products `P_i * P_j` are perfect squares, every emitted sub-instance satisfies
the `OneDimSSRSLP` promise and querying any `OneDimSSRSLP` oracle `A` on all of them decides
`inst.sum = 0`. -/
private lemma alg1SubInstances_sound (inst : SSRSLPInstance) (hallPos : inst.AllPositive)
    (isSq : IntSLP → Bool)
    (hisSq_iff : ∀ i j : Fin inst.terms.length,
      isSq ((inst.terms[i]).1.mul (inst.terms[j]).1) = true ↔
        IsSquare ((inst.terms[i]).1.eval * (inst.terms[j]).1.eval))
    (A : Set (List Bool))
    (hA : OneDimSSRSLP.SolvedBy fun b =>
      @decide (encSSRSLPInstance b ∈ A) (Classical.propDecidable _)) :
    ((alg1SubInstances inst isSq).map
      fun sub => @decide (encSSRSLPInstance sub ∈ A) (Classical.propDecidable _)).all id =
      @decide (inst.sum = 0) (Classical.propDecidable _) := by
  classical
  set n : ℕ := inst.terms.length
  let a : Fin n → ℕ := fun i => (inst.terms[i]).1.eval.toNat
  have ha_cast : ∀ i : Fin n, (a i : ℤ) = (inst.terms[i]).1.eval := fun i =>
    Int.toNat_of_nonneg (hallPos _ (List.getElem_mem i.isLt)).2.le
  have ha_pos : ∀ i : Fin n, 0 < a i := fun i => by
    have h : 0 < (inst.terms[i]).1.eval := (hallPos _ (List.getElem_mem i.isLt)).2
    rw [← ha_cast i] at h
    exact_mod_cast h
  have ha_sq_iff : ∀ i j : Fin n,
      IsSquare ((inst.terms[i]).1.eval * (inst.terms[j]).1.eval) ↔ IsSquare (a i * a j) := by
    intro i j
    have hpos_mul : 0 < (inst.terms[i]).1.eval * (inst.terms[j]).1.eval :=
      mul_pos (hallPos _ (List.getElem_mem i.isLt)).2 (hallPos _ (List.getElem_mem j.isLt)).2
    rw [← isSquare_toNat_iff hpos_mul]
    have htoNat : ((inst.terms[i]).1.eval * (inst.terms[j]).1.eval).toNat = a i * a j := by
      apply Int.ofNat.inj
      change ((((inst.terms[i]).1.eval * (inst.terms[j]).1.eval).toNat : ℕ) : ℤ) =
        ((a i * a j : ℕ) : ℤ)
      rw [Int.toNat_of_nonneg hpos_mul.le, Nat.cast_mul, ha_cast i, ha_cast j]
    rw [htoNat]
  have hrat_iff : ∀ i j : Fin n,
      isSq ((inst.terms[i]).1.mul (inst.terms[j]).1) = true ↔
        ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a j : ℝ) := by
    intro i j
    rw [hisSq_iff i j, ha_sq_iff i j, ← sqrt_div_mem_rat_iff_isSquare_mul (ha_pos j)]
    have hsj : Real.sqrt (a j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha_pos j))).ne'
    constructor
    · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq, div_mul_cancel₀ _ hsj]⟩
    · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq, mul_div_cancel_right₀ _ hsj]⟩
  let rep : ℕ → ℕ := fun i =>
    ((List.range (i + 1)).find? fun j =>
      isSq ((inst.terms.getD i defaultSSRTerm).1.mul (inst.terms.getD j defaultSSRTerm).1)).getD i
  let reps : List ℕ := (List.range n).filter fun j => rep j == j
  have hrep_le : ∀ i : Fin n, rep i.val ≤ i.val := fun i => by
    dsimp only [rep]
    cases hfind : (List.range (i.val + 1)).find? fun j =>
        isSq ((inst.terms.getD i.val defaultSSRTerm).1.mul
          (inst.terms.getD j defaultSSRTerm).1) with
    | none => simp
    | some j₀ =>
      simp only [Option.getD_some]
      exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
  have hrep_prop : ∀ i : Fin n,
      (∃ q : ℚ, Real.sqrt (a i : ℝ) =
        (q : ℝ) * Real.sqrt (a ⟨rep i.val, lt_of_le_of_lt (hrep_le i) i.isLt⟩ : ℝ)) ∧
      (∀ j : Fin n, j.val < rep i.val →
        ¬∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a j : ℝ)) := by
    intro i
    have hself : isSq ((inst.terms.getD i.val defaultSSRTerm).1.mul
        (inst.terms.getD i.val defaultSSRTerm).1) = true := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact (hisSq_iff i i).mpr ⟨(inst.terms[i]).1.eval, rfl⟩
    have hex : ∃ j ∈ List.range (i.val + 1),
        isSq ((inst.terms.getD i.val defaultSSRTerm).1.mul
          (inst.terms.getD j defaultSSRTerm).1) = true :=
      ⟨i.val, List.mem_range.mpr (Nat.lt_succ_self _), hself⟩
    obtain ⟨j₀, hj₀_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hj₀_mem := List.mem_of_find?_eq_some hj₀_find
    have hj₀_lt : j₀ ≤ i.val := Nat.lt_succ_iff.mp (List.mem_range.mp hj₀_mem)
    have hj₀_lt_n : j₀ < n := lt_of_le_of_lt hj₀_lt i.isLt
    let j₀Fin : Fin n := ⟨j₀, hj₀_lt_n⟩
    have hj₀_true : isSq ((inst.terms[i]).1.mul (inst.terms[j₀Fin]).1) = true := by
      have h1 := List.find?_some hj₀_find
      rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ hj₀_lt_n] at h1
      exact h1
    have hrep_eq : rep i.val = j₀ := by
      dsimp only [rep]
      rw [hj₀_find]
      rfl
    constructor
    · obtain ⟨q, hq⟩ := (hrat_iff i j₀Fin).mp hj₀_true
      refine ⟨q, ?_⟩
      have hfin : (⟨rep i.val, lt_of_le_of_lt (hrep_le i) i.isLt⟩ : Fin n) = j₀Fin :=
        Fin.ext hrep_eq
      rw [hfin]
      exact hq
    · intro j hj_lt hrat
      have hlt_j₀ : j.val < j₀ := by omega
      have htrue_j := (hrat_iff i j).mpr hrat
      obtain ⟨_, l₁, l₂, hl_eq, hl₁⟩ := List.find?_eq_some_iff_append.mp hj₀_find
      have hmem_l1 : j.val ∈ l₁ := by
        have hmem_all : j.val ∈ l₁ ++ j₀ :: l₂ := hl_eq ▸ List.mem_range.mpr (by omega)
        rw [List.mem_append, List.mem_cons] at hmem_all
        rcases hmem_all with h | rfl | h
        · exact h
        · omega
        · exfalso
          have hlt_all : ∀ x ∈ l₂, j₀ < x := by
            intro x hx
            have hsorted : (l₁ ++ j₀ :: l₂).Pairwise (· < ·) :=
              hl_eq ▸ List.pairwise_lt_range
            rw [List.pairwise_append] at hsorted
            exact (List.pairwise_cons.mp hsorted.2.1).1 x hx
          have := hlt_all j.val h; omega
      have hfalse_j := hl₁ j.val hmem_l1
      rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at hfalse_j
      change (!isSq ((inst.terms[i]).1.mul (inst.terms[j]).1)) = true at hfalse_j
      rw [htrue_j] at hfalse_j
      exact Bool.noConfusion hfalse_j
  have hrep_idem : ∀ i : Fin n, rep (rep i.val) = rep i.val := by
    intro i
    let ri : Fin n := ⟨rep i.val, lt_of_le_of_lt (hrep_le i) i.isLt⟩
    have hle2 := hrep_le ri
    by_contra hne
    have hlt : rep ri.val < rep i.val := lt_of_le_of_ne hle2 hne
    obtain ⟨q₁, hq₁⟩ := (hrep_prop i).1
    obtain ⟨q₂, hq₂⟩ := (hrep_prop ri).1
    let rri : Fin n := ⟨rep ri.val, lt_trans hlt ri.isLt⟩
    exact (hrep_prop i).2 rri hlt ⟨q₁ * q₂, by
      rw [hq₁, hq₂, Rat.cast_mul]; ring⟩
  have hrep_eq_iff : ∀ (i j : Fin n), rep j.val = j.val →
      (rep i.val = j.val ↔ ∃ q : ℚ, Real.sqrt (a i : ℝ) = (q : ℝ) * Real.sqrt (a j : ℝ)) := by
    intro i j hj_rep
    constructor
    · intro heq
      obtain ⟨q, hq⟩ := (hrep_prop i).1
      have hfin : (⟨rep i.val, lt_of_le_of_lt (hrep_le i) i.isLt⟩ : Fin n) = j := Fin.ext heq
      rw [hfin] at hq
      exact ⟨q, hq⟩
    · rintro ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, Rat.cast_zero, zero_mul] at hq
        exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha_pos i))).ne' hq
      let ri : Fin n := ⟨rep i.val, lt_of_le_of_lt (hrep_le i) i.isLt⟩
      obtain ⟨q₁, hq₁⟩ := (hrep_prop i).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hrep_prop j).2 ri (by rw [hj_rep]; exact hlt) ⟨q⁻¹ * q₁, by
          rw [Rat.cast_mul, Rat.cast_inv]
          have hqr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
          have : (q : ℝ) * Real.sqrt (a j : ℝ) = (q₁ : ℝ) * Real.sqrt (a ri : ℝ) :=
            hq.symm.trans hq₁
          field_simp [hqr]; linarith⟩
      · exact (hrep_prop i).2 j hgt ⟨q, hq⟩
  have hreps_lt : ∀ k : Fin reps.length, reps[k] < n := fun k =>
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem k.isLt)).1
  have hreps_fix : ∀ k : Fin reps.length, rep reps[k] = reps[k] := fun k =>
    beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem k.isLt)).2
  let idx : Fin reps.length → Fin n := fun k => ⟨reps[k], hreps_lt k⟩
  have hreps_sorted : reps.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hidx_strict : StrictMono idx := fun k₁ k₂ hlt =>
    List.pairwise_iff_getElem.mp hreps_sorted k₁.val k₂.val k₁.isLt k₂.isLt hlt
  have hli : LinearIndependent ℚ (fun k : Fin reps.length => Real.sqrt (a (idx k) : ℝ)) := by
    by_contra hdep
    obtain ⟨k₁, k₂, hlt, q, hq⟩ :=
      (sqrt_linearDependent_iff_pairwise (fun k => ha_pos (idx k))).mp hdep
    have hlt_n : (idx k₁).val < (idx k₂).val := hidx_strict hlt
    have hs2 : Real.sqrt (a (idx k₂) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha_pos (idx k₂)))).ne'
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, Rat.cast_zero] at hq
      have hs1 : Real.sqrt (a (idx k₁) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha_pos (idx k₁)))).ne'
      exact (div_ne_zero hs1 hs2) hq.symm
    have hrel : Real.sqrt (a (idx k₂) : ℝ) = ((q⁻¹ : ℚ) : ℝ) * Real.sqrt (a (idx k₁) : ℝ) := by
      rw [Rat.cast_inv]
      have hqr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
      have h1 : Real.sqrt (a (idx k₁) : ℝ) = (q : ℝ) * Real.sqrt (a (idx k₂) : ℝ) := by
        rw [hq, div_mul_cancel₀ _ hs2]
      field_simp [hqr]; linarith
    exact (hrep_prop (idx k₂)).2 (idx k₁) (by rw [hreps_fix k₂]; exact hlt_n) ⟨q⁻¹, hrel⟩
  have hspan : Submodule.span ℚ
      (Set.range fun k : Fin reps.length => Real.sqrt (a (idx k) : ℝ)) =
      Submodule.span ℚ (Set.range fun i : Fin n => Real.sqrt (a i : ℝ)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨idx k, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hri_lt : rep i.val < n := lt_of_le_of_lt (hrep_le i) i.isLt
      have hri_mem : rep i.val ∈ reps :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hri_lt, beq_iff_eq.mpr (hrep_idem i)⟩
      obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem hri_mem
      obtain ⟨q, hq⟩ := (hrep_prop i).1
      have hidx_k : idx ⟨k_nat, hk_lt⟩ = ⟨rep i.val, hri_lt⟩ := Fin.ext hk_eq
      rw [hq, ← hidx_k, ← Rat.smul_def]
      exact Submodule.smul_mem _ q (Submodule.subset_span ⟨⟨k_nat, hk_lt⟩, rfl⟩)
  let δ : Fin n → ℤ := fun i => if (inst.terms[i]).2 then -1 else 1
  have hδ_real : ∀ i : Fin n, (δ i : ℝ) = signReal (inst.terms[i]).2 := fun i => by
    dsimp only [δ]
    cases (inst.terms[i]).2 <;> simp
  have hsubsum := (sqrt_subsum_decomposition ha_pos δ hli hspan).2
  have hinst_sum : inst.sum = ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ) := by
    rw [ssrSLP_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hδ_real i, ← ha_cast i, Int.cast_natCast]
  let subInst : ℕ → SSRSLPInstance := fun j =>
    ⟨((List.range n).filter fun i => rep i == j).map fun i => inst.terms.getD i defaultSSRTerm⟩
  have hsub_promise : ∀ k : Fin reps.length,
      (subInst reps[k]).AllPositive ∧ Module.finrank ℚ (subInst reps[k]).sqrtSpan = 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp ht
      have hi_lt : i < n := List.mem_range.mp (List.mem_filter.mp hi_mem).1
      rw [List.getD_eq_getElem _ _ hi_lt]
      exact hallPos _ (List.getElem_mem hi_lt)
    · have hspan_eq : (subInst reps[k]).sqrtSpan =
          Submodule.span ℚ {Real.sqrt (a (idx k) : ℝ)} := by
        apply le_antisymm
        · rw [SSRSLPInstance.sqrtSpan_le_iff]
          intro t ht
          obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp ht
          have hi_f := List.mem_filter.mp hi_mem
          have hi_lt : i < n := List.mem_range.mp hi_f.1
          have hi_rep : rep i = reps[k] := beq_iff_eq.mp hi_f.2
          let iFin : Fin n := ⟨i, hi_lt⟩
          obtain ⟨q, hq⟩ := (hrep_eq_iff iFin (idx k) (hreps_fix k)).mp hi_rep
          rw [List.getD_eq_getElem _ _ hi_lt]
          change Real.sqrt ((inst.terms[iFin]).1.eval : ℝ) ∈ _
          rw [← ha_cast iFin, Int.cast_natCast, hq, ← Rat.smul_def]
          exact Submodule.smul_mem _ q (Submodule.subset_span rfl)
        · rw [Submodule.span_singleton_le_iff_mem]
          have hmem_k : inst.terms[idx k] ∈ (subInst reps[k]).terms := by
            refine List.mem_map.mpr ⟨reps[k], List.mem_filter.mpr
              ⟨List.mem_range.mpr (hreps_lt k), beq_iff_eq.mpr (hreps_fix k)⟩, ?_⟩
            exact List.getD_eq_getElem _ _ (hreps_lt k)
          have hmem_s := SSRSLPInstance.sqrt_mem_sqrtSpan hmem_k
          rwa [← ha_cast (idx k), Int.cast_natCast] at hmem_s
      rw [hspan_eq]
      exact finrank_span_singleton
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ha_pos (idx k)))).ne'
  have hsubs_eq : alg1SubInstances inst isSq = reps.map subInst := rfl
  rw [hsubs_eq, List.map_map, Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_map, Function.comp_apply, id_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq]
  rw [hinst_sum, hsubsum]
  constructor
  · intro hall k
    have hmem_A : encSSRSLPInstance (subInst reps[k]) ∈ A :=
      hall reps[k] (List.getElem_mem k.isLt)
    obtain ⟨hpos_k, hdim_k⟩ := hsub_promise k
    have hsum0 : (subInst reps[k]).sum = 0 := by
      by_contra hne
      have hno : subInst reps[k] ∈ OneDimSSRSLP.no := ⟨hpos_k, hdim_k, hne⟩
      have hA_no := hA.2 (subInst reps[k]) hno
      simp only [decide_eq_false_iff_not] at hA_no
      exact hA_no hmem_A
    rw [ssrSLP_sum_filter_range] at hsum0
    rw [← hsum0]
    refine Finset.sum_congr ?_ fun i _ => ?_
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      exact (hrep_eq_iff i (idx k) (hreps_fix k)).symm
    · rw [hδ_real i, ← ha_cast i, Int.cast_natCast]
  · intro hall j hj
    obtain ⟨k_nat, hk_lt, rfl⟩ := List.getElem_of_mem hj
    let k : Fin reps.length := ⟨k_nat, hk_lt⟩
    obtain ⟨hpos_k, hdim_k⟩ := hsub_promise k
    have hsum0 : (subInst reps[k]).sum = 0 := by
      rw [ssrSLP_sum_filter_range]
      have hk0 := hall k
      rw [← hk0]
      refine Finset.sum_congr ?_ fun i _ => ?_
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
        exact hrep_eq_iff i (idx k) (hreps_fix k)
      · rw [hδ_real i, ← ha_cast i, Int.cast_natCast]
    have hyes : subInst reps[k] ∈ OneDimSSRSLP.yes := ⟨hpos_k, hdim_k, hsum0⟩
    have hA_yes := hA.1 (subInst reps[k]) hyes
    exact of_decide_eq_true hA_yes

/-- **Theorem 3 (`thm:Turing_reduction`, Algorithm 1, `arxiv.tex:391-409`)**: Assuming
`DirichletGRH`, `SSRSLP` is randomized polynomial-time Turing reducible to the one-dimensional
promise problem `OneDimSSRSLP`. -/
theorem ssrSLP_turing_reducible_oneDimSSRSLP_of_grh (hGRH : DirichletGRH) :
    SSRSLP ∈ PromiseBPPWithPromiseOracle OneDimSSRSLP encSSRSLPInstance encSSRSLPInstance := by
  -- Extract the `PromiseRP` solver `V_RP` for `PerfectSquareSLPᶜ`.
  obtain ⟨p_RP, V_RP, hV_RP, hSolves_RP⟩ := perfectSquareSLP_mem_promiseCoRP_of_grh hGRH
  -- Obtain a polynomial upper bound `boundMul` on `|encIntSLP (P.mul Q)|` for terms of `inst`.
  obtain ⟨c_m, d_m, hmul_bound⟩ := computableInPolyTime_mulSLP.polyBounded_length.exists_le
  let boundMul : Polynomial ℕ := Polynomial.C c_m * (Polynomial.C 3 * Polynomial.X + 2) ^ d_m
  have hmul_le : ∀ (inst : SSRSLPInstance) (t₁ t₂ : IntSLP × Bool),
      t₁ ∈ inst.terms → t₂ ∈ inst.terms →
      (encIntSLP (t₁.1.mul t₂.1)).length ≤ boundMul.eval (encSSRSLPInstance inst).length := by
    intro inst t₁ t₂ ht₁ ht₂
    have h1 := length_encIntSLP_mem_le ht₁
    have h2 := length_encIntSLP_mem_le ht₂
    have hpair : (encPair encIntSLP encIntSLP (t₁.1, t₂.1)).length + 1 ≤
        3 * (encSSRSLPInstance inst).length + 2 := by
      simp only [length_encPair]; omega
    calc (encIntSLP (t₁.1.mul t₂.1)).length
        ≤ c_m * ((encPair encIntSLP encIntSLP (t₁.1, t₂.1)).length + 1) ^ d_m :=
          hmul_bound (t₁.1, t₂.1)
      _ ≤ c_m * (3 * (encSSRSLPInstance inst).length + 2) ^ d_m :=
          Nat.mul_le_mul_left c_m (Nat.pow_le_pow_left hpair d_m)
      _ = boundMul.eval (encSSRSLPInstance inst).length := by
          simp [boundMul]
  -- Coin polynomial: `K(L) * W(L)` where `K(L) = 2 * L + 2` and `W(L) = p_RP(boundMul(L))`.
  let p_alg : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X + 2) * (p_RP.comp boundMul)
  -- Deterministic oracle program: compute queries with `alg1Queries`, query oracle on all of them,
  -- and accept iff every one-dimensional sub-instance is accepted.
  let prog : SSRSLPInstance × List Bool → WordQueryComp Unit Bool := fun x =>
    (fun ans : List Bool => ans.all id) <$> queryWords (alg1Queries p_RP boundMul V_RP x)
  have hprog_ppt : Cslib.Probability.IsOraclePPTOn (encPair encSSRSLPInstance encBits) encBool
      (fun x => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (prog x)) := by
    have hq := computableInPolyTime_alg1Queries p_RP boundMul hV_RP
    have hstep := (isOraclePPTOn_queryWords.preprocess hq).map
      (ComputableInPolyTime.bitsAllWithInput (test := fun _ b => b)
        ComputableInPolyTime.id' (ComputableInPolyTime.snd encBits encBool))
    simpa only [prog, Cslib.OracleComp.interpret_map, Function.id_def] using hstep
  refine ⟨p_alg, prog, hprog_ppt, fun A hA inst => ?_⟩
  classical
  -- Semantic output of `prog` against language oracle `A`.
  have hprog_eval : ∀ r : List Bool,
      Cslib.OracleComp.interpret (m := Id) (languageOracle A) (prog (inst, r)) =
        ((alg1Queries p_RP boundMul V_RP (inst, r)).map
          fun w => @decide (w ∈ A) (Classical.propDecidable _)).all id := by
    intro r
    rw [show prog (inst, r) =
        (fun ans : List Bool => ans.all id) <$>
          queryWords (alg1Queries p_RP boundMul V_RP (inst, r))
      from rfl, Cslib.OracleComp.interpret_map, interpret_queryWords]
    rfl
  set L : ℕ := (encSSRSLPInstance inst).length
  set K : ℕ := 2 * L + 2
  set W : ℕ := (p_RP.comp boundMul).eval L
  have hp_alg_eval : p_alg.eval L = K * W := by simp [p_alg, K, W]
  -- Core soundness lemma: for any `inst` with `inst.AllPositive`, on at least `2/3` of all random
  -- tapes `r`, `prog (inst, List.ofFn r)` equals `decide (inst.sum = 0)`.
  have hcore : inst.AllPositive →
      2 * 2 ^ p_alg.eval L ≤
        3 * (Finset.univ.filter fun r : Fin (p_alg.eval L) → Bool =>
          Cslib.OracleComp.interpret (m := Id) (languageOracle A) (prog (inst, List.ofFn r)) =
            @decide (inst.sum = 0) (Classical.propDecidable _)).card := by
    intro hallPos
    set n : ℕ := inst.terms.length
    have hnL : n ≤ L := terms_length_le_length_encSSRSLPInstance inst
    -- Reindex from `Fin (p_alg.eval L)` to `Fin (K * W)`.
    suffices hKW : 2 * 2 ^ (K * W) ≤
        3 * (Finset.univ.filter fun r : Fin (K * W) → Bool =>
          Cslib.OracleComp.interpret (m := Id) (languageOracle A) (prog (inst, List.ofFn r)) =
            @decide (inst.sum = 0) (Classical.propDecidable _)).card by
      rw [hp_alg_eval]
      exact hKW
    let isSqAt (r : List Bool) (Q : IntSLP) : Bool :=
      !((Cslib.BitString.listRows K W r).any fun row =>
        V_RP (Q, row.take (p_RP.eval (encIntSLP Q).length)))
    -- Define the bad-tape predicate: some non-square product `P_i * P_j` is accepted as a square.
    let BadPair (r : Fin (K * W) → Bool) (ij : Fin n × Fin n) : Prop :=
      let Q := (inst.terms[ij.1]).1.mul (inst.terms[ij.2]).1
      ¬IsSquare Q.eval ∧ isSqAt (List.ofFn r) Q = true
    let AnyBad (r : Fin (K * W) → Bool) : Prop := ∃ ij : Fin n × Fin n, BadPair r ij
    -- Step A: For each pair `ij`, `2 ^ K * #{r | BadPair r ij} ≤ 2 ^ (K * W)`.
    have hpair_bad : ∀ ij : Fin n × Fin n,
        2 ^ K * (Finset.univ.filter fun r : Fin (K * W) → Bool => BadPair r ij).card ≤
          2 ^ (K * W) := by
      intro ij
      set P₁ := (inst.terms[ij.1]).1
      set P₂ := (inst.terms[ij.2]).1
      set Q := P₁.mul P₂
      by_cases hnsq : ¬IsSquare Q.eval
      · have hmem1 : inst.terms[ij.1] ∈ inst.terms := List.getElem_mem ij.1.isLt
        have hmem2 : inst.terms[ij.2] ∈ inst.terms := List.getElem_mem ij.2.isLt
        obtain ⟨hv1, hp1⟩ := hallPos _ hmem1
        obtain ⟨hv2, hp2⟩ := hallPos _ hmem2
        have hQ_val : Q.IsValid := IntSLP.mul_isValid hv1 hv2
        have hQ_pos : 0 < Q.eval := by
          rw [IntSLP.mul_eval hv1 hv2]
          exact mul_pos hp1 hp2
        have hQ_no : Q ∈ PerfectSquareSLPᶜ.yes := ⟨hQ_val, hQ_pos, hnsq⟩
        set mQ : ℕ := p_RP.eval (encIntSLP Q).length
        have hmQ_le : mQ ≤ W := by
          have hlenQ : (encIntSLP Q).length ≤ boundMul.eval L :=
            hmul_le inst _ _ hmem1 hmem2
          simpa [mQ, W, Polynomial.eval_comp] using nat_poly_eval_mono hlenQ p_RP
        -- Single-row failure probability is at most `1/2`.
        have hrow_half : 2 * (Finset.univ.filter fun u : Fin W → Bool =>
            V_RP (Q, (List.ofFn u).take mQ) = false).card ≤ 2 ^ W := by
          rw [Cslib.BitString.card_filter_take hmQ_le (fun w => V_RP (Q, w) = false)]
          have hhalf : 2 ^ mQ ≤ 2 * acceptCount V_RP Q mQ := (hSolves_RP Q).1 hQ_no
          have hsum := Cslib.Complexity.acceptCount_add_card_filter_eq_false
            (V := V_RP) (a := Q) (n := mQ)
          have hfail_mQ : 2 * (Finset.univ.filter fun v : Fin mQ → Bool =>
              V_RP (Q, List.ofFn v) = false).card ≤ 2 ^ mQ := by omega
          calc 2 * (2 ^ (W - mQ) * (Finset.univ.filter fun v : Fin mQ → Bool =>
                  V_RP (Q, List.ofFn v) = false).card)
              = 2 ^ (W - mQ) * (2 * (Finset.univ.filter fun v : Fin mQ → Bool =>
                  V_RP (Q, List.ofFn v) = false).card) := by ring
            _ ≤ 2 ^ (W - mQ) * 2 ^ mQ := Nat.mul_le_mul_left _ hfail_mQ
            _ = 2 ^ W := by rw [← pow_add, Nat.sub_add_cancel hmQ_le]
        -- Across `K` independent rows, failure probability is at most `2 ^ (-K)`.
        have hblock := Cslib.BitString.two_pow_mul_card_filter_forall_block_le (k := K) (m := W)
          (fun u => V_RP (Q, (List.ofFn u).take mQ) = false) hrow_half
        refine (Nat.mul_le_mul_left (2 ^ K) (Finset.card_le_card ?_)).trans hblock
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadPair, isSqAt,
          Bool.not_eq_true', List.any_eq_false] at hr ⊢
        intro k
        have hk_mem : List.ofFn (Cslib.BitString.block r k) ∈
            Cslib.BitString.listRows K W (List.ofFn r) := by
          rw [Cslib.BitString.listRows_ofFn]
          exact List.mem_ofFn.mpr ⟨k, rfl⟩
        exact Bool.eq_false_iff.mpr (hr.2 _ hk_mem)
      · have hempty : (Finset.univ.filter fun r : Fin (K * W) → Bool => BadPair r ij) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, BadPair]
          intro h
          exact hnsq h.1
        rw [hempty, Finset.card_empty, mul_zero]
        exact Nat.zero_le _
    -- Step B: Union bound over all `n ^ 2` pairs gives `4 * #{r | AnyBad r} ≤ 2 ^ (K * W)`.
    have hany_bad : 4 * (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r).card ≤
        2 ^ (K * W) := by
      have hsub : (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r) ⊆
          (Finset.univ : Finset (Fin n × Fin n)).biUnion
            (fun ij => Finset.univ.filter fun r : Fin (K * W) → Bool => BadPair r ij) := by
        intro r hr
        obtain ⟨ij, hij⟩ := (Finset.mem_filter.mp hr).2
        exact Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hij⟩⟩
      have h2K : 2 ^ K * (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r).card ≤
          n ^ 2 * 2 ^ (K * W) := by
        calc 2 ^ K * (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r).card
            ≤ 2 ^ K * ∑ ij : Fin n × Fin n,
                (Finset.univ.filter fun r : Fin (K * W) → Bool => BadPair r ij).card :=
              Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
          _ = ∑ ij : Fin n × Fin n,
                2 ^ K * (Finset.univ.filter fun r : Fin (K * W) → Bool => BadPair r ij).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _ij : Fin n × Fin n, 2 ^ (K * W) := Finset.sum_le_sum fun ij _ => hpair_bad ij
          _ = n ^ 2 * 2 ^ (K * W) := by simp [sq]
      by_cases hn0 : n = 0
      · have h0 : (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r).card = 0 := by
          rw [Finset.card_eq_zero]
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, AnyBad]; rintro ⟨⟨i, _⟩, _⟩; exact absurd i.isLt (by omega)
        rw [h0, mul_zero]; exact Nat.zero_le _
      · have h4n2 : 4 * n ^ 2 ≤ 2 ^ K := four_mul_sq_le_two_pow hnL
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (Nat.pos_of_ne_zero hn0) (n := 2))
        calc 4 * (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r).card * n ^ 2
            = (4 * n ^ 2) * (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r).card := by
              ring
          _ ≤ 2 ^ K * (Finset.univ.filter fun r : Fin (K * W) → Bool => AnyBad r).card :=
              Nat.mul_le_mul_right _ h4n2
          _ ≤ n ^ 2 * 2 ^ (K * W) := h2K
          _ = 2 ^ (K * W) * n ^ 2 := Nat.mul_comm _ _
    -- Step C: On every good tape (`¬AnyBad r`), `isSqAt (List.ofFn r)` is exact, so
    -- `alg1SubInstances_sound` applies.
    have hgood : ∀ r : Fin (K * W) → Bool, ¬AnyBad r →
        Cslib.OracleComp.interpret (m := Id) (languageOracle A) (prog (inst, List.ofFn r)) =
          @decide (inst.sum = 0) (Classical.propDecidable _) := by
      intro r hr_good
      have hisSq_iff : ∀ (i j : Fin n),
          isSqAt (List.ofFn r) ((inst.terms[i]).1.mul (inst.terms[j]).1) = true ↔
            IsSquare ((inst.terms[i]).1.eval * (inst.terms[j]).1.eval) := by
        intro i j
        have hmem1 : inst.terms[i] ∈ inst.terms := List.getElem_mem i.isLt
        have hmem2 : inst.terms[j] ∈ inst.terms := List.getElem_mem j.isLt
        obtain ⟨hv1, hp1⟩ := hallPos _ hmem1
        obtain ⟨hv2, hp2⟩ := hallPos _ hmem2
        set Q := (inst.terms[i]).1.mul (inst.terms[j]).1
        have hQ_eval : Q.eval = (inst.terms[i]).1.eval * (inst.terms[j]).1.eval :=
          IntSLP.mul_eval hv1 hv2
        rw [← hQ_eval]
        constructor
        · intro ht
          by_contra hnsq
          exact hr_good ⟨(i, j), hnsq, ht⟩
        · intro hsq
          have hQ_yes : Q ∈ PerfectSquareSLPᶜ.no :=
            ⟨IntSLP.mul_isValid hv1 hv2, by rw [hQ_eval]; exact mul_pos hp1 hp2, hsq⟩
          set mQ := p_RP.eval (encIntSLP Q).length
          have hmQ_le : mQ ≤ W := by
            have hlenQ : (encIntSLP Q).length ≤ boundMul.eval L :=
              hmul_le inst _ _ hmem1 hmem2
            simpa [mQ, W, Polynomial.eval_comp] using nat_poly_eval_mono hlenQ p_RP
          simp only [isSqAt, Bool.not_eq_true', List.any_eq_false]
          intro row hrow
          rw [Cslib.BitString.listRows_ofFn] at hrow
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hrow
          have htake_eq : (List.ofFn (Cslib.BitString.block r k)).take mQ =
              List.ofFn (fun t : Fin mQ =>
                Cslib.BitString.block r k ⟨t.val, lt_of_lt_of_le t.isLt hmQ_le⟩) := by
            apply List.ext_getElem
            · simp [hmQ_le]
            · intro t ht1 ht2
              simp
          rw [htake_eq, (hSolves_RP Q).2 hQ_yes _]
          decide
      rw [hprog_eval]
      have hq_map : alg1Queries p_RP boundMul V_RP (inst, List.ofFn r) =
          (alg1SubInstances inst (isSqAt (List.ofFn r))).map encSSRSLPInstance := by
        simp only [alg1Queries, alg1SubInstances, List.map_map, Function.comp_def, isSqAt, L, K, W]
      rw [hq_map, List.map_map]
      exact alg1SubInstances_sound inst hallPos (isSqAt (List.ofFn r)) hisSq_iff A hA
    -- Step D: Combine `hany_bad` and `hgood` for the 2/3 lower bound.
    have htwo_thirds := Cslib.BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le
      (fun r : Fin (K * W) → Bool => ¬AnyBad r) (by simpa only [not_not] using hany_bad)
    refine htwo_thirds.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r hr => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hgood r hr
  -- Dispatch yes and no promises of `SSRSLP`.
  constructor
  · rintro ⟨hallPos, hsum0⟩
    have h := hcore hallPos
    rw [decide_eq_true hsum0] at h
    rw [BoundedErrorAt]
    exact h.trans_eq (congrArg (3 * ·) (congrArg Finset.card (by ext x; simp)))
  · rintro ⟨hallPos, hsum_ne⟩
    have h := hcore hallPos
    rw [decide_eq_false hsum_ne] at h
    rw [BoundedErrorAt]
    exact h.trans_eq (congrArg (3 * ·) (congrArg Finset.card (by ext x; simp)))

end Papers.arxiv_2304_13605
