module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.WordRAM.OVPrepProg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Word-RAM Orthogonal Vectors Barrier for General Theorem 3 (`main.tex:858-863`)

Combines the `O(N · d)` Word-RAM preprocessor `ovPrepProg` (`OVPrepProg`) with a deterministic
budget-checked sequential splicer (`SpliceLayout.program`) on `Cslib.WordRAM.Program .standard` to
prove that any uniform, deterministic, width-blind Word-RAM program achieving Theorem 3's claimed
time bound `O((c + 1)(n + k) + (n + k) ⌈k / log₂(n + k + 2)⌉ + |MAW(𝒮_B)|)` across arbitrary
nonzero bit vectors `B` refutes the Word-RAM Orthogonal Vectors Hypothesis (`WordRAMOVH`), by
deciding `Cslib.Complexity.OV` in `O(N · d²)` time (`N^(3/2) · d²` for `ε = 1/2`, `e = 2`).

## Main definitions

* `Papers.arxiv_2307_01967.WordRAMOVH`: the Word-RAM Orthogonal Vectors Hypothesis on
  `Cslib.Complexity.OV` with canonical input encoding `encodeOVInstance`.
* `Papers.arxiv_2307_01967.ClaimedTheorem3General`: the claimed general-`B` statement of
  Theorem 3 (`main.tex:858-863`) matching `theorem3_allOnes` and `theorem3_oneZero`.

## Main results

* `Papers.arxiv_2307_01967.theorem3_general_refutes_WordRAMOVH`:
  `ClaimedTheorem3General → ¬ WordRAMOVH`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Complexity

/-! ### Register-lifting and 5-block budget-checked sequential splicer -/

private def liftCond {r₁ r₂ : ℕ} (emb : Fin r₁ → Fin r₂) : Cond r₁ → Cond r₂
  | .eq i j => .eq (emb i) (emb j)
  | .lt i j => .lt (emb i) (emb j)

private def liftOp {B : Basis} {r₁ r₂ : ℕ} (emb : Fin r₁ → Fin r₂) : Op B r₁ → Op B r₂
  | .const d v => .const (emb d) v
  | .copy d s => .copy (emb d) (emb s)
  | .alu f d args => .alu f (emb d) (emb ∘ args)
  | .load d a => .load (emb d) (emb a)
  | .store a s => .store (emb a) (emb s)

private def liftInstrP {r₁ r₂ : ℕ} (emb : Fin r₁ → Fin r₂) (haltBase ret1PC : ℕ) :
    Instr .standard r₁ → Instr .standard r₂
  | .op o => .op (liftOp emb o)
  | .jump t => .jump t
  | .branch c t => .branch (liftCond emb c) t
  | .halt j => .jump (haltBase + 2 * j.val)
  | .rand _ _ => .jump ret1PC

private def liftInstrT {r₁ r₂ : ℕ} (emb : Fin r₁ → Fin r₂) (basePC doneBase ret1PC : ℕ) :
    Instr .standard r₁ → Instr .standard r₂
  | .op o => .op (liftOp emb o)
  | .jump t => .jump (basePC + 3 * t)
  | .branch c t => .branch (liftCond emb c) (basePC + 3 * t)
  | .halt j => .jump (doneBase + 2 * j.val)
  | .rand _ _ => .jump ret1PC

private theorem liftOp_readsWidth {B : Basis} {r₁ r₂ : ℕ} (emb : Fin r₁ → Fin r₂) (o : Op B r₁) :
    (liftOp emb o).ReadsWidth ↔ o.ReadsWidth := by
  cases o <;> rfl

private theorem liftCond_holds {r₁ r₂ : ℕ} {emb : Fin r₁ → Fin r₂} {c : Cond r₁}
    {x : Data r₁} {y : Data r₂} (hreg : ∀ i, y.regs (emb i) = x.regs i) :
    (liftCond emb c).Holds y ↔ c.Holds x := by
  cases c with
  | eq i j => simp [liftCond, hreg]
  | lt i j => simp [liftCond, hreg]

private theorem liftOp_eval {B : Basis} {r₁ r₂ : ℕ} {emb : Fin r₁ → Fin r₂}
    (hemb : Function.Injective emb) {w : ℕ} {o : Op B r₁} {x x' : Data r₁} {y : Data r₂}
    (hreg : ∀ i, y.regs (emb i) = x.regs i) (hmem : y.mem = x.mem)
    (heval : o.eval w x = some x') :
    ∃ y', (liftOp emb o).eval w y = some y' ∧
      (∀ i, y'.regs (emb i) = x'.regs i) ∧ y'.mem = x'.mem ∧
      (∀ j, (∀ i, emb i ≠ j) → y'.regs j = y.regs j) := by
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp heval
    refine ⟨y.set (emb d) v, Data.put_of_fits hv, fun i => ?_, hmem, fun j hj => ?_⟩
    · by_cases hi : i = d
      · subst hi; simp
      · simp [Function.update_of_ne (hemb.ne hi), Function.update_of_ne hi, hreg i]
    · simp [Function.update_of_ne (hj d).symm]
  | copy d s =>
    simp only [Op.eval_copy, Option.some.injEq] at heval
    subst heval
    refine ⟨y.set (emb d) (y.regs (emb s)), rfl, fun i => ?_, hmem, fun j hj => ?_⟩
    · by_cases hi : i = d
      · subst hi; simp [hreg s]
      · simp [Function.update_of_ne (hemb.ne hi), Function.update_of_ne hi, hreg i]
    · simp [Function.update_of_ne (hj d).symm]
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp heval
    have hcomp : y.regs ∘ (emb ∘ args) = x.regs ∘ args := by funext idx; exact hreg (args idx)
    refine ⟨y.set (emb d) v, Op.eval_alu_eq_some.mpr ⟨v, by rwa [hcomp], hv, rfl⟩,
      fun i => ?_, hmem, fun j hj => ?_⟩
    · by_cases hi : i = d
      · subst hi; simp
      · simp [Function.update_of_ne (hemb.ne hi), Function.update_of_ne hi, hreg i]
    · simp [Function.update_of_ne (hj d).symm]
  | load d a =>
    simp only [Op.eval_load, Option.some.injEq] at heval
    subst heval
    refine ⟨y.set (emb d) (y.mem (y.regs (emb a))), rfl, fun i => ?_, hmem, fun j hj => ?_⟩
    · by_cases hi : i = d
      · subst hi; simp [hreg a, hmem]
      · simp [Function.update_of_ne (hemb.ne hi), Function.update_of_ne hi, hreg i]
    · simp [Function.update_of_ne (hj d).symm]
  | store a s =>
    simp only [Op.eval_store, Option.some.injEq] at heval
    subst heval
    refine ⟨y.write (y.regs (emb a)) (y.regs (emb s)), rfl, fun i => hreg i, ?_, fun _ _ => rfl⟩
    simp [hreg a, hreg s, hmem]

/-! ### Explicit 5-block spliced Word-RAM program -/

private structure SpliceLayout (r_p r_T3 : ℕ) where
  prog_p : Program .standard r_p
  prog_T3 : Program .standard r_T3

private def SpliceLayout.regs {r_p r_T3 : ℕ} (_ : SpliceLayout r_p r_T3) : ℕ := max r_p r_T3 + 4

private def SpliceLayout.embP {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) (j : Fin r_p) :
    Fin L.regs := ⟨j.val, by simp [SpliceLayout.regs]; omega⟩

private def SpliceLayout.embT {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) (j : Fin r_T3) :
    Fin L.regs := ⟨j.val, by simp [SpliceLayout.regs]; omega⟩

private def SpliceLayout.budgetReg {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : Fin L.regs :=
  ⟨max r_p r_T3, by simp [SpliceLayout.regs]⟩

private def SpliceLayout.zeroReg {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : Fin L.regs :=
  ⟨max r_p r_T3 + 1, by simp [SpliceLayout.regs]⟩

private def SpliceLayout.oneReg {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : Fin L.regs :=
  ⟨max r_p r_T3 + 2, by simp [SpliceLayout.regs]⟩

private def SpliceLayout.tmpReg {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : Fin L.regs :=
  ⟨max r_p r_T3 + 3, by simp [SpliceLayout.regs]⟩

private theorem SpliceLayout.aux_ne {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    L.budgetReg ≠ L.zeroReg ∧ L.budgetReg ≠ L.oneReg ∧ L.budgetReg ≠ L.tmpReg ∧
    L.zeroReg ≠ L.oneReg ∧ L.zeroReg ≠ L.tmpReg ∧ L.oneReg ≠ L.tmpReg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hv := congrArg Fin.val h <;>
    simp [budgetReg, zeroReg, oneReg, tmpReg] at hv

private theorem SpliceLayout.embT_ne_aux {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) (i : Fin r_T3) :
    L.embT i ≠ L.budgetReg ∧ L.embT i ≠ L.zeroReg ∧ L.embT i ≠ L.oneReg ∧ L.embT i ≠ L.tmpReg := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hv := congrArg Fin.val h <;>
    simp [embT, budgetReg, zeroReg, oneReg, tmpReg] at hv <;> omega

private def SpliceLayout.haltPBase {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : ℕ :=
  L.prog_p.length

private def SpliceLayout.dispatchPC {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : ℕ :=
  L.haltPBase + 2 * r_p

private def SpliceLayout.basePC {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : ℕ :=
  L.dispatchPC + 6 + r_T3

private def SpliceLayout.doneTBase {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : ℕ :=
  L.basePC + 3 * L.prog_T3.length

private def SpliceLayout.checkOutPC {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : ℕ :=
  L.doneTBase + 2 * r_T3

private def SpliceLayout.ret0PC {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : ℕ :=
  L.checkOutPC + 3

private def SpliceLayout.ret1PC {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) : ℕ :=
  L.ret0PC + 2

private def SpliceLayout.block1 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    Program .standard L.regs :=
  L.prog_p.map (liftInstrP L.embP L.haltPBase L.ret1PC)

private def SpliceLayout.block2 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    Program .standard L.regs :=
  (List.finRange r_p).flatMap fun j =>
    [.op (.copy L.tmpReg (L.embP j)), .jump L.dispatchPC]

private def SpliceLayout.block3 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    Program .standard L.regs :=
  [.op (.const L.zeroReg 0),
   .op (.const L.oneReg 1),
   .branch (.eq L.tmpReg L.zeroReg) L.ret0PC,
   .branch (.eq L.tmpReg L.oneReg) L.ret1PC,
   .op (.const L.budgetReg 2),
   .op (Op.bin .sub L.budgetReg L.tmpReg L.budgetReg)] ++
  (List.finRange r_T3).map fun j => .op (.const (L.embT j) 0)

private def SpliceLayout.block4 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    Program .standard L.regs :=
  L.prog_T3.flatMap fun ins =>
    [.branch (.eq L.budgetReg L.zeroReg) L.ret1PC,
     .op (Op.bin .sub L.budgetReg L.budgetReg L.oneReg),
     liftInstrT L.embT L.basePC L.doneTBase L.ret1PC ins]

private def SpliceLayout.block5 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    Program .standard L.regs :=
  (List.finRange r_T3).flatMap (fun j =>
    [.op (.copy L.tmpReg (L.embT j)), .jump L.checkOutPC]) ++
  [.op (.load L.tmpReg L.tmpReg),
   .branch (.eq L.tmpReg L.zeroReg) L.ret0PC,
   .jump L.ret1PC,
   .op (.const L.tmpReg 0),
   .halt L.tmpReg,
   .op (.const L.tmpReg 1),
   .halt L.tmpReg]

private def SpliceLayout.program {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    Program .standard L.regs :=
  L.block1 ++ L.block2 ++ L.block3 ++ L.block4 ++ L.block5

/-! ### Block lengths, instruction lookup, width-blindness, and rand-freeness -/

private theorem length_flatMap_pair {α β : Type*} (l : List α) (f : α → β × β) :
    (l.flatMap (fun x => [(f x).1, (f x).2])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

private theorem length_flatMap_triple_gen {α β : Type*} (l : List α) (f : α → β × β × β) :
    (l.flatMap (fun x => [(f x).1, (f x).2.1, (f x).2.2])).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

private theorem getElem?_flatMap_pair {α β : Type*} (l : List α) (f : α → β × β)
    (k : ℕ) (hk : k < l.length) :
    (l.flatMap (fun x => [(f x).1, (f x).2]))[2 * k]? = some (f l[k]).1 ∧
    (l.flatMap (fun x => [(f x).1, (f x).2]))[2 * k + 1]? = some (f l[k]).2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp [List.flatMap_cons]
    | succ k' =>
      have hk' : k' < t.length := by simpa using hk
      have h1 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, h1]
      simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih k' hk'

private theorem getElem?_flatMap_triple_gen {α β : Type*} (l : List α) (f : α → β × β × β)
    (k : ℕ) (hk : k < l.length) :
    (l.flatMap (fun x => [(f x).1, (f x).2.1, (f x).2.2]))[3 * k]? = some (f l[k]).1 ∧
    (l.flatMap (fun x => [(f x).1, (f x).2.1, (f x).2.2]))[3 * k + 1]? = some (f l[k]).2.1 ∧
    (l.flatMap (fun x => [(f x).1, (f x).2.1, (f x).2.2]))[3 * k + 2]? = some (f l[k]).2.2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp [List.flatMap_cons]
    | succ k' =>
      have hk' : k' < t.length := by simpa using hk
      have h1 : 3 * (k' + 1) = ((3 * k') + 1 + 1) + 1 := by omega
      have h2 : 3 * (k' + 1) + 1 = ((3 * k' + 1) + 1 + 1) + 1 := by omega
      have h3 : 3 * (k' + 1) + 2 = ((3 * k' + 2) + 1 + 1) + 1 := by omega
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
        h3, h2, h1]
      simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih k' hk'

private theorem SpliceLayout.block1_len {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    L.block1.length = L.prog_p.length := by
  simp [block1]

private theorem SpliceLayout.block2_len {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    L.block2.length = 2 * r_p := by
  simpa [block2] using length_flatMap_pair (List.finRange r_p)
    (fun j => (Instr.op (B := .standard) (.copy L.tmpReg (L.embP j)),
      Instr.jump (B := .standard) L.dispatchPC))

private theorem SpliceLayout.block3_len {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    L.block3.length = 6 + r_T3 := by
  simp [block3]; omega

private theorem SpliceLayout.block4_len {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    L.block4.length = 3 * L.prog_T3.length := by
  simpa [block4] using length_flatMap_triple_gen L.prog_T3
    (fun ins => (Instr.branch (B := .standard) (.eq L.budgetReg L.zeroReg) L.ret1PC,
      Instr.op (B := .standard) (Op.bin .sub L.budgetReg L.budgetReg L.oneReg),
      liftInstrT L.embT L.basePC L.doneTBase L.ret1PC ins))

private theorem SpliceLayout.not_readsWidth {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3)
    (hp : ¬L.prog_p.ReadsWidth) (ht : ¬L.prog_T3.ReadsWidth) :
    ¬L.program.ReadsWidth := by
  rintro ⟨ins, hins, hrw⟩
  simp only [program, block1, block2, block3, block4, block5, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with ((((⟨i, hi, rfl⟩ | ⟨j, _, rfl | rfl⟩) |
    ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, _, rfl⟩)) |
    ⟨i, hi, rfl | rfl | rfl⟩) |
    (⟨j, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)))
  · cases i with
    | op o => exact hp ⟨.op o, hi, (liftOp_readsWidth L.embP o).mp hrw⟩
    | jump | branch | halt | rand => exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact Op.readsWidth_bin .sub L.budgetReg L.tmpReg L.budgetReg hrw
  · exact hrw
  · exact hrw
  · exact Op.readsWidth_bin .sub L.budgetReg L.budgetReg L.oneReg hrw
  · cases i with
    | op o => exact ht ⟨.op o, hi, (liftOp_readsWidth L.embT o).mp hrw⟩
    | jump | branch | halt | rand => exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw
  · exact hrw

private theorem SpliceLayout.isRandFree {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    L.program.IsRandFree := by
  intro ins hins
  simp only [program, block1, block2, block3, block4, block5, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with ((((⟨i, _, rfl⟩ | ⟨_, _, rfl | rfl⟩) |
    ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩)) |
    ⟨i, _, rfl | rfl | rfl⟩) |
    (⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)))
  · cases i <;> trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · cases i <;> trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

private theorem list_getElem?_append_mid {α : Type*} (a b c : List α) {i : ℕ}
    (h1 : a.length ≤ i) (h2 : i < a.length + b.length) :
    (a ++ b ++ c)[i]? = b[i - a.length]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right h1]

private theorem SpliceLayout.get_block1 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3)
    {k : ℕ} {ins : Instr .standard r_p} (hk : L.prog_p[k]? = some ins) :
    L.program[k]? = some (liftInstrP L.embP L.haltPBase L.ret1PC ins) := by
  have hlt : k < L.prog_p.length := (List.getElem?_eq_some_iff.mp hk).1
  unfold program
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by rw [L.block1_len]; exact hlt)]
  simp [block1, hk]

private theorem SpliceLayout.get_block2 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3)
    (j : Fin r_p) :
    L.program[L.haltPBase + 2 * j.val]? = some (.op (.copy L.tmpReg (L.embP j))) ∧
    L.program[L.haltPBase + 2 * j.val + 1]? = some (.jump L.dispatchPC) := by
  have hpair := getElem?_flatMap_pair (List.finRange r_p)
    (fun q => (Instr.op (B := .standard) (.copy L.tmpReg (L.embP q)),
      Instr.jump (B := .standard) L.dispatchPC))
    j.val (by simp)
  have hfin : (List.finRange r_p)[j.val]'(by simp) = j := by simp
  rw [hfin] at hpair
  have hget2 : ∀ off < 2 * r_p, L.program[L.haltPBase + off]? = L.block2[off]? := by
    intro off hoff
    unfold program
    rw [List.append_assoc (L.block1 ++ L.block2), List.append_assoc (L.block1 ++ L.block2),
      list_getElem?_append_mid L.block1 L.block2 (L.block3 ++ L.block4 ++ L.block5)
        (by rw [L.block1_len]; dsimp only [haltPBase]; omega)
        (by rw [L.block1_len, L.block2_len]; dsimp only [haltPBase]; omega),
      L.block1_len]
    dsimp only [haltPBase]; simp
  refine ⟨?_, ?_⟩
  · rw [hget2 (2 * j.val) (by omega)]; exact hpair.1
  · rw [show L.haltPBase + 2 * j.val + 1 = L.haltPBase + (2 * j.val + 1) by omega,
      hget2 (2 * j.val + 1) (by omega)]
    exact hpair.2

private theorem SpliceLayout.get_block3_at {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3)
    {off : ℕ} (hoff : off < 6 + r_T3) :
    L.program[L.dispatchPC + off]? = L.block3[off]? := by
  have hlen12 : (L.block1 ++ L.block2).length = L.dispatchPC := by
    rw [List.length_append, L.block1_len, L.block2_len]; rfl
  unfold program
  rw [List.append_assoc (L.block1 ++ L.block2 ++ L.block3),
    list_getElem?_append_mid (L.block1 ++ L.block2) L.block3 (L.block4 ++ L.block5)
      (by rw [hlen12]; omega) (by rw [hlen12, L.block3_len]; omega), hlen12]
  simp

private theorem SpliceLayout.get_block4 {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3)
    {k : ℕ} {ins : Instr .standard r_T3} (hk : L.prog_T3[k]? = some ins) :
    L.program[L.basePC + 3 * k]? = some (.branch (.eq L.budgetReg L.zeroReg) L.ret1PC) ∧
    L.program[L.basePC + 3 * k + 1]? = some (.op (Op.bin .sub L.budgetReg L.budgetReg L.oneReg)) ∧
    L.program[L.basePC + 3 * k + 2]? =
      some (liftInstrT L.embT L.basePC L.doneTBase L.ret1PC ins) := by
  have ⟨hlt, hins_eq⟩ := List.getElem?_eq_some_iff.mp hk
  have htr := getElem?_flatMap_triple_gen L.prog_T3
    (fun ins => (Instr.branch (B := .standard) (.eq L.budgetReg L.zeroReg) L.ret1PC,
      Instr.op (B := .standard) (Op.bin .sub L.budgetReg L.budgetReg L.oneReg),
      liftInstrT L.embT L.basePC L.doneTBase L.ret1PC ins)) k hlt
  rw [hins_eq] at htr
  have hlen123 : (L.block1 ++ L.block2 ++ L.block3).length = L.basePC := by
    simp only [List.length_append, L.block1_len, L.block2_len, L.block3_len,
      basePC, dispatchPC, haltPBase]; omega
  have hget : ∀ off < 3 * L.prog_T3.length, L.program[L.basePC + off]? = L.block4[off]? := by
    intro off hoff
    unfold program
    rw [list_getElem?_append_mid (L.block1 ++ L.block2 ++ L.block3) L.block4 L.block5
      (by rw [hlen123]; omega) (by rw [hlen123, L.block4_len]; omega), hlen123]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hget (3 * k) (by omega)]; exact htr.1
  · rw [show L.basePC + 3 * k + 1 = L.basePC + (3 * k + 1) by omega, hget (3 * k + 1) (by omega)]
    exact htr.2.1
  · rw [show L.basePC + 3 * k + 2 = L.basePC + (3 * k + 2) by omega, hget (3 * k + 2) (by omega)]
    exact htr.2.2

private theorem SpliceLayout.get_block5_at {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) (off : ℕ) :
    L.program[L.doneTBase + off]? = L.block5[off]? := by
  have hlen1234 : (L.block1 ++ L.block2 ++ L.block3 ++ L.block4).length = L.doneTBase := by
    simp only [List.length_append, L.block1_len, L.block2_len, L.block3_len, L.block4_len,
      doneTBase, basePC, dispatchPC, haltPBase]; omega
  unfold program
  rw [List.getElem?_append_right (by rw [hlen1234]; omega), hlen1234]
  simp

private theorem SpliceLayout.get_doneT {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) (j : Fin r_T3) :
    L.program[L.doneTBase + 2 * j.val]? = some (.op (.copy L.tmpReg (L.embT j))) ∧
    L.program[L.doneTBase + 2 * j.val + 1]? = some (.jump L.checkOutPC) := by
  have hlen_p : ((List.finRange r_T3).flatMap fun q =>
      [Instr.op (B := .standard) (.copy L.tmpReg (L.embT q)),
       Instr.jump (B := .standard) L.checkOutPC]).length = 2 * r_T3 := by
    simpa using length_flatMap_pair (List.finRange r_T3)
      (fun q => (Instr.op (B := .standard) (.copy L.tmpReg (L.embT q)),
        Instr.jump (B := .standard) L.checkOutPC))
  have hpair := getElem?_flatMap_pair (List.finRange r_T3)
    (fun q => (Instr.op (B := .standard) (.copy L.tmpReg (L.embT q)),
      Instr.jump (B := .standard) L.checkOutPC)) j.val (by simp)
  have hfin : (List.finRange r_T3)[j.val]'(by simp) = j := by simp
  rw [hfin] at hpair
  refine ⟨?_, ?_⟩
  · rw [L.get_block5_at (2 * j.val), block5, List.getElem?_append_left (by rw [hlen_p]; omega)]
    exact hpair.1
  · rw [show L.doneTBase + 2 * j.val + 1 = L.doneTBase + (2 * j.val + 1) by omega,
      L.get_block5_at (2 * j.val + 1), block5, List.getElem?_append_left (by rw [hlen_p]; omega)]
    exact hpair.2

private theorem SpliceLayout.get_tail {r_p r_T3 : ℕ} (L : SpliceLayout r_p r_T3) :
    L.program[L.checkOutPC]? = some (.op (.load L.tmpReg L.tmpReg)) ∧
    L.program[L.checkOutPC + 1]? = some (.branch (.eq L.tmpReg L.zeroReg) L.ret0PC) ∧
    L.program[L.checkOutPC + 2]? = some (.jump L.ret1PC) ∧
    L.program[L.ret0PC]? = some (.op (.const L.tmpReg 0)) ∧
    L.program[L.ret0PC + 1]? = some (.halt L.tmpReg) ∧
    L.program[L.ret1PC]? = some (.op (.const L.tmpReg 1)) ∧
    L.program[L.ret1PC + 1]? = some (.halt L.tmpReg) := by
  have hlen_p : ((List.finRange r_T3).flatMap fun q =>
      [Instr.op (B := .standard) (.copy L.tmpReg (L.embT q)),
       Instr.jump (B := .standard) L.checkOutPC]).length = 2 * r_T3 := by
    simpa using length_flatMap_pair (List.finRange r_T3)
      (fun q => (Instr.op (B := .standard) (.copy L.tmpReg (L.embT q)),
        Instr.jump (B := .standard) L.checkOutPC))
  have htail : ∀ off, L.program[L.checkOutPC + off]? =
      ([Instr.op (B := .standard) (.load L.tmpReg L.tmpReg),
        .branch (.eq L.tmpReg L.zeroReg) L.ret0PC,
        .jump L.ret1PC,
        .op (.const L.tmpReg 0),
        .halt L.tmpReg,
        .op (.const L.tmpReg 1),
        .halt L.tmpReg])[off]? := fun off => by
    rw [show L.checkOutPC + off = L.doneTBase + (2 * r_T3 + off) by dsimp only [checkOutPC]; omega,
      L.get_block5_at, block5, List.getElem?_append_right (by rw [hlen_p]; omega), hlen_p]
    simp
  refine ⟨by simpa using htail 0, htail 1, htail 2, ?_, ?_, ?_, ?_⟩
  · simpa [ret0PC] using htail 3
  · simpa [ret0PC, Nat.add_assoc] using htail 4
  · simpa [ret1PC, ret0PC, Nat.add_assoc] using htail 5
  · simpa [ret1PC, ret0PC, Nat.add_assoc] using htail 6

/-! ### Simulation lemmas for Blocks 1, 2, 3, 4, and 5 -/

private theorem runs_block1_step {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    {a b : State r_p} (hstep : Next w L.prog_p a b) {d : Data L.regs}
    (hreg : ∀ i, d.regs (L.embP i) = a.data.regs i) (hmem : d.mem = a.data.mem) :
    ∃ d1, Next w L.program ⟨a.pc, d⟩ ⟨b.pc, d1⟩ ∧
      (∀ i, d1.regs (L.embP i) = b.data.regs i) ∧ d1.mem = b.data.mem := by
  unfold Next at hstep ⊢
  cases hpc : L.prog_p[a.pc]? with
  | none => simp [step, hpc] at hstep
  | some ins =>
    have hsp := L.get_block1 hpc
    cases ins with
    | op o =>
      cases hev : o.eval w a.data with
      | none => simp [step, hpc, hev] at hstep
      | some x' =>
        rw [step_op hpc hev] at hstep; cases hstep
        have hemb : Function.Injective L.embP := fun i j hij =>
          Fin.ext (by simpa [SpliceLayout.embP] using congrArg Fin.val hij)
        obtain ⟨y', hy', hreg', hmem', _⟩ := liftOp_eval hemb hreg hmem hev
        exact ⟨y', step_op hsp hy', hreg', hmem'⟩
    | jump trg =>
      rw [step_jump hpc] at hstep; cases hstep
      exact ⟨d, step_jump hsp, hreg, hmem⟩
    | branch cond trg =>
      rw [step_branch hpc] at hstep; cases hstep
      refine ⟨d, ?_, hreg, hmem⟩
      rw [step_branch hsp]
      congr 2
      simp [liftCond_holds hreg]
    | halt j => simp [step_halt hpc] at hstep
    | rand _ _ => simp [step_rand hpc] at hstep

private theorem runs_block1_sim {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    {s t : State r_p} {n : ℕ} (hrun : Runs w L.prog_p s t n) {d : Data L.regs}
    (hreg : ∀ i, d.regs (L.embP i) = s.data.regs i) (hmem : d.mem = s.data.mem) :
    ∃ d', Runs w L.program ⟨s.pc, d⟩ ⟨t.pc, d'⟩ n ∧
      (∀ i, d'.regs (L.embP i) = t.data.regs i) ∧ d'.mem = t.data.mem := by
  induction hrun with
  | refl => exact ⟨d, .refl _, hreg, hmem⟩
  | tail _ _ _ _ hstep ih =>
    obtain ⟨d1, hr1, hreg1, hmem1⟩ := ih
    obtain ⟨d2, hn2, hreg2, hmem2⟩ := runs_block1_step L hstep hreg1 hmem1
    exact ⟨d2, hr1.tail _ _ _ _ hn2, hreg2, hmem2⟩

private theorem runs_to_dispatch {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    {input : List ℕ} {t_p : State r_p} {m v : ℕ}
    (hrun : Runs w L.prog_p (State.init input) t_p m)
    (hhalt : step w L.prog_p t_p = .halt v) :
    ∃ d, Runs w L.program (State.init input) ⟨L.dispatchPC, d⟩ (m + 3) ∧
      d.mem = t_p.data.mem ∧ d.regs L.tmpReg = v := by
  obtain ⟨d1, hrun1, hreg1, hmem1⟩ :=
    runs_block1_sim L hrun (d := Data.init input) (fun _ => rfl) rfl
  cases hpc : L.prog_p[t_p.pc]? with
  | none => simp [step, hpc] at hhalt
  | some ins =>
    cases ins with
    | op o => simp only [step, hpc] at hhalt; split at hhalt <;> cases hhalt
    | jump _ => simp [step_jump hpc] at hhalt
    | branch _ _ => simp [step_branch hpc] at hhalt
    | rand _ _ => simp [step_rand hpc] at hhalt
    | halt j =>
      rw [step_halt hpc] at hhalt
      have hv : t_p.data.regs j = v := Outcome.halt.inj hhalt
      have hsp1 := L.get_block1 hpc
      have ⟨hsp2, hsp3⟩ := L.get_block2 j
      have hn1 : Next w L.program ⟨t_p.pc, d1⟩ ⟨L.haltPBase + 2 * j.val, d1⟩ := step_jump hsp1
      have hn2 : Next w L.program ⟨L.haltPBase + 2 * j.val, d1⟩
          ⟨L.haltPBase + 2 * j.val + 1, d1.set L.tmpReg v⟩ :=
        step_op hsp2 (by simp [Op.eval_copy, hreg1 j, hv])
      have hn3 : Next w L.program ⟨L.haltPBase + 2 * j.val + 1, d1.set L.tmpReg v⟩
          ⟨L.dispatchPC, d1.set L.tmpReg v⟩ := step_jump hsp3
      have htail : Runs w L.program ⟨t_p.pc, d1⟩ ⟨L.dispatchPC, d1.set L.tmpReg v⟩ 3 :=
        ((Relation.RelatesInSteps.refl _).head _ _ _ _ hn3).head _ _ _ _ hn2 |>.head _ _ _ _ hn1
      exact ⟨d1.set L.tmpReg v, hrun1.trans htail, hmem1, by simp⟩

private theorem exec_ret0 {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3) (d : Data L.regs) :
    Executes w L.program ⟨L.ret0PC, d⟩ 0 2 := by
  have ⟨_, _, _, hr0, hr0h, _, _⟩ := L.get_tail
  have hn1 : Next w L.program ⟨L.ret0PC, d⟩ ⟨L.ret0PC + 1, d.set L.tmpReg 0⟩ :=
    step_op hr0 (Data.put_of_fits (fits_zero w))
  have hh : step w L.program ⟨L.ret0PC + 1, d.set L.tmpReg 0⟩ = .halt 0 := by
    rw [step_halt hr0h]; simp
  exact (Executes.halt hh).head hn1

private theorem exec_ret1 {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3) (d : Data L.regs)
    (h1 : Fits w 1) :
    Executes w L.program ⟨L.ret1PC, d⟩ 1 2 := by
  have ⟨_, _, _, _, _, hr1, hr1h⟩ := L.get_tail
  have hn1 : Next w L.program ⟨L.ret1PC, d⟩ ⟨L.ret1PC + 1, d.set L.tmpReg 1⟩ :=
    step_op hr1 (Data.put_of_fits h1)
  have hh : step w L.program ⟨L.ret1PC + 1, d.set L.tmpReg 1⟩ = .halt 1 := by
    rw [step_halt hr1h]; simp
  exact (Executes.halt hh).head hn1

private theorem runs_dispatch_init {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    (d : Data L.regs) (h1 : Fits w 1) :
    let d1 := d.set L.zeroReg 0
    let d2 := d1.set L.oneReg 1
    Next w L.program ⟨L.dispatchPC, d⟩ ⟨L.dispatchPC + 1, d1⟩ ∧
      Next w L.program ⟨L.dispatchPC + 1, d1⟩ ⟨L.dispatchPC + 2, d2⟩ ∧
      L.program[L.dispatchPC + 2]? = some (.branch (.eq L.tmpReg L.zeroReg) L.ret0PC) ∧
      L.program[L.dispatchPC + 3]? = some (.branch (.eq L.tmpReg L.oneReg) L.ret1PC) := by
  have h0_i : L.program[L.dispatchPC]? = some (.op (.const L.zeroReg 0)) := by
    simpa [SpliceLayout.block3] using L.get_block3_at (off := 0) (by omega)
  have h1_i : L.program[L.dispatchPC + 1]? = some (.op (.const L.oneReg 1)) := by
    simpa [SpliceLayout.block3] using L.get_block3_at (off := 1) (by omega)
  have h2_i : L.program[L.dispatchPC + 2]? = some (.branch (.eq L.tmpReg L.zeroReg) L.ret0PC) := by
    simpa [SpliceLayout.block3] using L.get_block3_at (off := 2) (by omega)
  have h3_i : L.program[L.dispatchPC + 3]? = some (.branch (.eq L.tmpReg L.oneReg) L.ret1PC) := by
    simpa [SpliceLayout.block3] using L.get_block3_at (off := 3) (by omega)
  exact ⟨step_op h0_i (Data.put_of_fits (fits_zero w)),
    step_op h1_i (Data.put_of_fits h1), h2_i, h3_i⟩

private theorem exec_dispatch_zero {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    (d : Data L.regs) (hv : d.regs L.tmpReg = 0) (h1 : Fits w 1) :
    Executes w L.program ⟨L.dispatchPC, d⟩ 0 5 := by
  have ⟨_, _, _, hz1, hzt, h1t⟩ := L.aux_ne
  obtain ⟨hn1, hn2, h2_i, _⟩ := runs_dispatch_init L d h1
  let d2 := (d.set L.zeroReg 0).set L.oneReg 1
  have hcond : (Cond.eq L.tmpReg L.zeroReg).Holds d2 := by
    simp only [Cond.holds_eq, d2, Data.set_regs, Function.update_of_ne h1t.symm,
      Function.update_of_ne hzt.symm, Function.update_of_ne hz1, Function.update_self, hv]
  have hn3 : Next w L.program ⟨L.dispatchPC + 2, d2⟩ ⟨L.ret0PC, d2⟩ := by
    unfold Next; rw [step_branch h2_i, ite_eq_left hcond]
  exact (((exec_ret0 L d2).head hn3).head hn2).head hn1

private theorem exec_dispatch_one {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    (d : Data L.regs) (hv : d.regs L.tmpReg = 1) (h1 : Fits w 1) :
    Executes w L.program ⟨L.dispatchPC, d⟩ 1 6 := by
  have ⟨_, _, _, hz1, hzt, h1t⟩ := L.aux_ne
  obtain ⟨hn1, hn2, h2_i, h3_i⟩ := runs_dispatch_init L d h1
  let d2 := (d.set L.zeroReg 0).set L.oneReg 1
  have hc2 : ¬ (Cond.eq L.tmpReg L.zeroReg).Holds d2 := by
    simp only [Cond.holds_eq, d2, Data.set_regs, Function.update_of_ne h1t.symm,
      Function.update_of_ne hzt.symm, Function.update_of_ne hz1, Function.update_self, hv]
    omega
  have hn3 : Next w L.program ⟨L.dispatchPC + 2, d2⟩ ⟨L.dispatchPC + 3, d2⟩ := by
    unfold Next; rw [step_branch h2_i, ite_eq_right hc2]
  have hc3 : (Cond.eq L.tmpReg L.oneReg).Holds d2 := by
    simp only [Cond.holds_eq, d2, Data.set_regs, Function.update_of_ne h1t.symm,
      Function.update_of_ne hzt.symm, Function.update_self, hv]
  have hn4 : Next w L.program ⟨L.dispatchPC + 3, d2⟩ ⟨L.ret1PC, d2⟩ := by
    unfold Next; rw [step_branch h3_i, ite_eq_left hc3]
  exact ((((exec_ret1 L d2 h1).head hn4).head hn3).head hn2).head hn1

private theorem runs_dispatch_to_base {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    (d : Data L.regs) {T₀ : ℕ} (hv : d.regs L.tmpReg = T₀ + 2)
    (hfit : Fits w (T₀ + 2)) :
    ∃ d', Runs w L.program ⟨L.dispatchPC, d⟩ ⟨L.basePC, d'⟩ (6 + r_T3) ∧
      d'.mem = d.mem ∧
      (∀ i : Fin r_T3, d'.regs (L.embT i) = 0) ∧
      d'.regs L.budgetReg = T₀ ∧ d'.regs L.zeroReg = 0 ∧ d'.regs L.oneReg = 1 := by
  have ⟨hbz, hb1, hbt, hz1, hzt, h1t⟩ := L.aux_ne
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hT0 : Fits w T₀ := hfit.of_le (by omega)
  obtain ⟨hn1, hn2, h2_i, h3_i⟩ := runs_dispatch_init L d h1
  have h4_i : L.program[L.dispatchPC + 4]? = some (.op (.const L.budgetReg 2)) := by
    simpa [SpliceLayout.block3] using L.get_block3_at (off := 4) (by omega)
  have h5_i : L.program[L.dispatchPC + 5]? =
      some (.op (Op.bin .sub L.budgetReg L.tmpReg L.budgetReg)) := by
    simpa [SpliceLayout.block3] using L.get_block3_at (off := 5) (by omega)
  let d1 := d.set L.zeroReg 0
  let d2 := d1.set L.oneReg 1
  let d3 := d2.set L.budgetReg 2
  let d4 := d3.set L.budgetReg T₀
  have hc2 : ¬ (Cond.eq L.tmpReg L.zeroReg).Holds d2 := by
    simp only [Cond.holds_eq, d2, d1, Data.set_regs, Function.update_of_ne h1t.symm,
      Function.update_of_ne hzt.symm, Function.update_of_ne hz1, Function.update_self, hv]
    omega
  have hn3 : Next w L.program ⟨L.dispatchPC + 2, d2⟩ ⟨L.dispatchPC + 3, d2⟩ := by
    unfold Next; rw [step_branch h2_i, ite_eq_right hc2]
  have hc3 : ¬ (Cond.eq L.tmpReg L.oneReg).Holds d2 := by
    simp only [Cond.holds_eq, d2, d1, Data.set_regs, Function.update_of_ne h1t.symm,
      Function.update_of_ne hzt.symm, Function.update_self, hv]
    omega
  have hn4 : Next w L.program ⟨L.dispatchPC + 3, d2⟩ ⟨L.dispatchPC + 4, d2⟩ := by
    unfold Next; rw [step_branch h3_i, ite_eq_right hc3]
  have hn5 : Next w L.program ⟨L.dispatchPC + 4, d2⟩ ⟨L.dispatchPC + 5, d3⟩ :=
    step_op h4_i (Data.put_of_fits h2)
  have hn6 : Next w L.program ⟨L.dispatchPC + 5, d3⟩ ⟨L.dispatchPC + 6, d4⟩ := by
    unfold Next
    have hev : (Op.bin .sub L.budgetReg L.tmpReg L.budgetReg).eval w d3 = some d4 := by
      rw [Op.eval_bin]
      have htmp : d3.regs L.tmpReg = T₀ + 2 := by
        simp only [d3, d2, d1, Data.set_regs, Function.update_of_ne hbt.symm,
          Function.update_of_ne h1t.symm, Function.update_of_ne hzt.symm, hv]
      have hbud : d3.regs L.budgetReg = 2 := by simp [d3]
      have hsub : BinOp.sub.eval (d3.regs L.tmpReg) (d3.regs L.budgetReg) = T₀ := by
        rw [htmp, hbud]; simp [BinOp.eval]
      rw [hsub]; exact Data.put_of_fits hT0
    exact step_op h5_i hev
  have hpre : Runs w L.program ⟨L.dispatchPC, d⟩ ⟨L.dispatchPC + 6, d4⟩ 6 :=
    ((((((Relation.RelatesInSteps.refl _).head _ _ _ _ hn6).head _ _ _ _ hn5).head
      _ _ _ _ hn4).head _ _ _ _ hn3).head _ _ _ _ hn2).head _ _ _ _ hn1
  have hzero_loop : ∀ j ≤ r_T3, ∃ dj,
      Runs w L.program ⟨L.dispatchPC + 6, d4⟩ ⟨L.dispatchPC + 6 + j, dj⟩ j ∧
      dj.mem = d.mem ∧
      (∀ i : Fin r_T3, i.val < j → dj.regs (L.embT i) = 0) ∧
      dj.regs L.budgetReg = T₀ ∧ dj.regs L.zeroReg = 0 ∧ dj.regs L.oneReg = 1 := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨d4, .refl _, rfl, fun _ hi => by omega, ?_, ?_, ?_⟩
      · simp [d4]
      · simp only [d4, d3, d2, d1, Data.set_regs, Function.update_of_ne hbz.symm,
          Function.update_of_ne hz1, Function.update_self]
      · simp only [d4, d3, d2, Data.set_regs, Function.update_of_ne hb1.symm, Function.update_self]
    | succ j' ih =>
      obtain ⟨dj, hrunj, hmj, hzj, hbj, hz0j, h1j⟩ := ih (by omega)
      let idx : Fin r_T3 := ⟨j', by omega⟩
      have ⟨heb, hez, he1, _⟩ := L.embT_ne_aux idx
      have hget_j : L.program[L.dispatchPC + 6 + j']? = some (.op (.const (L.embT idx) 0)) := by
        rw [show L.dispatchPC + 6 + j' = L.dispatchPC + (6 + j') by omega,
          L.get_block3_at (off := 6 + j') (by omega), SpliceLayout.block3,
          List.getElem?_append_right (by simp)]
        change (List.map (fun j => Instr.op (B := .standard) (.const (L.embT j) 0))
          (List.finRange r_T3))[6 + j' - 6]? = _
        rw [show 6 + j' - 6 = j' by omega, List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega)]
        simp [idx]
      have hnj : Next w L.program ⟨L.dispatchPC + 6 + j', dj⟩
          ⟨L.dispatchPC + 6 + (j' + 1), dj.set (L.embT idx) 0⟩ :=
        step_op hget_j (Data.put_of_fits (fits_zero w))
      refine ⟨dj.set (L.embT idx) 0, hrunj.tail _ _ _ _ hnj, hmj, fun i hi => ?_, ?_, ?_, ?_⟩
      · by_cases hij : i.val = j'
        · have : i = idx := Fin.ext hij
          subst this; simp
        · have hne : L.embT i ≠ L.embT idx := fun heq =>
            hij (by simpa [SpliceLayout.embT, idx] using congrArg Fin.val heq)
          simp [Function.update_of_ne hne, hzj i (by omega)]
      · simp [Function.update_of_ne heb.symm, hbj]
      · simp [Function.update_of_ne hez.symm, hz0j]
      · simp [Function.update_of_ne he1.symm, h1j]
  obtain ⟨df, hrf, hmf, hzf, hbf, hz0f, h1f⟩ := hzero_loop r_T3 (le_refl _)
  exact ⟨df, hpre.trans hrf, hmf, fun i => hzf i i.isLt, hbf, hz0f, h1f⟩

private theorem runs_block4_step {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    {u v : State r_T3} {b : ℕ} (hstep : Next w L.prog_T3 u v) (hb : 1 ≤ b) (hfb : Fits w b)
    {d : Data L.regs} (hreg : ∀ i, d.regs (L.embT i) = u.data.regs i) (hmem : d.mem = u.data.mem)
    (hbud : d.regs L.budgetReg = b) (hz0 : d.regs L.zeroReg = 0) (h1 : d.regs L.oneReg = 1) :
    ∃ d1, Runs w L.program ⟨L.basePC + 3 * u.pc, d⟩ ⟨L.basePC + 3 * v.pc, d1⟩ 3 ∧
      (∀ i, d1.regs (L.embT i) = v.data.regs i) ∧ d1.mem = v.data.mem ∧
      d1.regs L.budgetReg = b - 1 ∧ d1.regs L.zeroReg = 0 ∧ d1.regs L.oneReg = 1 := by
  have ⟨hbz, hb1, _, _, _, _⟩ := L.aux_ne
  have hfb' : Fits w (b - 1) := hfb.of_le (by omega)
  unfold Next at hstep
  cases hpc : L.prog_T3[u.pc]? with
  | none => simp [step, hpc] at hstep
  | some ins =>
    have ⟨hi0, hi1, hi2⟩ := L.get_block4 hpc
    have hnc : ¬ (Cond.eq L.budgetReg L.zeroReg).Holds d := by simp [hbud, hz0]; omega
    have hn1 : Next w L.program ⟨L.basePC + 3 * u.pc, d⟩ ⟨L.basePC + 3 * u.pc + 1, d⟩ := by
      unfold Next; rw [step_branch hi0, ite_eq_right hnc]
    let d_dec := d.set L.budgetReg (b - 1)
    have hn2 : Next w L.program ⟨L.basePC + 3 * u.pc + 1, d⟩
        ⟨L.basePC + 3 * u.pc + 2, d_dec⟩ := by
      unfold Next
      have hev : (Op.bin .sub L.budgetReg L.budgetReg L.oneReg).eval w d = some d_dec := by
        rw [Op.eval_bin, hbud, h1]; simp only [BinOp.eval]; exact Data.put_of_fits hfb'
      exact step_op hi1 hev
    have hreg_dec : ∀ i, d_dec.regs (L.embT i) = u.data.regs i := fun i => by
      simp [d_dec, Function.update_of_ne (L.embT_ne_aux i).1, hreg i]
    have hbud_dec : d_dec.regs L.budgetReg = b - 1 := by simp [d_dec]
    have hz0_dec : d_dec.regs L.zeroReg = 0 := by
      simp [d_dec, Function.update_of_ne hbz.symm, hz0]
    have h1_dec : d_dec.regs L.oneReg = 1 := by
      simp [d_dec, Function.update_of_ne hb1.symm, h1]
    cases ins with
    | op o =>
      cases hev : o.eval w u.data with
      | none => simp [step, hpc, hev] at hstep
      | some x' =>
        rw [step_op hpc hev] at hstep; cases hstep
        have hemb : Function.Injective L.embT := fun i j hij =>
          Fin.ext (by simpa [SpliceLayout.embT] using congrArg Fin.val hij)
        obtain ⟨y', hy', hreg', hmem', hother⟩ := liftOp_eval hemb hreg_dec hmem hev
        have hn3 : Next w L.program ⟨L.basePC + 3 * u.pc + 2, d_dec⟩
            ⟨L.basePC + 3 * (u.pc + 1), y'⟩ := by
          unfold Next
          rw [show L.basePC + 3 * (u.pc + 1) = L.basePC + 3 * u.pc + 2 + 1 by omega]
          exact step_op hi2 hy'
        exact ⟨y', (((Relation.RelatesInSteps.refl _).head _ _ _ _ hn3).head _ _ _ _ hn2).head
          _ _ _ _ hn1, hreg', hmem',
          by rw [hother _ (fun i => (L.embT_ne_aux i).1), hbud_dec],
          by rw [hother _ (fun i => (L.embT_ne_aux i).2.1), hz0_dec],
          by rw [hother _ (fun i => (L.embT_ne_aux i).2.2.1), h1_dec]⟩
    | jump trg =>
      rw [step_jump hpc] at hstep; cases hstep
      have hn3 : Next w L.program ⟨L.basePC + 3 * u.pc + 2, d_dec⟩
          ⟨L.basePC + 3 * trg, d_dec⟩ := step_jump hi2
      exact ⟨d_dec, (((Relation.RelatesInSteps.refl _).head _ _ _ _ hn3).head _ _ _ _ hn2).head
        _ _ _ _ hn1, hreg_dec, hmem, hbud_dec, hz0_dec, h1_dec⟩
    | branch cond trg =>
      rw [step_branch hpc] at hstep; cases hstep
      have hn3 : Next w L.program ⟨L.basePC + 3 * u.pc + 2, d_dec⟩
          ⟨L.basePC + 3 * (if cond.Holds u.data then trg else u.pc + 1), d_dec⟩ := by
        unfold Next; rw [step_branch hi2]
        by_cases hc : cond.Holds u.data
        · rw [ite_eq_left ((liftCond_holds hreg_dec).mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt (liftCond_holds hreg_dec).mp hc), ite_eq_right hc]
          congr 2
      exact ⟨d_dec, (((Relation.RelatesInSteps.refl _).head _ _ _ _ hn3).head _ _ _ _ hn2).head
        _ _ _ _ hn1, hreg_dec, hmem, hbud_dec, hz0_dec, h1_dec⟩
    | halt _ => simp [step_halt hpc] at hstep
    | rand _ _ => simp [step_rand hpc] at hstep

private theorem runs_block4_sim {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    {s t : State r_T3} {n b : ℕ} (hrun : Runs w L.prog_T3 s t n) (hnb : n ≤ b)
    (hfb : Fits w b) {d : Data L.regs}
    (hreg : ∀ i, d.regs (L.embT i) = s.data.regs i) (hmem : d.mem = s.data.mem)
    (hbud : d.regs L.budgetReg = b) (hz0 : d.regs L.zeroReg = 0) (h1 : d.regs L.oneReg = 1) :
    ∃ d', Runs w L.program ⟨L.basePC + 3 * s.pc, d⟩ ⟨L.basePC + 3 * t.pc, d'⟩ (3 * n) ∧
      (∀ i, d'.regs (L.embT i) = t.data.regs i) ∧ d'.mem = t.data.mem ∧
      d'.regs L.budgetReg = b - n ∧ d'.regs L.zeroReg = 0 ∧ d'.regs L.oneReg = 1 := by
  induction hrun with
  | refl =>
    exact ⟨d, .refl _, hreg, hmem, by simpa using hbud, hz0, h1⟩
  | tail a c n' _ hstep ih =>
    obtain ⟨d1, hr1, hreg1, hmem1, hbud1, hz01, h11⟩ := ih (by omega)
    obtain ⟨d2, hr3, hreg2, hmem2, hbud2, hz02, h12⟩ :=
      runs_block4_step L hstep (by omega) (hfb.of_le (by omega)) hreg1 hmem1 hbud1 hz01 h11
    refine ⟨d2, ?_, hreg2, hmem2, by omega, hz02, h12⟩
    simpa only [show 3 * n' + 3 = 3 * (n' + 1) by omega] using hr1.trans hr3

private theorem runs_split {B : Basis} {r w : ℕ} {p : Program B r} {s t : State r} {m k : ℕ}
    (hrun : Runs w p s t m) (hkm : k ≤ m) :
    ∃ u, Runs w p s u k ∧ Runs w p u t (m - k) := by
  induction hrun with
  | refl =>
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨_, .refl _, .refl _⟩
  | tail a c n hrest hstep ih =>
    by_cases hkn : k ≤ n
    · obtain ⟨u, h1, h2⟩ := ih hkn
      exact ⟨u, h1, by
        simpa only [show n - k + 1 = n + 1 - k by omega] using h2.tail _ _ _ _ hstep⟩
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq
      exact ⟨c, hrest.tail _ _ _ _ hstep, by simp⟩

private theorem runs_eq_or_next {B : Basis} {r w : ℕ} {p : Program B r} {s t : State r} {n : ℕ}
    (hrun : Runs w p s t n) : (n = 0 ∧ s = t) ∨ ∃ u, Next w p s u := by
  induction hrun with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | tail a c n' _ hstep ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨u, hu⟩
    · exact Or.inr ⟨c, hstep⟩
    · exact Or.inr ⟨u, hu⟩

private theorem exec_block4_of_halt_within {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    {words' outList : List ℕ} {T₀ m v : ℕ} {t : State r_T3} {d : Data L.regs}
    (hrun : Runs w L.prog_T3 (State.init words') t m)
    (hhalt : step w L.prog_T3 t = .halt v)
    (hout : outputList t.data.mem v = outList)
    (hm : m + 1 ≤ T₀) (hfT0 : Fits w T₀) (h1fit : Fits w 1)
    (hreg : ∀ i, d.regs (L.embT i) = 0) (hmem : d.mem = (Data.init (r := r_T3) words').mem)
    (hbud : d.regs L.budgetReg = T₀) (hz0 : d.regs L.zeroReg = 0) (h1 : d.regs L.oneReg = 1) :
    (outList.length = 0 → Executes w L.program ⟨L.basePC, d⟩ 0 (3 * m + 9)) ∧
    (outList.length ≠ 0 → Executes w L.program ⟨L.basePC, d⟩ 1 (3 * m + 10)) := by
  have ⟨hbz, _, _, _, hzt, _⟩ := L.aux_ne
  obtain ⟨d1, hr1, hreg1, hmem1, hbud1, hz01, h11⟩ :=
    runs_block4_sim L hrun (by omega) hfT0 hreg hmem hbud hz0 h1
  have hr1' : Runs w L.program ⟨L.basePC, d⟩ ⟨L.basePC + 3 * t.pc, d1⟩ (3 * m) := by
    simpa [State.init] using hr1
  cases hpc : L.prog_T3[t.pc]? with
  | none => simp [step, hpc] at hhalt
  | some ins =>
    cases ins with
    | op _ => simp only [step, hpc] at hhalt; split at hhalt <;> cases hhalt
    | jump _ => simp [step_jump hpc] at hhalt
    | branch _ _ => simp [step_branch hpc] at hhalt
    | rand _ _ => simp [step_rand hpc] at hhalt
    | halt j =>
      rw [step_halt hpc] at hhalt
      have hv : t.data.regs j = v := Outcome.halt.inj hhalt
      have ⟨hi0, hi1, hi2⟩ := L.get_block4 hpc
      have ⟨hd0, hd1⟩ := L.get_doneT j
      have ⟨hc0, hc1, hc2, _, _, _, _⟩ := L.get_tail
      have hnc : ¬ (Cond.eq L.budgetReg L.zeroReg).Holds d1 := by
        simp [hbud1, hz01]; omega
      have hn1 : Next w L.program ⟨L.basePC + 3 * t.pc, d1⟩ ⟨L.basePC + 3 * t.pc + 1, d1⟩ := by
        unfold Next; rw [step_branch hi0, ite_eq_right hnc]
      let d2 := d1.set L.budgetReg (T₀ - m - 1)
      have hn2 : Next w L.program ⟨L.basePC + 3 * t.pc + 1, d1⟩
          ⟨L.basePC + 3 * t.pc + 2, d2⟩ := by
        unfold Next
        have hev : (Op.bin .sub L.budgetReg L.budgetReg L.oneReg).eval w d1 = some d2 := by
          rw [Op.eval_bin, hbud1, h11]; simp only [BinOp.eval]
          exact Data.put_of_fits (hfT0.of_le (by omega))
        exact step_op hi1 hev
      have hn3 : Next w L.program ⟨L.basePC + 3 * t.pc + 2, d2⟩
          ⟨L.doneTBase + 2 * j.val, d2⟩ := step_jump hi2
      have hreg2j : d2.regs (L.embT j) = v := by
        simp [d2, Function.update_of_ne (L.embT_ne_aux j).1, hreg1 j, hv]
      let d3 := d2.set L.tmpReg v
      have hn4 : Next w L.program ⟨L.doneTBase + 2 * j.val, d2⟩
          ⟨L.doneTBase + 2 * j.val + 1, d3⟩ :=
        step_op hd0 (by simp [Op.eval_copy, hreg2j, d3])
      have hn5 : Next w L.program ⟨L.doneTBase + 2 * j.val + 1, d3⟩ ⟨L.checkOutPC, d3⟩ :=
        step_jump hd1
      have hlen_mem : d3.mem v = outList.length := by
        have := congrArg List.length hout
        rw [length_outputList] at this
        simpa [d3, d2, hmem1] using this
      let d4 := d3.set L.tmpReg outList.length
      have hn6 : Next w L.program ⟨L.checkOutPC, d3⟩ ⟨L.checkOutPC + 1, d4⟩ :=
        step_op hc0 (by simp [Op.eval_load, d3, d4, hlen_mem])
      have hz0_d4 : d4.regs L.zeroReg = 0 := by
        simp only [d4, d3, d2, Data.set_regs, Function.update_of_ne hzt,
          Function.update_of_ne hbz.symm, hz01]
      have hrun_mid : Runs w L.program ⟨L.basePC, d⟩ ⟨L.checkOutPC + 1, d4⟩ (3 * m + 6) :=
        hr1'.trans ((((((Relation.RelatesInSteps.refl _).head _ _ _ _ hn6).head _ _ _ _ hn5).head
          _ _ _ _ hn4).head _ _ _ _ hn3).head _ _ _ _ hn2 |>.head _ _ _ _ hn1)
      refine ⟨fun h0 => ?_, fun hne => ?_⟩
      · have hc : (Cond.eq L.tmpReg L.zeroReg).Holds d4 := by
          rw [Cond.holds_eq, hz0_d4]; simp [d4, h0]
        have hn7 : Next w L.program ⟨L.checkOutPC + 1, d4⟩ ⟨L.ret0PC, d4⟩ := by
          unfold Next; rw [step_branch hc1, ite_eq_left hc]
        simpa only [show 3 * m + 6 + 3 = 3 * m + 9 by omega] using
          ((exec_ret0 L d4).head hn7).of_runs hrun_mid
      · have hc : ¬ (Cond.eq L.tmpReg L.zeroReg).Holds d4 := by
          rw [Cond.holds_eq, hz0_d4]; simp [d4, hne]
        have hn7 : Next w L.program ⟨L.checkOutPC + 1, d4⟩ ⟨L.checkOutPC + 2, d4⟩ := by
          unfold Next; rw [step_branch hc1, ite_eq_right hc]
        have hn8 : Next w L.program ⟨L.checkOutPC + 2, d4⟩ ⟨L.ret1PC, d4⟩ := step_jump hc2
        simpa only [show 3 * m + 6 + 4 = 3 * m + 10 by omega] using
          (((exec_ret1 L d4 h1fit).head hn8).head hn7).of_runs hrun_mid

private theorem exec_block4_of_timeout {r_p r_T3 w : ℕ} (L : SpliceLayout r_p r_T3)
    {words' : List ℕ} {T₀ m v : ℕ} {t : State r_T3} {d : Data L.regs}
    (hrun : Runs w L.prog_T3 (State.init words') t m)
    (hhalt : step w L.prog_T3 t = .halt v)
    (hm : T₀ ≤ m) (hfT0 : Fits w T₀) (h1fit : Fits w 1)
    (hreg : ∀ i, d.regs (L.embT i) = 0) (hmem : d.mem = (Data.init (r := r_T3) words').mem)
    (hbud : d.regs L.budgetReg = T₀) (hz0 : d.regs L.zeroReg = 0) (h1 : d.regs L.oneReg = 1) :
    Executes w L.program ⟨L.basePC, d⟩ 1 (3 * T₀ + 3) := by
  obtain ⟨u, hru1, hru2⟩ := runs_split hrun hm
  have hu_pc : ∃ ins, L.prog_T3[u.pc]? = some ins := by
    rcases runs_eq_or_next hru2 with ⟨_, rfl⟩ | ⟨u', hstep⟩
    · cases hpc : L.prog_T3[u.pc]? with
      | none => simp [step, hpc] at hhalt
      | some ins => exact ⟨ins, rfl⟩
    · unfold Next at hstep
      cases hpc : L.prog_T3[u.pc]? with
      | none => simp [step, hpc] at hstep
      | some ins => exact ⟨ins, rfl⟩
  obtain ⟨ins, hupc⟩ := hu_pc
  obtain ⟨d1, hr1, _, _, hbud1, hz01, _⟩ :=
    runs_block4_sim L hru1 (le_refl T₀) hfT0 hreg hmem hbud hz0 h1
  have hr1' : Runs w L.program ⟨L.basePC, d⟩ ⟨L.basePC + 3 * u.pc, d1⟩ (3 * T₀) := by
    simpa [State.init] using hr1
  have ⟨hi0, _, _⟩ := L.get_block4 hupc
  have hc : (Cond.eq L.budgetReg L.zeroReg).Holds d1 := by simp [hbud1, hz01]
  have hn1 : Next w L.program ⟨L.basePC + 3 * u.pc, d1⟩ ⟨L.ret1PC, d1⟩ := by
    unfold Next; rw [step_branch hi0, ite_eq_left hc]
  exact ((exec_ret1 L d1 h1fit).head hn1).of_runs hr1'

/-! ### Auxiliary combinatorial and arithmetic bounds for `ovStrings` -/

private theorem div_ceil_le {k om : ℕ} (hk : 1 ≤ k) (hom : 1 ≤ om) :
    (k + om - 1) / om ≤ k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases om with
    | zero => omega
    | succ om' =>
      refine Nat.div_le_of_le_mul ?_
      have h1 : k' + 1 + (om' + 1) - 1 = k' + om' + 1 := by omega
      have h2 : (om' + 1) * (k' + 1) = om' * k' + om' + k' + 1 := by ring
      omega

private theorem ov_dim_zero_mem {A B : List (List Bool)}
    (hA : A ≠ []) (hB : B ≠ []) (hd : OV.dim (A, B) = 0) :
    (A, B) ∈ Cslib.Complexity.OV := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hB
  refine ⟨a, List.mem_cons_self, b, List.mem_cons_self, fun i => Or.inl ?_⟩
  have hle : a.length ≤ OV.dim (a :: as, b :: bs) :=
    Turing.MultiTapeTM.le_listMax (List.mem_append_left _ List.mem_cons_self)
  have ha0 : a.length = 0 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

private theorem ov_maw_ncard_le (A B : List (List Bool)) (σ : ℕ) :
    { x | x ∈ mawFamily (ovStrings A B) (ovBitVec (OV.dim (A, B))) ∧
      ∀ ch ∈ x, ch < σ }.ncard ≤ A.length * B.length := by
  let M := max A.length B.length
  let f : Fin A.length × Fin B.length → List ℕ :=
    fun p => [ovLeft p.1.val, ovPivot, ovRight M p.2.val]
  let S_img : Finset (List ℕ) := (Finset.univ : Finset (Fin A.length × Fin B.length)).image f
  have hsub : { x | x ∈ mawFamily (ovStrings A B) (ovBitVec (OV.dim (A, B))) ∧
      ∀ ch ∈ x, ch < σ } ⊆ (S_img : Set (List ℕ)) := by
    intro x ⟨hx, _⟩
    obtain ⟨r, s, rfl, _⟩ := (ov_reduction_mem_maw_iff A B).mp hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(r, s), Finset.mem_univ _, rfl⟩)
  calc { x | x ∈ mawFamily (ovStrings A B) (ovBitVec (OV.dim (A, B))) ∧
        ∀ ch ∈ x, ch < σ }.ncard
      ≤ (S_img : Set (List ℕ)).ncard := Set.ncard_le_ncard hsub S_img.finite_toSet
    _ = S_img.card := Set.ncard_coe_finset S_img
    _ ≤ (Finset.univ : Finset (Fin A.length × Fin B.length)).card := Finset.card_image_le
    _ = A.length * B.length := by simp

private theorem ovStrings_main_le_totalLen (A B : List (List Bool)) :
    3 * A.length + 3 * B.length ≤ totalLen (ovStrings A B) := by
  let i0 : Fin (OV.dim (A, B) + 4) := ⟨0, by omega⟩
  have hle := stringOffset_add_length_le (ovStrings A B) i0
  rw [length_concatStrings] at hle
  have h0 : ovStrings A B i0 = ovMainString A B := by simp [ovStrings_apply, i0]
  have hlen_main : (ovMainString A B).length = 3 * A.length + 3 * B.length := by
    rw [ovMainString_val, List.length_append]
    have h1 := length_flatMap_triple (n := A.length)
      (fun r => (ovLeft r, ovPivot, ovSepP (max A.length B.length) r))
    have h2 := length_flatMap_triple (n := B.length)
      (fun s => (ovSepQ (max A.length B.length) s, ovPivot, ovRight (max A.length B.length) s))
    rw [h1, h2]
  rw [h0, hlen_main] at hle; omega

private theorem ov_branch3_fits {C_t C_w w : ℕ} (A B : List (List Bool))
    (hAne : A ≠ [])
    (hfit_ov : Fits w (((C_t + 1) * 300 + C_w * 300 + 20) *
      ((A.length + B.length + 1) * (OV.dim (A, B) + 1) + 1) ^ 2)) :
    let d := OV.dim (A, B)
    let M := max A.length B.length
    let N := A.length + B.length
    let k := d + 4
    let S := ovStrings A B
    let B_vec := ovBitVec d
    let σ := 11 * M + 2
    let n := totalLen S
    let W := (k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2)
    let T₀ := C_t * (3 * (n + k) + (n + k) * k) + 1
    3 * (n + k) + (n + k) * k ≤ 320 * ((N + 1) * (d + 1) ^ 2) ∧
      σ ≤ (n + 1) ^ 2 ∧ W ≤ k ∧
      Fits w (T₀ + 2) ∧
      Fits w (C_w * ((n + k) * (W + 1) + 1) +
        3 * { x | x ∈ mawFamily S B_vec ∧ ∀ ch ∈ x, ch < σ }.ncard) ∧
      Fits w (σ + k) ∧
      InputFits w (encodeGeneralKQuery S B_vec σ) := by
  dsimp only
  set d := OV.dim (A, B)
  set M := max A.length B.length
  set N := A.length + B.length
  set k := d + 4
  set S := ovStrings A B
  set B_vec := ovBitVec d
  set σ := 11 * M + 2
  set n := totalLen S
  set om := Nat.log 2 (n + k + 2)
  set W := (k + om - 1) / om
  set T₀ := C_t * (3 * (n + k) + (n + k) * k) + 1
  let C_w_ov := (C_t + 1) * 300 + C_w * 300 + 20
  have hd_def : OV.dim (A, B) = d := rfl
  have hM_def : max A.length B.length = M := rfl
  have hS_def : ovStrings A B = S := rfl
  have hAM : A.length ≤ M := le_max_left _ _
  have hBM : B.length ≤ M := le_max_right _ _
  have hM_pos : 1 ≤ M := by have := List.length_pos_of_ne_nil hAne; omega
  have hMN : M ≤ N := by omega
  have hS_pos : 2 ≤ (N + 1) * (d + 1) + 1 := by
    have := Nat.mul_pos (show 0 < N + 1 by omega) (show 0 < d + 1 by omega); omega
  have hS_sq : (N + 1) * (d + 1) + 1 ≤ ((N + 1) * (d + 1) + 1) ^ 2 :=
    Nat.le_self_pow (by omega) _
  have htot_le : n ≤ (6 * d + 29) * M + 2 := ovStrings_totalLen_le A B
  have h6d : (6 * d + 29) * M = 6 * (M * d) + 29 * M := by ring
  have hMd : M * d ≤ N * d := Nat.mul_le_mul_right d hMN
  have hNd : (N + 1) * (d + 1) = N * d + N + d + 1 := by ring
  have hnk_35 : n + k ≤ 35 * ((N + 1) * (d + 1) + 1) := by dsimp only [k]; omega
  have hnk_40 : n + k ≤ 40 * ((N + 1) * (d + 1)) := by dsimp only [k]; omega
  have hnk_k_le : 3 * (n + k) + (n + k) * k ≤ 320 * ((N + 1) * (d + 1) ^ 2) := by
    have hk3 : k + 3 ≤ 8 * (d + 1) := by dsimp only [k]; omega
    calc 3 * (n + k) + (n + k) * k = (n + k) * (k + 3) := by ring
      _ ≤ (40 * ((N + 1) * (d + 1))) * (8 * (d + 1)) := Nat.mul_le_mul hnk_40 hk3
      _ = 320 * ((N + 1) * (d + 1) ^ 2) := by ring
  have hσ_pow : σ ≤ (n + 1) ^ 2 := by
    have hmain : 3 * A.length + 3 * B.length ≤ n := by
      simpa only [hS_def] using ovStrings_main_le_totalLen A B
    have h3M : 3 * M ≤ n := by omega
    calc σ = 11 * M + 2 := rfl
      _ ≤ 9 * M ^ 2 + 6 * M + 1 := by
          have : M ≤ M ^ 2 := Nat.le_self_pow (by omega) M
          omega
      _ = (3 * M + 1) ^ 2 := by ring
      _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hom_pos : 1 ≤ om := Nat.log_pos (by omega) (by dsimp only [k]; omega)
  have hW_le_k : W ≤ k := div_ceil_le (by dsimp only [k]; omega) hom_pos
  have hd_le_Nd : d + 1 ≤ (N + 1) * (d + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hN_le_Nd : N ≤ (N + 1) * (d + 1) := by
    calc N ≤ N + 1 := Nat.le_succ N
      _ = (N + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (N + 1) * (d + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos d)
  have hle_ov : ∀ m ≤ 50 * ((N + 1) * (d + 1) + 1), Fits w m := fun m hm =>
    hfit_ov.of_le (by
      change m ≤ C_w_ov * ((N + 1) * (d + 1) + 1) ^ 2
      have h1 : 50 * ((N + 1) * (d + 1) + 1) ≤ 50 * ((N + 1) * (d + 1) + 1) ^ 2 :=
        Nat.mul_le_mul_left 50 hS_sq
      have h2 : 50 * ((N + 1) * (d + 1) + 1) ^ 2 ≤ C_w_ov * ((N + 1) * (d + 1) + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [C_w_ov]; omega)
      omega)
  have hfit_T0_2 : Fits w (T₀ + 2) := by
    have hk3_8 : k + 3 ≤ 8 * ((N + 1) * (d + 1) + 1) := by dsimp only [k]; omega
    have hterm280 : 3 * (n + k) + (n + k) * k ≤ 280 * ((N + 1) * (d + 1) + 1) ^ 2 := by
      calc 3 * (n + k) + (n + k) * k = (n + k) * (k + 3) := by ring
        _ ≤ (35 * ((N + 1) * (d + 1) + 1)) * (8 * ((N + 1) * (d + 1) + 1)) :=
            Nat.mul_le_mul hnk_35 hk3_8
        _ = 280 * ((N + 1) * (d + 1) + 1) ^ 2 := by ring
    refine hfit_ov.of_le ?_
    change T₀ + 2 ≤ C_w_ov * ((N + 1) * (d + 1) + 1) ^ 2
    calc T₀ + 2 = C_t * (3 * (n + k) + (n + k) * k) + 3 := by dsimp only [T₀]
      _ ≤ C_t * (280 * ((N + 1) * (d + 1) + 1) ^ 2) + 280 * ((N + 1) * (d + 1) + 1) ^ 2 := by
          have := Nat.mul_le_mul_left C_t hterm280; omega
      _ = (C_t + 1) * 280 * ((N + 1) * (d + 1) + 1) ^ 2 := by ring
      _ ≤ C_w_ov * ((N + 1) * (d + 1) + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (by dsimp only [C_w_ov]; omega)
  have hfit_T3_W : Fits w (C_w * ((n + k) * (W + 1) + 1) +
      3 * { x | x ∈ mawFamily S B_vec ∧ ∀ ch ∈ x, ch < σ }.ncard) := by
    have hW1_6 : W + 1 ≤ 6 * ((N + 1) * (d + 1) + 1) := by dsimp only [k] at hW_le_k; omega
    have hterm_W : (n + k) * (W + 1) + 1 ≤ 220 * ((N + 1) * (d + 1) + 1) ^ 2 := by
      calc (n + k) * (W + 1) + 1
          ≤ (35 * ((N + 1) * (d + 1) + 1)) * (6 * ((N + 1) * (d + 1) + 1)) + 1 := by
              have := Nat.mul_le_mul hnk_35 hW1_6; omega
        _ = 210 * ((N + 1) * (d + 1) + 1) ^ 2 + 1 := by ring
        _ ≤ 220 * ((N + 1) * (d + 1) + 1) ^ 2 := by omega
    have hncard : { x | x ∈ mawFamily S B_vec ∧ ∀ ch ∈ x, ch < σ }.ncard ≤
        ((N + 1) * (d + 1) + 1) ^ 2 := by
      have h1 := ov_maw_ncard_le A B σ
      have hAB : A.length * B.length ≤ N ^ 2 := by
        calc A.length * B.length ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
          _ = N ^ 2 := (sq N).symm
      exact le_trans h1 (le_trans hAB (Nat.pow_le_pow_left (by omega) 2))
    refine hfit_ov.of_le ?_
    calc C_w * ((n + k) * (W + 1) + 1) +
          3 * { x | x ∈ mawFamily S B_vec ∧ ∀ ch ∈ x, ch < σ }.ncard
        ≤ C_w * (220 * ((N + 1) * (d + 1) + 1) ^ 2) + 3 * ((N + 1) * (d + 1) + 1) ^ 2 := by
            have := Nat.mul_le_mul_left C_w hterm_W
            have := Nat.mul_le_mul_left 3 hncard
            omega
      _ = (C_w * 220 + 3) * ((N + 1) * (d + 1) + 1) ^ 2 := by ring
      _ ≤ C_w_ov * ((N + 1) * (d + 1) + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (by dsimp only [C_w_ov]; omega)
  have hfit_sigk : Fits w (σ + k) := hle_ov _ (by dsimp only [σ, k]; omega)
  have hin_T3 : InputFits w (encodeGeneralKQuery S B_vec σ) := by
    have hwl : (encodeGeneralKQuery S B_vec σ).length = 2 + 2 * k + n :=
      length_encodeGeneralKQuery S B_vec σ
    refine ⟨hle_ov _ (by dsimp only [k] at hwl ⊢; omega), fun v hv => ?_⟩
    rw [encodeGeneralKQuery_val] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_finRange, true_and] at hv
    rcases hv with (((rfl | rfl) | ⟨idx, rfl⟩) | ⟨idx, rfl⟩) | hcat
    · exact hfit_sigk.of_le (by omega)
    · exact hfit_sigk.of_le (by omega)
    · split_ifs <;> exact hle_ov _ (by omega)
    · have hli := stringOffset_add_length_le S idx
      rw [length_concatStrings] at hli
      exact hle_ov _ (by omega)
    · obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hcat
      obtain ⟨⟨idx, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S hpos
      dsimp only at hr hsum
      have hch : v ∈ S idx := by
        rw [← hget]
        have h1 : (concatStrings S)[pos]'hpos = (S idx)[r]'hr := by
          convert getElem_concatStrings_at S idx hr using 2; exact hsum.symm
        rw [h1]; exact List.getElem_mem hr
      have hlt : v < σ := ovStrings_alphabet_lt A B idx v hch
      exact hfit_sigk.of_le (by omega)
  exact ⟨hnk_k_le, hσ_pow, hW_le_k, hfit_T0_2, hfit_T3_W, hfit_sigk, hin_T3⟩

public section

/-- **Word-RAM Orthogonal Vectors Hypothesis (`WordRAMOVH`)**:
For every `ε > 0` and `e : ℕ`, there is no uniform, deterministic, width-blind Word-RAM program
deciding `Cslib.Complexity.OV` (on `encodeOVInstance A B`) in `O((N + 1)^(2 - ε) · (d + 1)^e)`
steps whenever the word width fits `O(((N + 1)(d + 1) + 1)²)`. -/
@[expose] def WordRAMOVH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ e : ℕ,
    ¬ ∃ (r C_t C_w : ℕ) (prog : Program .standard r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (A B : List (List Bool)) (w : ℕ),
        let N := A.length + B.length
        let d := Cslib.Complexity.OV.dim (A, B)
        Fits w (C_w * ((N + 1) * (d + 1) + 1) ^ 2) →
        InputFits w (encodeOVInstance A B) →
        ∃ out steps,
          Executes w prog (State.init (encodeOVInstance A B)) out steps ∧
          (out = 1 ↔ (A, B) ∈ Cslib.Complexity.OV) ∧
          (out = 0 ∨ out = 1) ∧
          (steps : ℝ) ≤ (C_t : ℝ) * ((N + 1 : ℝ) ^ (2 - ε) * (d + 1 : ℝ) ^ e)

/-- **Claimed General-`B` Statement of Theorem 3 (`main.tex:858-863`)**:
Exact general-`B` counterpart of `theorem3_allOnes` and `theorem3_oneZero`, asserting a single
uniform, deterministic, width-blind Word-RAM program computing `MAW(𝒮_B)` for arbitrary nonzero
bit vectors `B` in `O((c + 1)(n + k) + (n + k) ⌈k / log₂(n + k + 2)⌉ + |MAW(𝒮_B)|)` time. -/
@[expose] def ClaimedTheorem3General : Prop :=
  ∃ (r C_t C_s C_w : ℕ) (prog : Program .standard r) (frontier : Fin r),
    ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
    ∀ {k c : ℕ} [Nonempty (Fin k)] (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ),
      (∃ i : Fin k, B i = true) →
      (∀ i : Fin k, ∀ ch ∈ S i, ch < σ) →
      σ ≤ (totalLen S + 1) ^ c →
      let n := totalLen S
      let W := (k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2)
      ∀ w,
        Fits w (C_w * ((n + k) * (W + 1) + 1) +
          3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard) →
        Fits w (σ + k) →
        InputFits w (encodeGeneralKQuery S B σ) →
        ∃ outList steps y,
          Runs w prog (State.init (encodeGeneralKQuery S B σ)) y (steps - 1) ∧
          ExecutesList w prog (State.init (encodeGeneralKQuery S B σ)) outList steps ∧
          let out := decodeMawTriples (concatStrings S) outList
          outList.length = 3 * out.length ∧
          steps ≤ C_t * ((c + 1) * (n + k) + (n + k) * W + out.length) ∧
          y.data.regs frontier - outList.length ≤ C_s * ((n + k) * (W + 1) + 1) ∧
          out.Nodup ∧
          (∀ x, x ∈ out ↔ x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ)

/-- **Conditional Refutation of Theorem 3 for General `B` (`main.tex:858-863`)**:
If Theorem 3 held for arbitrary nonzero bit vectors `B` (specifically `B = 1 0^{d+3}` with
`z = d + 3 ≥ 2`), then splicing the `O(N · d)` Word-RAM preprocessor `ovPrepProg` with a
budget-checked simulator of the claimed Theorem 3 program decides `Cslib.Complexity.OV` in
`O(N · d²)` time, refuting `WordRAMOVH`. -/
theorem theorem3_general_refutes_WordRAMOVH :
    ClaimedTheorem3General → ¬ WordRAMOVH := by
  rintro ⟨r_T3, C_t, _, C_w, prog_T3, _, hnw_T3, _, hT3⟩ hOVH
  obtain ⟨r_p, C_p, pc_p, prog_p0, hnw_p0, frontier_p, _, hex_p⟩ :=
    (ovPrepProg_realizes C_t).exists_standard_basis_init_program_state_from_words (i := 0)
  let prog_p := stripRand prog_p0
  let L : SpliceLayout r_p r_T3 := ⟨prog_p, prog_T3⟩
  have hnw_p : ¬prog_p.ReadsWidth := not_readsWidth_stripRand hnw_p0
  let C_w_ov := (C_t + 1) * 300 + C_w * 300 + 20
  let C_final := 500 * (C_p + 1) + 1000 * (C_t + 1) + r_T3 + 50
  refine hOVH ((1 : ℝ) / 2) (by norm_num) 2
    ⟨L.regs, C_final, C_w_ov, L.program, L.not_readsWidth hnw_p hnw_T3, L.isRandFree, ?_⟩
  intro A B w
  dsimp only
  set N := A.length + B.length
  set d := OV.dim (A, B)
  set M := max A.length B.length
  set words := encodeOVInstance A B
  intro hfit_ov hin_ov
  have hd_def : OV.dim (A, B) = d := rfl
  have hN_def : A.length + B.length = N := rfl
  have hS_pos : 2 ≤ (N + 1) * (d + 1) + 1 := by
    have : 1 ≤ (N + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos d); omega
  have hS_sq : (N + 1) * (d + 1) + 1 ≤ ((N + 1) * (d + 1) + 1) ^ 2 :=
    Nat.le_self_pow (by omega) _
  have hfit_prep : Fits w ((C_t + 1) * (300 * ((N + 1) * (d + 1) + 1) ^ 2)) :=
    hfit_ov.of_le (by
      have : (C_t + 1) * (300 * ((N + 1) * (d + 1) + 1) ^ 2) =
          (C_t + 1) * 300 * ((N + 1) * (d + 1) + 1) ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by dsimp only [C_w_ov]; omega))
  have hfit_1 : Fits w 1 := hfit_ov.of_le (Nat.mul_pos (by dsimp only [C_w_ov]; omega)
    (Nat.pow_pos (by omega)))
  have hwords_len : words.length = 3 + N * d := length_encodeOVInstance A B
  have hfit_fr0 : Fits w (words.length + 1) := hfit_ov.of_le (by
    have hNd : (N + 1) * (d + 1) = N * d + N + d + 1 := by ring
    have h1 : 3 + N * d + 1 ≤ 4 * ((N + 1) * (d + 1) + 1) := by omega
    have h2 : 4 * ((N + 1) * (d + 1) + 1) ≤ 4 * ((N + 1) * (d + 1) + 1) ^ 2 :=
      Nat.mul_le_mul_left 4 hS_sq
    have h3 : 4 * ((N + 1) * (d + 1) + 1) ^ 2 ≤ C_w_ov * ((N + 1) * (d + 1) + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by dsimp only [C_w_ov]; omega)
    omega)
  obtain ⟨hsf_p, hv_p, hmc_p, hret_nil, hret_d0, hret_main⟩ :=
    ovPrepProg_spec (C_t := C_t) (w := w) A B hfit_prep
  simp only [hd_def, hN_def] at hmc_p
  obtain ⟨y_p, m_p, hrun_p0, hhalt_p0, hmem_p_eq, _, hm_p_le⟩ :=
    hex_p w () words (fun j => nomatch j) (Nat.zero_le _) hfit_fr0 hin_ov hsf_p hv_p
  set s₀ := Memory.State.init words
  have hrc_eq := runClient_memSpec_eq w s₀ (ovPrepProg C_t ())
  have hcs_eq : (Memory.spec w).clientState s₀ (ovPrepProg C_t ()) =
      (Memory.spec 0).clientState s₀ (ovPrepProg C_t ()) := by
    simp only [StateTransitionSpec.clientState, hrc_eq]
  have hcr_eq : (Memory.spec w).clientResult s₀ (ovPrepProg C_t ()) =
      (Memory.spec 0).clientResult s₀ (ovPrepProg C_t ()) := by
    simp only [StateTransitionSpec.clientResult, hrc_eq]
  rw [hcs_eq] at hmem_p_eq; rw [hcr_eq] at hhalt_p0
  set ret := (Memory.spec 0).clientResult s₀ (ovPrepProg C_t ())
  have hmem_p : y_p.mem = ((Memory.spec 0).clientState s₀ (ovPrepProg C_t ())).mem := by
    simpa only [memoryState] using congrArg Memory.State.mem hmem_p_eq
  have hrun_p : Runs w prog_p (State.init words) ⟨pc_p, y_p⟩ m_p := runs_stripRand hrun_p0
  have hhalt_p : step w prog_p ⟨pc_p, y_p⟩ = .halt ret := by
    simpa only [wordWords, Equiv.funUnique_symm_apply, Equiv.coe_toEmbedding,
      uniqueElim_const] using step_stripRand_of_halt hhalt_p0
  obtain ⟨d_disp, hrun_disp, hmem_disp, htmp_disp⟩ := runs_to_dispatch L hrun_p hhalt_p
  have hmp_bound : m_p ≤ 210 * (C_p + 1) * ((N + 1) * (d + 1) + 1) := by
    change m_p + 1 ≤ C_p * (memoryCost (ovPrepProg C_t ()) s₀ + 0 + 1) + 1 at hm_p_le
    simp only [Nat.add_zero] at hm_p_le
    have h1 : memoryCost (ovPrepProg C_t ()) s₀ + 1 ≤ 201 * ((N + 1) * (d + 1) + 1) := by omega
    have h2 : C_p * (memoryCost (ovPrepProg C_t ()) s₀ + 1) ≤
        C_p * (201 * ((N + 1) * (d + 1) + 1)) := Nat.mul_le_mul_left C_p h1
    have h3 : C_p * (201 * ((N + 1) * (d + 1) + 1)) ≤
        210 * (C_p + 1) * ((N + 1) * (d + 1) + 1) := by
      calc C_p * (201 * ((N + 1) * (d + 1) + 1))
          = 201 * C_p * ((N + 1) * (d + 1) + 1) := by ring
        _ ≤ 210 * (C_p + 1) * ((N + 1) * (d + 1) + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hreal_bound : ∀ steps : ℕ, steps ≤ C_final * ((N + 1) * (d + 1) ^ 2) →
      (steps : ℝ) ≤ (C_final : ℝ) * ((N + 1 : ℝ) ^ ((2 : ℝ) - 1 / 2) * (d + 1 : ℝ) ^ (2 : ℕ)) := by
    intro steps hst
    have h1 : (steps : ℝ) ≤ (C_final : ℝ) * ((N + 1 : ℝ) * (d + 1 : ℝ) ^ (2 : ℕ)) := by
      exact_mod_cast hst
    have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 N
    have hrpow : (N + 1 : ℝ) ≤ (N + 1 : ℝ) ^ ((2 : ℝ) - 1 / 2) := by
      calc (N + 1 : ℝ) = (N + 1 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N + 1 : ℝ) ^ ((2 : ℝ) - 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hmul : (N + 1 : ℝ) * (d + 1 : ℝ) ^ (2 : ℕ) ≤
        (N + 1 : ℝ) ^ ((2 : ℝ) - 1 / 2) * (d + 1 : ℝ) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right hrpow (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg C_final))
  have hNd_le_Nd2 : (N + 1) * (d + 1) + 1 ≤ 2 * ((N + 1) * (d + 1) ^ 2) := by
    have h1 : 1 ≤ (N + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos d)
    have h2 : (N + 1) * (d + 1) ≤ (N + 1) * (d + 1) ^ 2 := by
      rw [sq, ← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
    omega
  have hmp_Nd2 : m_p ≤ 420 * (C_p + 1) * ((N + 1) * (d + 1) ^ 2) := by
    calc m_p ≤ 210 * (C_p + 1) * ((N + 1) * (d + 1) + 1) := hmp_bound
      _ ≤ 210 * (C_p + 1) * (2 * ((N + 1) * (d + 1) ^ 2)) := Nat.mul_le_mul_left _ hNd_le_Nd2
      _ = 420 * (C_p + 1) * ((N + 1) * (d + 1) ^ 2) := by ring
  have hNd2_pos : 1 ≤ (N + 1) * (d + 1) ^ 2 :=
    Nat.mul_pos (Nat.succ_pos N) (Nat.pow_pos (Nat.succ_pos d))
  -- Branch 1: `A = [] ∨ B = []`
  by_cases hnil : A = [] ∨ B = []
  · have hret0 : ret = 0 := hret_nil hnil
    have hex0 := (exec_dispatch_zero L d_disp (by rw [htmp_disp, hret0]) hfit_1).of_runs hrun_disp
    have hnotOV : (A, B) ∉ Cslib.Complexity.OV := by
      rintro ⟨a, ha, b, hb, _⟩
      rcases hnil with rfl | rfl <;> simp at ha hb
    refine ⟨0, m_p + 3 + 5, hex0, ⟨by omega, fun h => absurd h hnotOV⟩, Or.inl rfl,
      hreal_bound _ ?_⟩
    have h8 : 8 ≤ 8 * ((N + 1) * (d + 1) ^ 2) := Nat.le_mul_of_pos_right 8 hNd2_pos
    calc m_p + 3 + 5 ≤ 420 * (C_p + 1) * ((N + 1) * (d + 1) ^ 2) + 8 * ((N + 1) * (d + 1) ^ 2) :=
            by omega
      _ = (420 * (C_p + 1) + 8) * ((N + 1) * (d + 1) ^ 2) := by ring
      _ ≤ C_final * ((N + 1) * (d + 1) ^ 2) :=
          Nat.mul_le_mul_right _ (by dsimp only [C_final]; omega)
  push Not at hnil
  obtain ⟨hAne, hBne⟩ := hnil
  -- Branch 2: `d = 0`
  by_cases hd0 : d = 0
  · have hret1 : ret = 1 := hret_d0 hAne hBne hd0
    have hex1 := (exec_dispatch_one L d_disp (by rw [htmp_disp, hret1]) hfit_1).of_runs hrun_disp
    have hOV : (A, B) ∈ Cslib.Complexity.OV := ov_dim_zero_mem hAne hBne hd0
    refine ⟨1, m_p + 3 + 6, hex1, ⟨fun _ => hOV, fun _ => rfl⟩, Or.inr rfl, hreal_bound _ ?_⟩
    have h9 : 9 ≤ 9 * ((N + 1) * (d + 1) ^ 2) := Nat.le_mul_of_pos_right 9 hNd2_pos
    calc m_p + 3 + 6 ≤ 420 * (C_p + 1) * ((N + 1) * (d + 1) ^ 2) + 9 * ((N + 1) * (d + 1) ^ 2) :=
            by omega
      _ = (420 * (C_p + 1) + 9) * ((N + 1) * (d + 1) ^ 2) := by ring
      _ ≤ C_final * ((N + 1) * (d + 1) ^ 2) :=
          Nat.mul_le_mul_right _ (by dsimp only [C_final]; omega)
  -- Branch 3: `A ≠ []`, `B ≠ []`, `d ≠ 0`
  obtain ⟨hmem_init, hret_eq⟩ := hret_main hAne hBne hd0
  set k := d + 4
  set S := ovStrings A B
  set B_vec := ovBitVec d
  set σ := 11 * M + 2
  set n := totalLen S
  set words' := encodeGeneralKQuery S B_vec σ
  set T₀ := C_t * (3 * (n + k) + (n + k) * k) + 1
  have hM_def : max A.length B.length = M := rfl
  have hS_def : ovStrings A B = S := rfl
  have hk_def : d + 4 = k := rfl
  have hn_def : totalLen S = n := rfl
  obtain ⟨hnk_k_le, hσ_pow, hW_le_k, hfit_T0_2, hfit_T3_W, hfit_sigk, hin_T3⟩ :=
    ov_branch3_fits (C_t := C_t) (C_w := C_w) (w := w) A B hAne hfit_ov
  simp only [hd_def, hM_def, hN_def, hS_def, hk_def, hn_def] at hnk_k_le hσ_pow hW_le_k hret_eq
  simp only [hd_def, hM_def, hS_def, hk_def, hn_def] at hfit_T0_2 hfit_T3_W hfit_sigk hin_T3
  have hfit_T0 : Fits w T₀ := hfit_T0_2.of_le (by omega)
  obtain ⟨d_base, hrun_base, hmem_base, hreg_base, hbud_base, hz0_base, h1_base⟩ :=
    runs_dispatch_to_base L d_disp (by rw [htmp_disp, hret_eq]) hfit_T0_2
  have hmem_base' : d_base.mem = (Data.init (r := r_T3) words').mem := by
    rw [hmem_base, hmem_disp, hmem_p]; exact hmem_init
  have hne_k : Nonempty (Fin k) := ⟨⟨0, by dsimp only [k]; omega⟩⟩
  have hB_one : ∃ i : Fin k, B_vec i = true :=
    ⟨⟨0, by dsimp only [k]; omega⟩, by simp [B_vec, ovBitVec_apply]⟩
  have hchar : ∀ i : Fin k, ∀ ch ∈ S i, ch < σ := ovStrings_alphabet_lt A B
  obtain ⟨outList, steps_T, _, _, hex_T3, hout_len3, hsteps_T, _, _, hmem_T3⟩ :=
    @hT3 k 2 hne_k S B_vec σ hB_one hchar hσ_pow w hfit_T3_W hfit_sigk hin_T3
  obtain ⟨t_T, m_T, outPtr, hrun_T, hhalt_T, hout_eq, _, hsteps_eq⟩ := hex_T3
  have hrun_to_base :
      Runs w L.program (State.init words) ⟨L.basePC, d_base⟩ (m_p + 3 + (6 + r_T3)) :=
    hrun_disp.trans hrun_base
  have htotal_le : m_p + 3 + (6 + r_T3) + (3 * T₀ + 10) ≤ C_final * ((N + 1) * (d + 1) ^ 2) := by
    have h1 : 3 * T₀ + 10 ≤ 960 * (C_t + 1) * ((N + 1) * (d + 1) ^ 2) + 13 := by
      have := Nat.mul_le_mul_left C_t hnk_k_le
      calc 3 * T₀ + 10 = 3 * (C_t * (3 * (n + k) + (n + k) * k)) + 13 := by
              dsimp only [T₀]; omega
        _ ≤ 3 * (C_t * (320 * ((N + 1) * (d + 1) ^ 2))) + 13 := by omega
        _ = 960 * C_t * ((N + 1) * (d + 1) ^ 2) + 13 := by ring
        _ ≤ 960 * (C_t + 1) * ((N + 1) * (d + 1) ^ 2) + 13 := by
            have := Nat.mul_le_mul_right ((N + 1) * (d + 1) ^ 2)
              (show 960 * C_t ≤ 960 * (C_t + 1) by omega)
            omega
    have h3 : r_T3 + 22 ≤ (r_T3 + 22) * ((N + 1) * (d + 1) ^ 2) :=
      Nat.le_mul_of_pos_right _ hNd2_pos
    calc m_p + 3 + (6 + r_T3) + (3 * T₀ + 10)
        ≤ 420 * (C_p + 1) * ((N + 1) * (d + 1) ^ 2) +
          960 * (C_t + 1) * ((N + 1) * (d + 1) ^ 2) + (r_T3 + 22) * ((N + 1) * (d + 1) ^ 2) := by
            omega
      _ = (420 * (C_p + 1) + 960 * (C_t + 1) + (r_T3 + 22)) * ((N + 1) * (d + 1) ^ 2) := by ring
      _ ≤ C_final * ((N + 1) * (d + 1) ^ 2) :=
          Nat.mul_le_mul_right _ (by dsimp only [C_final]; omega)
  -- Case split on `(A, B) ∈ OV`
  by_cases hOV : (A, B) ∈ Cslib.Complexity.OV
  · obtain ⟨w_maw, hw_maw⟩ := (ov_reduction_nonempty_iff A B).mpr hOV
    have hw_lt : ∀ ch ∈ w_maw, ch < σ := by
      obtain ⟨r, s, rfl, _⟩ := (ov_reduction_mem_maw_iff A B).mp hw_maw
      intro ch hch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl | rfl <;>
        simp only [ovLeft_val, ovPivot_val, ovRight_val, σ] <;> omega
    have hw_in : w_maw ∈ decodeMawTriples (concatStrings S) outList :=
      (hmem_T3 w_maw).mpr ⟨hw_maw, hw_lt⟩
    have hout_ne0 : outList.length ≠ 0 := by
      have hpos : 1 ≤ (decodeMawTriples (concatStrings S) outList).length :=
        List.length_pos_of_mem hw_in
      omega
    by_cases hwithin : m_T + 1 ≤ T₀
    · have hex1 := ((exec_block4_of_halt_within L hrun_T hhalt_T hout_eq hwithin hfit_T0 hfit_1
          hreg_base hmem_base' hbud_base hz0_base h1_base).2 hout_ne0).of_runs hrun_to_base
      exact ⟨1, m_p + 3 + (6 + r_T3) + (3 * m_T + 10), hex1,
        ⟨fun _ => hOV, fun _ => rfl⟩, Or.inr rfl, hreal_bound _ (by omega)⟩
    · have hex1 := (exec_block4_of_timeout L hrun_T hhalt_T (by omega) hfit_T0 hfit_1
          hreg_base hmem_base' hbud_base hz0_base h1_base).of_runs hrun_to_base
      exact ⟨1, m_p + 3 + (6 + r_T3) + (3 * T₀ + 3), hex1,
        ⟨fun _ => hOV, fun _ => rfl⟩, Or.inr rfl, hreal_bound _ (by omega)⟩
  · have hout_nil : decodeMawTriples (concatStrings S) outList = [] := by
      cases hdec : decodeMawTriples (concatStrings S) outList with
      | nil => rfl
      | cons w_maw ws =>
        have hw := (hmem_T3 w_maw).mp (by rw [hdec]; exact List.mem_cons_self)
        exact absurd ((ov_reduction_nonempty_iff A B).mp ⟨w_maw, hw.1⟩) hOV
    have hout_len0 : outList.length = 0 := by rw [hout_len3, hout_nil]; rfl
    have hwithin : m_T + 1 ≤ T₀ := by
      have h1 : steps_T ≤ C_t * (3 * (n + k) + (n + k) *
          ((k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2))) := by
        simpa [hout_nil] using hsteps_T
      have h2 : (n + k) * ((k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2)) ≤
          (n + k) * k := Nat.mul_le_mul_left (n + k) hW_le_k
      have h3 : C_t * (3 * (n + k) + (n + k) *
          ((k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2))) ≤
          C_t * (3 * (n + k) + (n + k) * k) := Nat.mul_le_mul_left C_t (by omega)
      dsimp only [T₀]; omega
    have hex0 := ((exec_block4_of_halt_within L hrun_T hhalt_T hout_eq hwithin hfit_T0 hfit_1
        hreg_base hmem_base' hbud_base hz0_base h1_base).1 hout_len0).of_runs hrun_to_base
    exact ⟨0, m_p + 3 + (6 + r_T3) + (3 * m_T + 9), hex0,
      ⟨by omega, fun h => absurd h hOV⟩, Or.inl rfl, hreal_bound _ (by omega)⟩

end

end Papers.arxiv_2307_01967
