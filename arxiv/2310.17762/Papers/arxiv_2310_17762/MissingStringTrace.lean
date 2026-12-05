module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import Papers.arxiv_2310_17762.CircuitLowerBound
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-3 `AC^0` `MissingString` Specifications and Traced `Histree` Verification

Defines the `MissingString` search problem, polynomial-time-uniform depth-3 `OR-AND-OR` `AC^0`
circuit families over `Cslib.Circuits.Boolean.Unbounded.signature`, and the traced polynomial-time
simulator of `verifyHistory` used to establish Corollary 8 and Theorem 7 (`[VW23]`) in
`MissingString.lean`, from Section 1.1 of Zeyong Li, *Symmetric Exponential Time Requires
Near-Maximum Circuit Size: Simplified, Truly Uniform* (`arXiv:2310.17762`,
`ECCC_4_4_2024.tex:113-130`).

## Main definitions

* `missingStringBlock`, `SolvesMissingString`: the `MissingString` search problem on lists of
  `m` strings in `{0,1}^n`.
* `Depth3MissingStringSpec`, `Depth3MissingStringSpec.toCircuit`, `UniformDepth3MissingString`:
  polynomial-time-uniform families of depth-3 `OR-AND-OR` unbounded fan-in circuits of size
  `2 ^ poly(n)` solving `MissingString`.
* `msRowOfBits`, `msRowFunc`, `msVerifyTrace`: traced `Histree` verifier emitting all
  inspected `(row, answer)` pairs.

## Main results

* `Depth3MissingStringSpec.depthWith_toCircuit_le`, `Depth3MissingStringSpec.size_toCircuit`,
  `Depth3MissingStringSpec.eval_toCircuit_eq_true_iff`: structural depth, size, and semantic
  characterization of compiled depth-3 `AC^0` circuits.
* `msVerifyTrace_valid_rows`, `msVerifyTrace_agrees`, `exists_truthful_answers`,
  `computableInPolyTime_msVerifyTrace`: soundness, truthful-slot completeness, and
  polynomial-time computability of the traced `Histree` verifier.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Filter

/-! ### The `MissingString` Problem and Uniform Depth-3 `AC^0` Circuits -/

/-- Extract the `i`-th `n`-bit string from a concatenated input `x : BitString (m * n)`. -/
@[expose] def missingStringBlock {m n : ℕ} (x : BitString (m * n)) (i : Fin m) : BitString n :=
  fun j : Fin n =>
    x ⟨i.val * n + j.val, by
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by rw [Nat.succ_mul]
        _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩

/-- Coordinate formula for `missingStringBlock`. -/
theorem missingStringBlock_apply {m n : ℕ} (x : BitString (m * n)) (i : Fin m) (j : Fin n) :
    missingStringBlock x i j =
      x ⟨i.val * n + j.val, by
        calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * n := by rw [Nat.succ_mul]
          _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩ := rfl

/-- A function `f : BitString (m * n) → BitString n` solves `MissingString` on `m` strings of
length `n` if its output differs from every input string (`ECCC_4_4_2024.tex:114`). -/
@[expose] def SolvesMissingString (m n : ℕ) (f : BitString (m * n) → BitString n) : Prop :=
  ∀ (x : BitString (m * n)) (i : Fin m), f x ≠ missingStringBlock x i

/-- Polynomial-time-uniform specification of a depth-3 `OR-AND-OR` `AC^0` circuit family of
size `2 ^ poly(n)` mapping `m n` strings of length `n` to an `n`-bit string. -/
structure Depth3MissingStringSpec (m : ℕ → ℕ) where
  /-- Polynomial bit-length of the top `OR`-gate fan-in index `u`. -/
  pU : Polynomial ℕ
  /-- Polynomial bit-length of the middle `AND`-gate fan-in index `v`. -/
  pV : Polynomial ℕ
  /-- Direct-connection bottom `OR`-clause generator: given `((n, j), (u, v))`, outputs the
  list of literals `((row, col), sign)` feeding the `(j, u, v)` bottom `OR` gate. -/
  litList : ((ℕ × ℕ) × (List Bool × List Bool)) → List ((ℕ × ℕ) × Bool)
  /-- Polynomial-time uniformity of `litList`. -/
  litList_polyTime :
    ComputableInPolyTime litList
      (encPair (encPair encUnary encUnary) (encPair encBits encBits))
      (encList (encPair (encPair encNat encUnary) encBool))
  /-- Every emitted literal addresses a valid input bit `(row, col)` with `row < m n` and
  `col < n`. -/
  litList_valid :
    ∀ n j u v row col s,
      j < n → u.length = pU.eval n → v.length = pV.eval n →
      ((row, col), s) ∈ litList ((n, j), (u, v)) → row < m n ∧ col < n

/-- Bottom `OR` clause (`AltFormula (m n * n) 1`) for output bit `j` and branch `(u, v)`. -/
def Depth3MissingStringSpec.bottomClause {m : ℕ → ℕ} (S : Depth3MissingStringSpec m)
    (n : ℕ) (j : Fin n) (u : BitString (S.pU.eval n)) (v : BitString (S.pV.eval n)) :
    AltFormula (m n * n) 1 :=
  (S.litList ((n, j.val), (List.ofFn u, List.ofFn v))).attach.map fun ⟨⟨⟨row, col⟩, s⟩, hmem⟩ =>
    have h := S.litList_valid n j.val (List.ofFn u) (List.ofFn v) row col s j.isLt
      List.length_ofFn List.length_ofFn hmem
    (⟨row * n + col, by
      calc row * n + col < row * n + n := Nat.add_lt_add_left h.2 _
        _ = (row + 1) * n := by rw [Nat.succ_mul]
        _ ≤ m n * n := Nat.mul_le_mul_right n h.1⟩, s)

/-- Depth-3 `OR-AND-OR` alternating formula for output bit `j` of `S` at string length `n`. -/
noncomputable def Depth3MissingStringSpec.altFormula {m : ℕ → ℕ} (S : Depth3MissingStringSpec m)
    (n : ℕ) (j : Fin n) : AltFormula (m n * n) 3 :=
  AltFormula.gate fun u : BitString (S.pU.eval n) =>
    AltFormula.gate fun v : BitString (S.pV.eval n) =>
      S.bottomClause n j u v

/-- Compiled `n`-output unbounded fan-in Boolean circuit for `S` at string length `n`, sharing
one input-literal negation layer across all `n` output bits. -/
noncomputable def Depth3MissingStringSpec.toCircuit {m : ℕ → ℕ} (S : Depth3MissingStringSpec m)
    (n : ℕ) : Circuit Unbounded.signature (m n * n) n :=
  (Circuit.pi fun j : Fin n => (AltFormula.toFormula .or (S.altFormula n j)).toCircuit).comp
    (AltFormula.literalsCircuit (m n * n))

/-- Every compiled circuit `S.toCircuit n` has `AND`/`OR` depth at most `3`. -/
theorem Depth3MissingStringSpec.depthWith_toCircuit_le {m : ℕ → ℕ}
    (S : Depth3MissingStringSpec m) (n : ℕ) :
    (S.toCircuit n).depthWith Unbounded.andOrCost ≤ 3 :=
  calc (S.toCircuit n).depthWith Unbounded.andOrCost
      ≤ (Circuit.pi fun j : Fin n =>
          (AltFormula.toFormula .or (S.altFormula n j)).toCircuit).depthWith Unbounded.andOrCost +
          (AltFormula.literalsCircuit (m n * n)).depthWith Unbounded.andOrCost :=
        Circuit.depthWith_comp_le _ _ _
    _ ≤ 3 + 0 := Nat.add_le_add
        (Circuit.depthWith_pi_le _ _ fun _ =>
          (Formula.depthWith_toCircuit_le _ _).trans (AltFormula.depthWith_toFormula_le .or _))
        (AltFormula.depthWith_literalsCircuit _).le
    _ = 3 := rfl

/-- Every compiled circuit `S.toCircuit n` has total depth (counting input negations) at most
`4`. -/
theorem Depth3MissingStringSpec.depth_toCircuit_le {m : ℕ → ℕ}
    (S : Depth3MissingStringSpec m) (n : ℕ) :
    (S.toCircuit n).depth ≤ 4 :=
  calc (S.toCircuit n).depth
      ≤ (Circuit.pi fun j : Fin n =>
          (AltFormula.toFormula .or (S.altFormula n j)).toCircuit).depth +
          (AltFormula.literalsCircuit (m n * n)).depth :=
        Circuit.depth_comp_le _ _
    _ ≤ 3 + 1 := Nat.add_le_add
        (Circuit.depth_pi_le _ fun _ =>
          (Formula.depth_toCircuit_le _).trans (AltFormula.depth_toFormula_le .or _))
        (AltFormula.depth_literalsCircuit_le _)
    _ = 4 := rfl

private theorem size_bottomClause {m : ℕ → ℕ} (S : Depth3MissingStringSpec m)
    (n : ℕ) (j : Fin n) (u : BitString (S.pU.eval n)) (v : BitString (S.pV.eval n)) :
    AltFormula.size (S.bottomClause n j u v) = 1 := by
  have hzero : ((S.bottomClause n j u v).map AltFormula.size).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨l, -, rfl⟩ := ha
    rfl
  change 1 + ((S.bottomClause n j u v).map AltFormula.size).sum = 1
  omega

/-- Exact gate count of `S.toCircuit n`: `n * (1 + 2 ^ pU(n) * (1 + 2 ^ pV(n))) + m n * n`,
which is `2 ^ poly(n)` whenever `m n ≤ 2 ^ n`. -/
theorem Depth3MissingStringSpec.size_toCircuit {m : ℕ → ℕ}
    (S : Depth3MissingStringSpec m) (n : ℕ) :
    (S.toCircuit n).size =
      n * (1 + 2 ^ S.pU.eval n * (1 + 2 ^ S.pV.eval n)) + m n * n := by
  have hsz : ∀ j : Fin n, AltFormula.size (S.altFormula n j) =
      1 + 2 ^ S.pU.eval n * (1 + 2 ^ S.pV.eval n) := by
    intro j
    simp only [Depth3MissingStringSpec.altFormula, AltFormula.size_gate, size_bottomClause,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul, mul_one]
  unfold Depth3MissingStringSpec.toCircuit
  rw [Circuit.size_comp, AltFormula.size_literalsCircuit, Circuit.size_pi]
  simp only [Formula.size_toCircuit, AltFormula.size_toFormula, hsz, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_comm]

/-- Semantic characterization of output bit `j` of `S.toCircuit n`: `∃ u ∀ v ∃ lit ∈ litList`,
the literal holds on `x`. -/
theorem Depth3MissingStringSpec.eval_toCircuit_eq_true_iff {m : ℕ → ℕ}
    (S : Depth3MissingStringSpec m) (n : ℕ) (x : BitString (m n * n)) (j : Fin n) :
    (S.toCircuit n).eval Unbounded.interpretation x j = true ↔
      ∃ u : List Bool, u.length = S.pU.eval n ∧
        ∀ v : List Bool, v.length = S.pV.eval n →
          ∃ row col s, ((row, col), s) ∈ S.litList ((n, j.val), (u, v)) ∧
            ∃ (hrow : row < m n) (hcol : col < n),
              missingStringBlock x ⟨row, hrow⟩ ⟨col, hcol⟩ = s := by
  have hev : (S.toCircuit n).eval Unbounded.interpretation x j =
      AltFormula.eval .or (S.altFormula n j) x := by
    unfold Depth3MissingStringSpec.toCircuit
    rw [Circuit.eval_comp, AltFormula.eval_literalsCircuit, Circuit.eval_pi]
    exact (Formula.eval_toCircuit Unbounded.interpretation
      (AltFormula.toFormula .or (S.altFormula n j)) (AltFormula.literals x) 0).trans
      (AltFormula.eval_toFormula .or (S.altFormula n j) x)
  rw [hev, Depth3MissingStringSpec.altFormula, AltFormula.eval_gate_or]
  have hbot : ∀ (u : BitString (S.pU.eval n)) (v : BitString (S.pV.eval n)),
      AltFormula.eval .or (S.bottomClause n j u v) x = true ↔
        ∃ row col s, ((row, col), s) ∈ S.litList ((n, j.val), (List.ofFn u, List.ofFn v)) ∧
          ∃ (hrow : row < m n) (hcol : col < n),
            missingStringBlock x ⟨row, hrow⟩ ⟨col, hcol⟩ = s := by
    intro u v
    change (S.bottomClause n j u v).any (fun l => Logic.PL.Literal.eval x l) = true ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨l, hlMem, hlEval⟩
      unfold Depth3MissingStringSpec.bottomClause at hlMem
      rw [List.mem_map] at hlMem
      obtain ⟨⟨⟨⟨row, col⟩, s⟩, hmem⟩, -, rfl⟩ := hlMem
      have hval := S.litList_valid n j.val (List.ofFn u) (List.ofFn v) row col s j.isLt
        List.length_ofFn List.length_ofFn hmem
      refine ⟨row, col, s, hmem, hval.1, hval.2, ?_⟩
      change x _ = s
      cases s <;> cases h : x _ <;> simp_all [Logic.PL.Literal.eval]
    · rintro ⟨row, col, s, hmem, hrow, hcol, hblk⟩
      refine ⟨(⟨row * n + col, by
        calc row * n + col < row * n + n := Nat.add_lt_add_left hcol _
          _ = (row + 1) * n := by rw [Nat.succ_mul]
          _ ≤ m n * n := Nat.mul_le_mul_right n hrow⟩, s), ?_, ?_⟩
      · unfold Depth3MissingStringSpec.bottomClause
        rw [List.mem_map]
        exact ⟨⟨((row, col), s), hmem⟩, List.mem_attach _ _, rfl⟩
      · have hx : x ⟨row * n + col, by
            calc row * n + col < row * n + n := Nat.add_lt_add_left hcol _
              _ = (row + 1) * n := by rw [Nat.succ_mul]
              _ ≤ m n * n := Nat.mul_le_mul_right n hrow⟩ = s := hblk
        cases s <;> simp [Logic.PL.Literal.eval, hx]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨List.ofFn u, List.length_ofFn, fun v hv => ?_⟩
    let vf : BitString (S.pV.eval n) := fun i => v[i.val]'(by omega)
    have hvf : List.ofFn vf = v := List.ext_getElem (by simp [hv]) fun i hi _ => by simp [vf]
    have hmid := (AltFormula.eval_gate_and _ x).mp hu vf
    rw [← hvf]
    exact (hbot u vf).mp hmid
  · rintro ⟨u, hu, hall⟩
    let uf : BitString (S.pU.eval n) := fun i => u[i.val]'(by omega)
    have huf : List.ofFn uf = u := List.ext_getElem (by simp [hu]) fun i hi _ => by simp [uf]
    refine ⟨uf, (AltFormula.eval_gate_and _ x).mpr fun v => (hbot uf v).mpr ?_⟩
    rw [huf]
    exact hall (List.ofFn v) List.length_ofFn

/-- `MissingString` for `m n` strings of length `n` is solved by a uniform family of
size-`2 ^ poly(n)` depth-3 `AC^0` circuits (`ECCC_4_4_2024.tex:122, 129`). -/
@[expose] def UniformDepth3MissingString (m : ℕ → ℕ) : Prop :=
  ∃ S : Depth3MissingStringSpec m,
    ∀ n, SolvesMissingString (m n) n (fun x => (S.toCircuit n).eval Unbounded.interpretation x)

/-! ### Traced `Histree` Verifier -/

/-- The length-`2 * d` prefix of row `row` in `x : BitString (2 ^ d * n)` (zero-padded if
`row ≥ 2 ^ d`). -/
@[expose] def msRowOfBits (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n)) (row : ℕ) :
    List Bool :=
  List.ofFn fun c : Fin (2 * d) =>
    if h : row < 2 ^ d then missingStringBlock x ⟨row, h⟩ ⟨c.val, by omega⟩ else false

/-- `List.ofFn` expansion of `msRowOfBits`. -/
theorem msRowOfBits_eq (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n)) (row : ℕ) :
    msRowOfBits d n hd x row =
      List.ofFn fun c : Fin (2 * d) =>
        if h : row < 2 ^ d then missingStringBlock x ⟨row, h⟩ ⟨c.val, by omega⟩ else false := rfl

/-- Length-doubling function `F_x : {0,1}^d → {0,1}^{2d}` induced by `x : BitString (2 ^ d * n)`
via little-endian row lookup `decodeNat (a.take d)`. -/
@[expose] def msRowFunc (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n)) (a : List Bool) :
    List Bool :=
  msRowOfBits d n hd x (decodeNat (a.take d))

/-- Row-lookup equation for `msRowFunc`. -/
theorem msRowFunc_eq (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n)) (a : List Bool) :
    msRowFunc d n hd x a = msRowOfBits d n hd x (decodeNat (a.take d)) := rfl

/-- `msRowOfBits` always has length `2 * d`. -/
theorem length_msRowOfBits (d n : ℕ) (hd : 2 * d ≤ n)
    (x : BitString (2 ^ d * n)) (row : ℕ) : (msRowOfBits d n hd x row).length = 2 * d :=
  List.length_ofFn

/-- `msRowFunc` always has length `2 * d`. -/
theorem length_msRowFunc (d n : ℕ) (hd : 2 * d ≤ n)
    (x : BitString (2 ^ d * n)) (a : List Bool) : (msRowFunc d n hd x a).length = 2 * d :=
  List.length_ofFn

/-- Read the `slot`-th `2 * d`-bit answer block from `answers`, zero-padded to exact length
`2 * d`. -/
private def msSlotAns (d : ℕ) (answers : List Bool) (slot : ℕ) : List Bool :=
  ((answers.drop (slot * (2 * d))) ++ List.replicate (2 * d) false).take (2 * d)

private theorem length_msSlotAns (d : ℕ) (answers : List Bool) (slot : ℕ) :
    (msSlotAns d answers slot).length = 2 * d := by
  simp only [msSlotAns, List.length_take, List.length_append, List.length_replicate]
  omega

/-- One traced GGM descent step using pre-supplied answer slots. -/
private def msGgmTraceStep (d : ℕ) (answers : List Bool) (baseSlot depth j : ℕ)
    (st : (ℕ × List Bool) × List (ℕ × List Bool)) : (ℕ × List Bool) × List (ℕ × List Bool) :=
  let t := st.1.1
  let cur := st.1.2
  let tr := st.2
  let row := decodeNat (cur.take d)
  let ans := msSlotAns d answers (baseSlot + t)
  let slice := if j.testBit (depth - 1 - t) then ans.drop d else ans.take d
  ((t + 1, (slice ++ List.replicate d false).take d), (row, ans) :: tr)

/-- Traced GGM tree evaluation from `rootVal` down `depth` levels toward index `j`, returning
the final `d`-bit label and the list of `(row, answer)` queries inspected. -/
private def msGgmTrace (d : ℕ) (answers : List Bool) (baseSlot : ℕ) (rootVal : List Bool)
    (depth j : ℕ) : List Bool × List (ℕ × List Bool) :=
  let init : (ℕ × List Bool) × List (ℕ × List Bool) :=
    ((0, (rootVal ++ List.replicate d false).take d), [])
  let res := (msGgmTraceStep d answers baseSlot depth j)^[depth] init
  (res.1.2, res.2)

private theorem msGgmTrace_valid_rows (d : ℕ) (answers : List Bool) (baseSlot : ℕ)
    (rootVal : List Bool) (depth j : ℕ) :
    ∀ p ∈ (msGgmTrace d answers baseSlot rootVal depth j).2,
      p.1 < 2 ^ d ∧ p.2.length = 2 * d := by
  have hstep : ∀ m (st : (ℕ × List Bool) × List (ℕ × List Bool)),
      (∀ p ∈ st.2, p.1 < 2 ^ d ∧ p.2.length = 2 * d) →
      ∀ p ∈ ((msGgmTraceStep d answers baseSlot depth j)^[m] st).2,
        p.1 < 2 ^ d ∧ p.2.length = 2 * d := by
    intro m
    induction m with
    | zero => intro st hst; simpa using hst
    | succ m ih =>
      intro st hst p hp
      rw [Function.iterate_succ_apply'] at hp
      dsimp only [msGgmTraceStep] at hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine ⟨?_, length_msSlotAns d answers _⟩
        have hlt :=
          decodeNat_lt_two_pow (((msGgmTraceStep d answers baseSlot depth j)^[m] st).1.2.take d)
        have hlen : (((msGgmTraceStep d answers baseSlot depth j)^[m] st).1.2.take d).length ≤ d :=
          List.length_take_le _ _
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlen)
      · exact ih st hst p hmem
  exact hstep depth _ (by simp)

private theorem msGgmTrace_agrees (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n))
    (answers : List Bool) (baseSlot : ℕ) {rootVal : List Bool} (hroot : rootVal.length = d)
    (depth j : ℕ)
    (htruth : ∀ p ∈ (msGgmTrace d answers baseSlot rootVal depth j).2,
      p.2 = msRowOfBits d n hd x p.1) :
    (msGgmTrace d answers baseSlot rootVal depth j).1 =
      ggmNodeVal d (msRowFunc d n hd x) rootVal depth j := by
  let init : (ℕ × List Bool) × List (ℕ × List Bool) :=
    ((0, (rootVal ++ List.replicate d false).take d), [])
  have hinitCur : (rootVal ++ List.replicate d false).take d = rootVal :=
    List.take_left' hroot
  have hstep : ∀ m ≤ depth,
      (∀ p ∈ ((msGgmTraceStep d answers baseSlot depth j)^[m] init).2,
        p.2 = msRowOfBits d n hd x p.1) →
      ((msGgmTraceStep d answers baseSlot depth j)^[m] init).1 =
        (m, (List.range m).foldl
          (fun acc t => ggmStep d (msRowFunc d n hd x) acc (j.testBit (depth - 1 - t)))
          rootVal) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simp [init, hinitCur]
    | succ m ih =>
      intro hm htr
      have htrPrev : ∀ p ∈ ((msGgmTraceStep d answers baseSlot depth j)^[m] init).2,
          p.2 = msRowOfBits d n hd x p.1 := by
        intro p hp
        apply htr p
        rw [Function.iterate_succ_apply']
        exact List.mem_cons_of_mem _ hp
      have hhead : msSlotAns d answers (baseSlot +
            ((msGgmTraceStep d answers baseSlot depth j)^[m] init).1.1) =
          msRowOfBits d n hd x
            (decodeNat (((msGgmTraceStep d answers baseSlot depth j)^[m] init).1.2.take d)) :=
        htr (decodeNat (((msGgmTraceStep d answers baseSlot depth j)^[m] init).1.2.take d),
          msSlotAns d answers
            (baseSlot + ((msGgmTraceStep d answers baseSlot depth j)^[m] init).1.1))
          (by rw [Function.iterate_succ_apply']; exact List.mem_cons_self)
      have hprev := ih (Nat.le_of_succ_le hm) htrPrev
      rw [Function.iterate_succ_apply']
      dsimp only [msGgmTraceStep]
      rw [hhead, hprev, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine Prod.ext rfl ?_
      rw [ggmStep_eq]
      dsimp only [msRowFunc]
      cases j.testBit (depth - 1 - m)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.take_left' (by rw [List.length_take, length_msRowOfBits]; omega)
      · simp only [↓reduceIte]
        exact List.take_left' (by rw [List.length_drop, length_msRowOfBits]; omega)
  unfold msGgmTrace
  have hres := congrArg Prod.snd (hstep depth le_rfl htruth)
  simpa [ggmNodeVal_eq_foldl] using hres

/-- Construct the exact `k * (2 * d)`-bit truthful answer block for `msGgmTrace` on
`rootVal`, `depth ≤ k`, `j`. -/
private def msGgmTruthBlock (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n))
    (k : ℕ) (rootVal : List Bool) (depth j : ℕ) : List Bool :=
  let step : List Bool × List (List Bool) → ℕ → List Bool × List (List Bool) := fun st t =>
    let ans := msRowFunc d n hd x st.1
    let nxt := if j.testBit (depth - 1 - t) then ans.drop d else ans.take d
    (nxt, st.2 ++ [ans])
  let blocks := ((List.range depth).foldl step ((rootVal ++ List.replicate d false).take d, [])).2
  let flat := blocks.flatten
  (flat ++ List.replicate (k * (2 * d)) false).take (k * (2 * d))

private theorem length_msGgmTruthBlock (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n))
    (k : ℕ) (rootVal : List Bool) (depth j : ℕ) :
    (msGgmTruthBlock d n hd x k rootVal depth j).length = k * (2 * d) := by
  simp only [msGgmTruthBlock, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem msGgmTrace_truthful_of_block (d n : ℕ) (hd : 2 * d ≤ n)
    (x : BitString (2 ^ d * n)) (k : ℕ) (answers : List Bool) (baseSlot : ℕ)
    (rootVal : List Bool) (depth j : ℕ) (hdk : depth ≤ k)
    (hmatch : ∀ t < depth,
      msSlotAns d answers (baseSlot + t) =
        msSlotAns d (msGgmTruthBlock d n hd x k rootVal depth j) t) :
    ∀ p ∈ (msGgmTrace d answers baseSlot rootVal depth j).2,
      p.2 = msRowOfBits d n hd x p.1 := by
  let stepT : List Bool × List (List Bool) → ℕ → List Bool × List (List Bool) := fun st t =>
    let ans := msRowFunc d n hd x st.1
    let nxt := if j.testBit (depth - 1 - t) then ans.drop d else ans.take d
    (nxt, st.2 ++ [ans])
  let initCur := (rootVal ++ List.replicate d false).take d
  have hfold_props : ∀ m,
      let r := (List.range m).foldl stepT (initCur, [])
      r.2.length = m ∧ (∀ b ∈ r.2, b.length = 2 * d) ∧
      ∀ t < m,
        r.2.getD t [] = msRowFunc d n hd x ((List.range t).foldl stepT (initCur, [])).1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hlen, hblen, hget⟩ := ih
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_, fun t ht => ?_⟩
      · change ((List.foldl stepT (initCur, []) (List.range m)).2 ++ [_]).length = m + 1
        simp [hlen]
      · intro b hb
        change b ∈ (List.foldl stepT (initCur, []) (List.range m)).2 ++ [_] at hb
        rcases List.mem_append.mp hb with hb1 | hb2
        · exact hblen b hb1
        · simp only [List.mem_singleton] at hb2; subst hb2; exact length_msRowFunc d n hd x _
      · change ((List.foldl stepT (initCur, []) (List.range m)).2 ++
          [msRowFunc d n hd x (List.foldl stepT (initCur, []) (List.range m)).1]).getD t [] = _
        by_cases htm : t < m
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hget t htm
        · have htEq : t = m := by omega
          subst htEq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
            Nat.sub_self]
          simp
  have hslotTruth : ∀ t < depth,
      msSlotAns d (msGgmTruthBlock d n hd x k rootVal depth j) t =
        msRowFunc d n hd x ((List.range t).foldl stepT (initCur, [])).1 := by
    intro t ht
    obtain ⟨hlen, hblen, hget⟩ := hfold_props depth
    set bs := ((List.range depth).foldl stepT (initCur, [])).2
    have hflatLen : bs.flatten.length = depth * (2 * d) := by
      rw [List.length_flatten]
      have hmap : bs.map List.length = List.replicate depth (2 * d) :=
        List.ext_getElem (by simp [hlen]) fun i hi _ => by
          simp only [List.getElem_map, List.getElem_replicate]
          exact hblen _ (List.getElem_mem (by simpa using hi))
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have htakeFlat : (bs.flatten.drop (t * (2 * d))).take (2 * d) = bs.getD t [] := by
      have hlt' : t < bs.length := by omega
      have hgetE : bs.getD t [] = bs[t]'hlt' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      rw [hgetE]
      have htakeDrop : ∀ (L : List (List Bool)) (i : ℕ) (hi : i < L.length),
          (∀ b ∈ L, b.length = 2 * d) →
          (L.flatten.drop (i * (2 * d))).take (2 * d) = L[i]'hi := by
        intro L
        induction L with
        | nil => intro i hi; simp at hi
        | cons a as ihL =>
          intro i hi hL
          have ha : a.length = 2 * d := hL a List.mem_cons_self
          have has : ∀ b ∈ as, b.length = 2 * d := fun b hb => hL b (List.mem_cons_of_mem a hb)
          cases i with
          | zero =>
            simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
            exact List.take_left' ha
          | succ i' =>
            rw [show (i' + 1) * (2 * d) = 2 * d + i' * (2 * d) by ring,
              List.flatten_cons, List.getElem_cons_succ, ← List.drop_drop, List.drop_left' ha]
            exact ihL i' (by simpa using hi) has
      exact htakeDrop bs t hlt' hblen
    have hblk : msSlotAns d (msGgmTruthBlock d n hd x k rootVal depth j) t =
        (bs.flatten.drop (t * (2 * d))).take (2 * d) := by
      unfold msSlotAns msGgmTruthBlock
      dsimp only
      have hsub1 : (t + 1) * (2 * d) ≤ depth * (2 * d) := Nat.mul_le_mul_right _ (by omega)
      have hsub2 : depth * (2 * d) ≤ k * (2 * d) := Nat.mul_le_mul_right _ hdk
      rw [Nat.add_mul, Nat.one_mul] at hsub1
      have hpre : ((bs.flatten ++ List.replicate (k * (2 * d)) false).take (k * (2 * d))) =
          bs.flatten ++ List.replicate (k * (2 * d) - depth * (2 * d)) false := by
        rw [List.take_append, List.take_of_length_le (by omega), hflatLen, List.take_replicate,
          Nat.min_eq_left (by omega)]
      rw [hpre, List.drop_append_of_le_length (by omega), List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_drop, hflatLen]; omega)]
    rw [hblk, htakeFlat]
    exact hget t ht
  have hinv : ∀ m ≤ depth,
      let st := (msGgmTraceStep d answers baseSlot depth j)^[m] ((0, initCur), [])
      st.1.1 = m ∧
      st.1.2 = ((List.range m).foldl stepT (initCur, [])).1 ∧
      ∀ p ∈ st.2, p.2 = msRowOfBits d n hd x p.1 := by
    intro m
    induction m with
    | zero => intro _; simp [initCur]
    | succ m ih =>
      intro hm
      obtain ⟨ht, hcur, htr⟩ := ih (Nat.le_of_succ_le hm)
      rw [Function.iterate_succ_apply']
      dsimp only [msGgmTraceStep]
      rw [ht, hcur, hmatch m hm, hslotTruth m hm]
      have hmsRow : msRowFunc d n hd x ((List.range m).foldl stepT (initCur, [])).1 =
          msRowOfBits d n hd x
            (decodeNat (((List.range m).foldl stepT (initCur, [])).1.take d)) := rfl
      refine ⟨rfl, ?_, fun p hp => ?_⟩
      · simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [stepT]
        cases j.testBit (depth - 1 - m)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.take_left' (by rw [List.length_take, length_msRowFunc]; omega)
        · simp only [↓reduceIte]
          exact List.take_left' (by rw [List.length_drop, length_msRowFunc]; omega)
      · rcases List.mem_cons.mp hp with rfl | hmem
        · exact hmsRow
        · exact htr p hmem
  exact (hinv depth le_rfl).2.2

/-- Named input encoding for `msGgmTrace` to prevent deep `encPair` expansion during unification. -/
private def encMsGgmIn : (((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ))) ↪ List Bool :=
  encPair (encPair (encPair encUnary encBits) encUnary) (encPair encBits (encPair encUnary encNat))

/-- Named state encoding for `msGgmTrace`. -/
private def encMsGgmSt : ((ℕ × List Bool) × List (ℕ × List Bool)) ↪ List Bool :=
  encPair (encPair encUnary encBits) (encList (encPair encNat encBits))

/-- Polynomial-time computability of one `msGgmTraceStep`. -/
private theorem computableInPolyTime_msGgmTraceStep :
    ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ))) ×
          ((ℕ × List Bool) × List (ℕ × List Bool)) =>
        msGgmTraceStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair encMsGgmIn encMsGgmSt) encMsGgmSt := by
  have ha : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ))) ×
          ((ℕ × List Bool) × List (ℕ × List Bool)) => q.1)
      (encPair encMsGgmIn encMsGgmSt)
      (encPair (encPair (encPair encUnary encBits) encUnary)
        (encPair encBits (encPair encUnary encNat))) :=
    ComputableInPolyTime.fst encMsGgmIn encMsGgmSt
  have hst : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ))) ×
          ((ℕ × List Bool) × List (ℕ × List Bool)) => q.2)
      (encPair encMsGgmIn encMsGgmSt)
      (encPair (encPair encUnary encBits) (encList (encPair encNat encBits))) :=
    ComputableInPolyTime.snd encMsGgmIn encMsGgmSt
  have hd' := ha.fst'.fst'.fst'
  have hans' := ha.fst'.fst'.snd'
  have hbase' := ha.fst'.snd'
  have hdep' := ha.snd'.snd'.fst'
  have hj' := ha.snd'.snd'.snd'
  have ht' := hst.fst'.fst'
  have hcur' := hst.fst'.snd'
  have htr' := hst.snd'
  have h2d := ComputableInPolyTime.unary_mul' (.const 2) hd'
  have hslot := ComputableInPolyTime.unary_add' hbase' ht'
  have hoff := ComputableInPolyTime.unary_mul' hslot h2d
  have hrow := computableInPolyTime_decodeNat.comp
    (ComputableInPolyTime.bitsTakeWithInput hcur' hd')
  have hslotAns := ComputableInPolyTime.bitsTakeWithInput
    ((ComputableInPolyTime.bitsDropWithInput hans' hoff).bitsAppend
      ((ComputableInPolyTime.bitsReplicate false).comp h2d)) h2d
  have hbit := computableInPolyTime_testBit.comp
    (hj'.prod (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hdep' (.const 1)) ht'))
  have hslice := ComputableInPolyTime.ite' hbit
    (ComputableInPolyTime.bitsDropWithInput hslotAns hd')
    (ComputableInPolyTime.bitsTakeWithInput hslotAns hd')
  have hnxtCur := ComputableInPolyTime.bitsTakeWithInput
    (hslice.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hd')) hd'
  have hnxtT := ComputableInPolyTime.unary_add' ht' (.const 1)
  have hnxtTr := ComputableInPolyTime.cons' (hrow.prod hslotAns) htr'
  have hraw := (hnxtT.prod hnxtCur).prod hnxtTr
  have heq : (fun q : (((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ))) ×
        ((ℕ × List Bool) × List (ℕ × List Bool)) =>
      ((q.2.1.1 + 1,
        (((if q.1.2.2.2.testBit (q.1.2.2.1 - 1 - q.2.1.1) then
            ((q.1.1.1.2.drop ((q.1.1.2 + q.2.1.1) * (2 * q.1.1.1.1)) ++
              List.replicate (2 * q.1.1.1.1) false).take (2 * q.1.1.1.1)).drop q.1.1.1.1
          else
            ((q.1.1.1.2.drop ((q.1.1.2 + q.2.1.1) * (2 * q.1.1.1.1)) ++
              List.replicate (2 * q.1.1.1.1) false).take (2 * q.1.1.1.1)).take q.1.1.1.1) ++
          List.replicate q.1.1.1.1 false).take q.1.1.1.1)),
       (decodeNat (q.2.1.2.take q.1.1.1.1),
         (q.1.1.1.2.drop ((q.1.1.2 + q.2.1.1) * (2 * q.1.1.1.1)) ++
           List.replicate (2 * q.1.1.1.1) false).take (2 * q.1.1.1.1)) :: q.2.2)) =
      (fun q => msGgmTraceStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.2.1 q.1.2.2.2 q.2) :=
    funext fun _ => rfl
  exact heq ▸ hraw

private theorem msGgmTraceStep_encLen_le
    (p : ((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)))
    (st : (ℕ × List Bool) × List (ℕ × List Bool)) :
    (encMsGgmSt (msGgmTraceStep p.1.1.1 p.1.1.2 p.1.2 p.2.2.1 p.2.2.2 st)).length ≤
      (encMsGgmSt st).length + (16 * p.1.1.1 + 32) := by
  dsimp only [encMsGgmSt, msGgmTraceStep]
  rw [length_encPair, length_encPair, length_encPair, length_encPair,
    length_encList, List.map_cons, List.sum_cons, ← length_encList, length_encPair]
  dsimp only
  have hrowLen : (encNat (decodeNat (st.1.2.take p.1.1.1))).length ≤ p.1.1.1 := by
    have hlt : decodeNat (st.1.2.take p.1.1.1) < 2 ^ p.1.1.1 :=
      lt_of_lt_of_le (decodeNat_lt_two_pow _)
        (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
    have hsz : (decodeNat (st.1.2.take p.1.1.1)).size ≤ p.1.1.1 := Nat.size_le.mpr hlt
    change (decodeNat (st.1.2.take p.1.1.1)).bits.length ≤ p.1.1.1
    rw [Nat.size_eq_bits_len]
    exact hsz
  have hansLen : (encBits (msSlotAns p.1.1.1 p.1.1.2 (p.1.2 + st.1.1))).length =
      2 * p.1.1.1 := length_msSlotAns _ _ _
  have hcurLen : (encBits (((if p.2.2.2.testBit (p.2.2.1 - 1 - st.1.1) then
        (msSlotAns p.1.1.1 p.1.1.2 (p.1.2 + st.1.1)).drop p.1.1.1
      else (msSlotAns p.1.1.1 p.1.1.2 (p.1.2 + st.1.1)).take p.1.1.1) ++
      List.replicate p.1.1.1 false).take p.1.1.1)).length ≤ p.1.1.1 := by simp [encBits]
  have htLen : (encUnary (st.1.1 + 1)).length = (encUnary st.1.1).length + 1 := by
    change (List.replicate (st.1.1 + 1) true).length = (List.replicate st.1.1 true).length + 1
    simp
  omega

/-- Polynomial-time computability of `msGgmTrace`. -/
private theorem computableInPolyTime_msGgmTrace :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) =>
        msGgmTrace p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      encMsGgmIn
      (encPair encBits (encList (encPair encNat encBits))) := by
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.1.1) encMsGgmIn encUnary :=
    (ComputableInPolyTime.fst _ _).fst'.fst'
  have hroot : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.2.1) encMsGgmIn encBits :=
    (ComputableInPolyTime.snd _ _).fst'
  have hdep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.2.2.1) encMsGgmIn encUnary :=
    (ComputableInPolyTime.snd _ _).snd'.fst'
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) =>
        ((0, (p.2.1 ++ List.replicate p.1.1.1 false).take p.1.1.1),
          ([] : List (ℕ × List Bool)))) encMsGgmIn encMsGgmSt :=
    ((ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.bitsTakeWithInput
        (hroot.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hd)) hd)).prod
      (ComputableInPolyTime.const [])
  have hgrowth : PolyBounded (fun p => (encMsGgmIn p).length) (fun p => 16 * p.1.1.1 + 32) := by
    have hhd := hd.polyBounded_length
    have hle : ∀ p : ((ℕ × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)),
        16 * p.1.1.1 + 32 ≤ 16 * (encUnary p.1.1.1).length + 32 := fun p => by
      change 16 * p.1.1.1 + 32 ≤ 16 * (List.replicate p.1.1.1 true).length + 32
      rw [List.length_replicate]
    exact (((PolyBounded.const 16).mul hhd).add (.const 32)).mono hle
  have hiter := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (encIn := encMsGgmIn) (encState := encMsGgmSt)
    (step := fun p st => msGgmTraceStep p.1.1.1 p.1.1.2 p.1.2 p.2.2.1 p.2.2.2 st)
    hdep hinit computableInPolyTime_msGgmTraceStep ⟨hgrowth, msGgmTraceStep_encLen_le⟩
  have hproj : ComputableInPolyTime
      (fun st : (ℕ × List Bool) × List (ℕ × List Bool) => (st.1.2, st.2))
      encMsGgmSt (encPair encBits (encList (encPair encNat encBits))) :=
    ((ComputableInPolyTime.fst (encPair encUnary encBits)
        (encList (encPair encNat encBits))).snd').prod
      (ComputableInPolyTime.snd (encPair encUnary encBits) (encList (encPair encNat encBits)))
  exact hproj.comp hiter

/-- Traced `evalDesc` using answer slots `[baseSlot, baseSlot + k)`. -/
private def msEvalDescTrace (d k : ℕ) (answers : List Bool) (baseSlot : ℕ)
    (bs : List Bool) (u : ℕ × ℕ) : Option (List Bool) × List (ℕ × List Bool) :=
  if !isValidDescBits d k bs then (none, [])
  else
    let uStar := descTermVertex k bs
    if !postOrderLt u uStar then (none, [])
    else
      let l := lcaLevel u uStar
      let rootVal :=
        if l == uStar.1 then
          if u.2.testBit (u.1 - 1 - uStar.1) then descRightChild d k bs
          else descLeftChild d k bs
        else descSlot d k bs l
      let depth := min (if l == uStar.1 then u.1 - (uStar.1 + 1) else u.1 - (l + 1)) k
      let res := msGgmTrace d answers baseSlot rootVal depth u.2
      (some res.1, res.2)

private theorem msEvalDescTrace_valid_rows (d k : ℕ) (answers : List Bool) (baseSlot : ℕ)
    (bs : List Bool) (u : ℕ × ℕ) :
    ∀ p ∈ (msEvalDescTrace d k answers baseSlot bs u).2, p.1 < 2 ^ d ∧ p.2.length = 2 * d := by
  unfold msEvalDescTrace
  dsimp only
  cases hv : isValidDescBits d k bs with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hlt : postOrderLt u (descTermVertex k bs) with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact msGgmTrace_valid_rows d answers baseSlot _ _ _

private theorem msEvalDescTrace_agrees (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n))
    (k : ℕ) (answers : List Bool) (baseSlot : ℕ) (bs : List Bool) {u : ℕ × ℕ}
    (hu : IsTreeVertex k u)
    (htruth : ∀ p ∈ (msEvalDescTrace d k answers baseSlot bs u).2,
      p.2 = msRowOfBits d n hd x p.1) :
    (msEvalDescTrace d k answers baseSlot bs u).1 =
      evalDesc d k (msRowFunc d n hd x) bs u := by
  unfold msEvalDescTrace at htruth ⊢
  rw [evalDesc_eq]
  dsimp only at htruth ⊢
  cases hv : isValidDescBits d k bs with
  | false => rfl
  | true =>
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htruth ⊢
    cases hlt : postOrderLt u (descTermVertex k bs) with
    | false => rfl
    | true =>
      simp only [hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htruth ⊢
      obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hv
      obtain ⟨hlLe, _, _⟩ := lcaLevel_spec hu huStarV
      have hmin : min (if lcaLevel u (descTermVertex k bs) == (descTermVertex k bs).1 then
            u.1 - ((descTermVertex k bs).1 + 1)
          else u.1 - (lcaLevel u (descTermVertex k bs) + 1)) k =
          if lcaLevel u (descTermVertex k bs) == (descTermVertex k bs).1 then
            u.1 - ((descTermVertex k bs).1 + 1)
          else u.1 - (lcaLevel u (descTermVertex k bs) + 1) := by
        apply Nat.min_eq_left
        split <;> exact Nat.sub_le_of_le_add (by have := hu.1; omega)
      by_cases hlEq : lcaLevel u (descTermVertex k bs) = (descTermVertex k bs).1
      · simp only [hlEq, beq_self_eq_true, ↓reduceIte] at htruth hmin ⊢
        rw [hmin] at htruth ⊢
        congr 1
        apply msGgmTrace_agrees d n hd x answers baseSlot _ _ _ htruth
        split
        · exact length_descRightChild_of_valid hv
        · exact length_descLeftChild_of_valid hv
      · have hbeq : (lcaLevel u (descTermVertex k bs) == (descTermVertex k bs).1) = false :=
          beq_false_of_ne hlEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at htruth hmin ⊢
        rw [hmin] at htruth ⊢
        congr 1
        have hlk : lcaLevel u (descTermVertex k bs) < k := lt_of_le_of_lt hlLe (by omega)
        exact msGgmTrace_agrees d n hd x answers baseSlot (length_descSlot_of_valid hv hlk) _ _
          htruth

/-- Truthful `k * (2 * d)`-bit answer block for `msEvalDescTrace`. -/
private def msEvalDescTruthBlock (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n))
    (k : ℕ) (bs : List Bool) (u : ℕ × ℕ) : List Bool :=
  if !isValidDescBits d k bs then List.replicate (k * (2 * d)) false
  else
    let uStar := descTermVertex k bs
    if !postOrderLt u uStar then List.replicate (k * (2 * d)) false
    else
      let l := lcaLevel u uStar
      let rootVal :=
        if l == uStar.1 then
          if u.2.testBit (u.1 - 1 - uStar.1) then descRightChild d k bs
          else descLeftChild d k bs
        else descSlot d k bs l
      let depth := min (if l == uStar.1 then u.1 - (uStar.1 + 1) else u.1 - (l + 1)) k
      msGgmTruthBlock d n hd x k rootVal depth u.2

private theorem length_msEvalDescTruthBlock (d n : ℕ) (hd : 2 * d ≤ n)
    (x : BitString (2 ^ d * n)) (k : ℕ) (bs : List Bool) (u : ℕ × ℕ) :
    (msEvalDescTruthBlock d n hd x k bs u).length = k * (2 * d) := by
  unfold msEvalDescTruthBlock
  dsimp only
  cases hv : isValidDescBits d k bs with
  | false => exact List.length_replicate
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hlt : postOrderLt u (descTermVertex k bs) with
    | false => exact List.length_replicate
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact length_msGgmTruthBlock d n hd x k _ _ _

private theorem msEvalDescTrace_truthful_of_block (d n : ℕ) (hd : 2 * d ≤ n)
    (x : BitString (2 ^ d * n)) (k : ℕ) (answers : List Bool) (baseSlot : ℕ)
    (bs : List Bool) (u : ℕ × ℕ)
    (hmatch : ∀ t < k,
      msSlotAns d answers (baseSlot + t) =
        msSlotAns d (msEvalDescTruthBlock d n hd x k bs u) t) :
    ∀ p ∈ (msEvalDescTrace d k answers baseSlot bs u).2,
      p.2 = msRowOfBits d n hd x p.1 := by
  unfold msEvalDescTrace
  dsimp only
  cases hv : isValidDescBits d k bs with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hlt : postOrderLt u (descTermVertex k bs) with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply msGgmTrace_truthful_of_block d n hd x k answers baseSlot _ _ _ (Nat.min_le_right _ _)
      intro t ht
      have htk : t < k := lt_of_lt_of_le ht (Nat.min_le_right _ _)
      have hm := hmatch t htk
      unfold msEvalDescTruthBlock at hm
      simpa only [hv, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hm

/-- Polynomial-time computability of `msEvalDescTrace`. -/
private theorem computableInPolyTime_msEvalDescTrace :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) =>
        msEvalDescTrace p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encBits) encUnary)
        (encPair encBits (encPair encUnary encNat)))
      (encPair (encOption encBits) (encList (encPair encNat encBits))) := by
  let encP := encPair (encPair (encPair (encPair encUnary encUnary) encBits) encUnary)
    (encPair encBits (encPair encUnary encNat))
  have hd : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.1.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).fst'.fst'.fst'
  have hk : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.1.1.2) encP encUnary :=
    (ComputableInPolyTime.fst _ _).fst'.fst'.snd'
  have hans : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.1.2) encP encBits :=
    (ComputableInPolyTime.fst _ _).fst'.snd'
  have hbase : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.2) encP encUnary :=
    (ComputableInPolyTime.fst _ _).snd'
  have hbs : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.2.1) encP encBits :=
    (ComputableInPolyTime.snd _ _).fst'
  have hu : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × (ℕ × ℕ)) => p.2.2)
      encP (encPair encUnary encNat) :=
    (ComputableInPolyTime.snd _ _).snd'
  have huStar := computableInPolyTime_descTermVertex.comp (hk.prod hbs)
  have hl := computableInPolyTime_lcaLevel.comp (hu.prod huStar)
  have hlEq := ComputableInPolyTime.unary_beq hl huStar.fst'
  have hbit := computableInPolyTime_testBit.comp
    (hu.snd'.prod (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hu.fst' (.const 1)) huStar.fst'))
  have hchild := ComputableInPolyTime.ite' hbit
    (computableInPolyTime_descRightChild.comp ((hd.prod hk).prod hbs))
    (computableInPolyTime_descLeftChild.comp ((hd.prod hk).prod hbs))
  have hslot := computableInPolyTime_descSlot.comp (((hd.prod hk).prod hbs).prod hl)
  have hrootVal := ComputableInPolyTime.ite' hlEq hchild hslot
  have hrawDep := ComputableInPolyTime.ite' hlEq
    (ComputableInPolyTime.unary_sub' hu.fst'
      (ComputableInPolyTime.unary_add' huStar.fst' (.const 1)))
    (ComputableInPolyTime.unary_sub' hu.fst'
      (ComputableInPolyTime.unary_add' hl (.const 1)))
  have hdep := ComputableInPolyTime.unary_min.comp (hrawDep.prod hk)
  have hggm := computableInPolyTime_msGgmTrace.comp
    (((hd.prod hans).prod hbase).prod (hrootVal.prod (hdep.prod hu.snd')))
  have hvalid := computableInPolyTime_isValidDescBits.comp ((hd.prod hk).prod hbs)
  have hlt := computableInPolyTime_postOrderLt.comp (hu.prod huStar)
  have hsome := ((ComputableInPolyTime.optionSome encBits).comp hggm.fst').prod hggm.snd'
  have hinner := ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hlt)
    (.const (none, [])) hsome
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hvalid)
    (.const (none, [])) hinner

/-- Traced `verifyHistory` on `allStringsLeaf`, using `3 * k + 2` disjoint `2 * d`-bit answer
slots from `answers`. -/
def msVerifyTrace (d k : ℕ) (answers bs w : List Bool) :
    Bool × List (ℕ × List Bool) :=
  if !isValidDescBits d k bs then (false, [])
  else
    let uStar := descTermVertex k bs
    let i := boundedBinaryValue k (w.take k).reverse
    let j := decodeNat ((w.drop k).take k)
    let xw := ((w.drop (2 * k)) ++ List.replicate d false).take d
    let rx := decodeNat (xw.take d)
    let cx := msSlotAns d answers 0
    let tr0 := [(rx, cx)]
    if cx == descOutput d k bs then (false, tr0)
    else if !isTreeVertexBool k (i, j) then (true, tr0)
    else if !postOrderLt (i, j) uStar then (true, tr0)
    else
      let r1 := msEvalDescTrace d k answers 1 bs (i, j)
      if i == k then
        (r1.1 == some (allStringsLeaf d j), tr0 ++ r1.2)
      else
        let r2 := msEvalDescTrace d k answers (k + 1) bs (leftChild (i, j))
        let r3 := msEvalDescTrace d k answers (2 * k + 1) bs (rightChild (i, j))
        let v := r1.1.getD []
        let rv := decodeNat (v.take d)
        let cv := msSlotAns d answers (3 * k + 1)
        let vL := r2.1.getD []
        let vR := r3.1.getD []
        let ok := (cv == vL ++ vR) && (!wordLt xw v || (cx != vL ++ vR))
        (ok, tr0 ++ r1.2 ++ r2.2 ++ r3.2 ++ [(rv, cv)])

/-- Every traced query `(row, ans)` emitted by `msVerifyTrace` has `row < 2 ^ d` and
`ans.length = 2 * d`. -/
theorem msVerifyTrace_valid_rows (d k : ℕ) (answers bs w : List Bool) :
    ∀ p ∈ (msVerifyTrace d k answers bs w).2, p.1 < 2 ^ d ∧ p.2.length = 2 * d := by
  have hdecLt : ∀ l : List Bool, decodeNat (l.take d) < 2 ^ d := fun l =>
    lt_of_lt_of_le (decodeNat_lt_two_pow _)
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  unfold msVerifyTrace
  dsimp only
  split_ifs
  · simp
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hdecLt _, length_msSlotAns d answers 0⟩
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hdecLt _, length_msSlotAns d answers 0⟩
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hdecLt _, length_msSlotAns d answers 0⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp0 | hp1
    · simp only [List.mem_singleton] at hp0; subst hp0
      exact ⟨hdecLt _, length_msSlotAns d answers 0⟩
    · exact msEvalDescTrace_valid_rows d k answers 1 bs _ p hp1
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (((rfl | hp1) | hp2) | hp3) | rfl
    · exact ⟨hdecLt _, length_msSlotAns d answers 0⟩
    · exact msEvalDescTrace_valid_rows d k answers 1 bs _ p hp1
    · exact msEvalDescTrace_valid_rows d k answers (k + 1) bs _ p hp2
    · exact msEvalDescTrace_valid_rows d k answers (2 * k + 1) bs _ p hp3
    · exact ⟨hdecLt _, length_msSlotAns d answers (3 * k + 1)⟩

/-- Whenever all traced `(row, ans)` pairs match `msRowOfBits`, `msVerifyTrace` agrees with
`verifyHistory`. -/
theorem msVerifyTrace_agrees (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n))
    (k : ℕ) (answers bs w : List Bool)
    (htruth : ∀ p ∈ (msVerifyTrace d k answers bs w).2, p.2 = msRowOfBits d n hd x p.1) :
    (msVerifyTrace d k answers bs w).1 =
      verifyHistory d k (msRowFunc d n hd x) (allStringsLeaf d) bs w := by
  unfold msVerifyTrace at htruth ⊢
  rw [verifyHistory_eq]
  dsimp only at htruth ⊢
  cases hv : isValidDescBits d k bs with
  | false => rfl
  | true =>
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htruth ⊢
    set uStar := descTermVertex k bs
    set i := boundedBinaryValue k (w.take k).reverse
    set j := decodeNat ((w.drop k).take k)
    set xw := ((w.drop (2 * k)) ++ List.replicate d false).take d
    have hcx0 : msSlotAns d answers 0 = msRowFunc d n hd x xw := by
      have hmem0 : (decodeNat (xw.take d), msSlotAns d answers 0) ∈
          (if msSlotAns d answers 0 == descOutput d k bs then
            (false, [(decodeNat (xw.take d), msSlotAns d answers 0)])
          else if !isTreeVertexBool k (i, j) then
            (true, [(decodeNat (xw.take d), msSlotAns d answers 0)])
          else if !postOrderLt (i, j) uStar then
            (true, [(decodeNat (xw.take d), msSlotAns d answers 0)])
          else if i == k then
            ((msEvalDescTrace d k answers 1 bs (i, j)).1 == some (allStringsLeaf d j),
              [(decodeNat (xw.take d), msSlotAns d answers 0)] ++
                (msEvalDescTrace d k answers 1 bs (i, j)).2)
          else
            ((msSlotAns d answers (3 * k + 1) ==
                (msEvalDescTrace d k answers (k + 1) bs (leftChild (i, j))).1.getD [] ++
                  (msEvalDescTrace d k answers (2 * k + 1) bs (rightChild (i, j))).1.getD []) &&
              (!wordLt xw ((msEvalDescTrace d k answers 1 bs (i, j)).1.getD []) ||
                (msSlotAns d answers 0 !=
                  (msEvalDescTrace d k answers (k + 1) bs (leftChild (i, j))).1.getD [] ++
                    (msEvalDescTrace d k answers (2 * k + 1) bs (rightChild (i, j))).1.getD [])),
              [(decodeNat (xw.take d), msSlotAns d answers 0)] ++
                (msEvalDescTrace d k answers 1 bs (i, j)).2 ++
                (msEvalDescTrace d k answers (k + 1) bs (leftChild (i, j))).2 ++
                (msEvalDescTrace d k answers (2 * k + 1) bs (rightChild (i, j))).2 ++
                [(decodeNat (((msEvalDescTrace d k answers 1 bs (i, j)).1.getD []).take d),
                  msSlotAns d answers (3 * k + 1))])).2 := by
        split_ifs <;> simp
      exact htruth (decodeNat (xw.take d), msSlotAns d answers 0) hmem0
    rw [hcx0] at htruth ⊢
    cases hEqOut : (msRowFunc d n hd x xw == descOutput d k bs) with
    | true => rfl
    | false =>
      simp only [hEqOut, Bool.false_eq_true, ↓reduceIte] at htruth ⊢
      cases hV : isTreeVertexBool k (i, j) with
      | false => rfl
      | true =>
        have hu : IsTreeVertex k (i, j) := (isTreeVertexBool_eq_true_iff k _).mp hV
        simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htruth ⊢
        cases hlt : postOrderLt (i, j) uStar with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          rw [evalDesc_eq]
          simp [hv, hlt, uStar]
        | true =>
          simp only [hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htruth ⊢
          by_cases hleaf : i = k
          · simp only [hleaf, beq_self_eq_true, ↓reduceIte] at htruth ⊢
            have htr1 : ∀ p ∈ (msEvalDescTrace d k answers 1 bs (k, j)).2,
                p.2 = msRowOfBits d n hd x p.1 := fun p hp =>
              htruth p (List.mem_append_right _ hp)
            have hu' : IsTreeVertex k (k, j) := hleaf ▸ hu
            rw [msEvalDescTrace_agrees d n hd x k answers 1 bs hu' htr1]
          · have hne : (i == k) = false := beq_false_of_ne hleaf
            have hi : i < k := lt_of_le_of_ne hu.1 hleaf
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at htruth ⊢
            have htr1 : ∀ p ∈ (msEvalDescTrace d k answers 1 bs (i, j)).2,
                p.2 = msRowOfBits d n hd x p.1 := fun p hp =>
              htruth p (by simp [hp])
            have htr2 : ∀ p ∈ (msEvalDescTrace d k answers (k + 1) bs (leftChild (i, j))).2,
                p.2 = msRowOfBits d n hd x p.1 := fun p hp =>
              htruth p (by simp [hp])
            have htr3 : ∀ p ∈ (msEvalDescTrace d k answers (2 * k + 1) bs (rightChild (i, j))).2,
                p.2 = msRowOfBits d n hd x p.1 := fun p hp =>
              htruth p (by simp [hp])
            have hcv : msSlotAns d answers (3 * k + 1) =
                msRowFunc d n hd x ((msEvalDescTrace d k answers 1 bs (i, j)).1.getD []) :=
              htruth (decodeNat (((msEvalDescTrace d k answers 1 bs (i, j)).1.getD []).take d),
                msSlotAns d answers (3 * k + 1)) (by simp)
            rw [hcv,
              msEvalDescTrace_agrees d n hd x k answers 1 bs hu htr1,
              msEvalDescTrace_agrees d n hd x k answers (k + 1) bs (isTreeVertex_leftChild hu hi)
                htr2,
              msEvalDescTrace_agrees d n hd x k answers (2 * k + 1) bs
                (isTreeVertex_rightChild hu hi) htr3]

private theorem msSlotAns_append_left (d : ℕ) (a b : List Bool) (s₁ slot : ℕ)
    (ha : a.length = s₁ * (2 * d)) (hlt : slot < s₁) :
    msSlotAns d (a ++ b) slot = msSlotAns d a slot := by
  unfold msSlotAns
  have h1 : slot * (2 * d) ≤ a.length := by rw [ha]; exact Nat.mul_le_mul_right _ hlt.le
  have h2 : 2 * d ≤ (a.drop (slot * (2 * d))).length := by
    rw [List.length_drop, ha]
    have : (slot + 1) * (2 * d) ≤ s₁ * (2 * d) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rw [List.drop_append_of_le_length h1, List.append_assoc,
    List.take_append_of_le_length h2, List.take_append_of_le_length h2]

private theorem msSlotAns_append_right (d : ℕ) (a b : List Bool) (s₁ slot : ℕ)
    (ha : a.length = s₁ * (2 * d)) :
    msSlotAns d (a ++ b) (s₁ + slot) = msSlotAns d b slot := by
  unfold msSlotAns
  rw [Nat.add_mul, ← List.drop_drop, List.drop_left' ha]

/-- Existence of a truthful `(3 * k + 2) * (2 * d)`-bit answer vector for `msVerifyTrace`. -/
theorem exists_truthful_answers (d n : ℕ) (hd : 2 * d ≤ n) (x : BitString (2 ^ d * n))
    (k : ℕ) (bs w : List Bool) :
    ∃ answers : List Bool,
      answers.length = (3 * k + 2) * (2 * d) ∧
      ∀ p ∈ (msVerifyTrace d k answers bs w).2, p.2 = msRowOfBits d n hd x p.1 := by
  let i := boundedBinaryValue k (w.take k).reverse
  let j := decodeNat ((w.drop k).take k)
  let xw := ((w.drop (2 * k)) ++ List.replicate d false).take d
  let b0 := msRowFunc d n hd x xw
  let b1 := msEvalDescTruthBlock d n hd x k bs (i, j)
  let b2 := msEvalDescTruthBlock d n hd x k bs (leftChild (i, j))
  let b3 := msEvalDescTruthBlock d n hd x k bs (rightChild (i, j))
  let v := (evalDesc d k (msRowFunc d n hd x) bs (i, j)).getD []
  let b4 := msRowFunc d n hd x v
  let answers := b0 ++ (b1 ++ (b2 ++ (b3 ++ b4)))
  have hb0 : b0.length = 1 * (2 * d) := by simp [b0, length_msRowFunc]
  have hb1 : b1.length = k * (2 * d) := length_msEvalDescTruthBlock d n hd x k bs (i, j)
  have hb2 : b2.length = k * (2 * d) := length_msEvalDescTruthBlock d n hd x k bs (leftChild (i, j))
  have hb3 : b3.length = k * (2 * d) :=
    length_msEvalDescTruthBlock d n hd x k bs (rightChild (i, j))
  have hb4 : b4.length = 1 * (2 * d) := by simp [b4, length_msRowFunc]
  have hlen : answers.length = (3 * k + 2) * (2 * d) := by
    simp only [answers, List.length_append, hb0, hb1, hb2, hb3, hb4]
    ring
  have hs0 : msSlotAns d answers 0 = b0 := by
    rw [msSlotAns_append_left d b0 _ 1 0 hb0 (by decide)]
    unfold msSlotAns
    simp only [Nat.zero_mul, List.drop_zero]
    exact List.take_left' (by simpa using hb0)
  have hs1 : ∀ t < k, msSlotAns d answers (1 + t) = msSlotAns d b1 t := fun t ht => by
    rw [msSlotAns_append_right d b0 _ 1 t hb0, msSlotAns_append_left d b1 _ k t hb1 ht]
  have hs2 : ∀ t < k, msSlotAns d answers (k + 1 + t) = msSlotAns d b2 t := fun t ht => by
    rw [show k + 1 + t = 1 + (k + t) by omega, msSlotAns_append_right d b0 _ 1 (k + t) hb0,
      msSlotAns_append_right d b1 _ k t hb1, msSlotAns_append_left d b2 _ k t hb2 ht]
  have hs3 : ∀ t < k, msSlotAns d answers (2 * k + 1 + t) = msSlotAns d b3 t := fun t ht => by
    rw [show 2 * k + 1 + t = 1 + (k + (k + t)) by omega,
      msSlotAns_append_right d b0 _ 1 _ hb0,
      msSlotAns_append_right d b1 _ k _ hb1,
      msSlotAns_append_right d b2 _ k t hb2,
      msSlotAns_append_left d b3 _ k t hb3 ht]
  have hs4 : msSlotAns d answers (3 * k + 1) = b4 := by
    rw [show 3 * k + 1 = 1 + (k + (k + (k + 0))) by omega,
      msSlotAns_append_right d b0 _ 1 _ hb0,
      msSlotAns_append_right d b1 _ k _ hb1,
      msSlotAns_append_right d b2 _ k _ hb2,
      msSlotAns_append_right d b3 _ k 0 hb3]
    unfold msSlotAns
    simp only [Nat.zero_mul, List.drop_zero]
    exact List.take_left' (by simpa using hb4)
  refine ⟨answers, hlen, ?_⟩
  unfold msVerifyTrace
  dsimp only
  cases hv : isValidDescBits d k bs with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htr0 : msSlotAns d answers 0 = msRowOfBits d n hd x (decodeNat (xw.take d)) := hs0
    split_ifs with h1 h2 h3 h4
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact htr0
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact htr0
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact htr0
    · intro p hp
      rcases List.mem_append.mp hp with hp0 | hp1
      · simp only [List.mem_singleton] at hp0; subst hp0; exact htr0
      · exact msEvalDescTrace_truthful_of_block d n hd x k answers 1 bs (i, j) hs1 p hp1
    · have hu : IsTreeVertex k (i, j) :=
        (isTreeVertexBool_eq_true_iff k _).mp (by simpa [i, j] using h2)
      have htr1 := msEvalDescTrace_truthful_of_block d n hd x k answers 1 bs (i, j) hs1
      have htr2 := msEvalDescTrace_truthful_of_block d n hd x k answers (k + 1) bs
        (leftChild (i, j)) hs2
      have htr3 := msEvalDescTrace_truthful_of_block d n hd x k answers (2 * k + 1) bs
        (rightChild (i, j)) hs3
      have hr1Eq : (msEvalDescTrace d k answers 1 bs (i, j)).1 =
          evalDesc d k (msRowFunc d n hd x) bs (i, j) :=
        msEvalDescTrace_agrees d n hd x k answers 1 bs hu htr1
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with (((rfl | hp1) | hp2) | hp3) | rfl
      · exact htr0
      · exact htr1 p hp1
      · exact htr2 p hp2
      · exact htr3 p hp3
      · rw [hs4, hr1Eq]; rfl

/-- Polynomial-time computability of `msVerifyTrace`. -/
theorem computableInPolyTime_msVerifyTrace :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) =>
        msVerifyTrace p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encBits encBits))
      (encPair encBool (encList (encPair encNat encBits))) := by
  let encP := encPair (encPair (encPair encUnary encUnary) encBits) (encPair encBits encBits)
  let encL := encList (encPair encNat encBits)
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) => p.1.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).fst'.fst'
  have hk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) => p.1.1.2) encP encUnary :=
    (ComputableInPolyTime.fst _ _).fst'.snd'
  have hans : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) => p.1.2) encP encBits :=
    (ComputableInPolyTime.fst _ _).snd'
  have hbs : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) => p.2.1) encP encBits :=
    (ComputableInPolyTime.snd _ _).fst'
  have hw : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) => p.2.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).snd'
  have h2d := ComputableInPolyTime.unary_mul' (.const 2) hd
  have h2k := ComputableInPolyTime.unary_mul' (.const 2) hk
  have hvalid := computableInPolyTime_isValidDescBits.comp ((hd.prod hk).prod hbs)
  have huStar := computableInPolyTime_descTermVertex.comp (hk.prod hbs)
  have hi := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hk
    (ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.bitsTakeWithInput hw hk))
  have hj := computableInPolyTime_decodeNat.comp
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hk) hk)
  have hu := hi.prod hj
  have hxw := ComputableInPolyTime.bitsTakeWithInput
    ((ComputableInPolyTime.bitsDropWithInput hw h2k).bitsAppend
      ((ComputableInPolyTime.bitsReplicate false).comp hd)) hd
  have hrx := computableInPolyTime_decodeNat.comp (ComputableInPolyTime.bitsTakeWithInput hxw hd)
  have hcx := ComputableInPolyTime.bitsTakeWithInput
    ((ComputableInPolyTime.bitsDropWithInput hans
        (ComputableInPolyTime.unary_mul' (.const 0) h2d)).bitsAppend
      ((ComputableInPolyTime.bitsReplicate false).comp h2d)) h2d
  have htr0 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) =>
        [(decodeNat ((((p.2.2.drop (2 * p.1.1.2)) ++ List.replicate p.1.1.1 false).take
            p.1.1.1).take p.1.1.1),
          msSlotAns p.1.1.1 p.1.2 0)]) encP encL :=
    ComputableInPolyTime.cons' (hrx.prod hcx) (.const [])
  have hout := computableInPolyTime_descOutput.comp ((hd.prod hk).prod hbs)
  have hV := computableInPolyTime_isTreeVertexBool.comp (hk.prod hu)
  have hlt := computableInPolyTime_postOrderLt.comp (hu.prod huStar)
  have hbase1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (List Bool × List Bool) => (((p.1.1.1, p.1.1.2), p.1.2), 1))
      encP (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) :=
    ((hd.prod hk).prod hans).prod (.const 1)
  have hr1 := computableInPolyTime_msEvalDescTrace.comp (hbase1.prod (hbs.prod hu))
  have hleftU := (ComputableInPolyTime.unary_add' hi (.const 1)).prod
    (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hj))
  have hrightU := (ComputableInPolyTime.unary_add' hi (.const 1)).prod
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hj))
      (.const 1))
  have hbase2 := ((hd.prod hk).prod hans).prod (ComputableInPolyTime.unary_add' hk (.const 1))
  have hbase3 := ((hd.prod hk).prod hans).prod
    (ComputableInPolyTime.unary_add' h2k (.const 1))
  have hr2 := computableInPolyTime_msEvalDescTrace.comp (hbase2.prod (hbs.prod hleftU))
  have hr3 := computableInPolyTime_msEvalDescTrace.comp (hbase3.prod (hbs.prod hrightU))
  have hv := ComputableInPolyTime.optionGetDWithInput hr1.fst' (.const [])
  have hrv := computableInPolyTime_decodeNat.comp (ComputableInPolyTime.bitsTakeWithInput hv hd)
  have hslot4 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (.const 3) hk) (.const 1)
  have hcv := ComputableInPolyTime.bitsTakeWithInput
    ((ComputableInPolyTime.bitsDropWithInput hans
        (ComputableInPolyTime.unary_mul' hslot4 h2d)).bitsAppend
      ((ComputableInPolyTime.bitsReplicate false).comp h2d)) h2d
  have htr4 := ComputableInPolyTime.cons' (hrv.prod hcv) (.const [])
  have hvL := ComputableInPolyTime.optionGetDWithInput hr2.fst' (.const [])
  have hvR := ComputableInPolyTime.optionGetDWithInput hr3.fst' (.const [])
  have hvLR := hvL.bitsAppend hvR
  have hokInt := ComputableInPolyTime.bool_and'
    (computableInPolyTime_beq hcv hvLR)
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsWordLt hxw hv))
      (ComputableInPolyTime.bne hcx hvLR))
  have htrInt := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' htr0 hr1.snd') hr2.snd') hr3.snd') htr4
  have hleaf := computableInPolyTime_allStringsLeaf.comp (hd.prod hj)
  have hbrLeaf := (computableInPolyTime_beq hr1.fst'
    ((ComputableInPolyTime.optionSome encBits).comp hleaf)).prod
    (ComputableInPolyTime.listAppend' htr0 hr1.snd')
  have hbr4 := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hi hk)
    hbrLeaf (hokInt.prod htrInt)
  have hbr3 := ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hlt)
    ((ComputableInPolyTime.const true).prod htr0) hbr4
  have hbr2 := ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hV)
    ((ComputableInPolyTime.const true).prod htr0) hbr3
  have hbr1 := ComputableInPolyTime.ite' (computableInPolyTime_beq hcx hout)
    ((ComputableInPolyTime.const false).prod htr0) hbr2
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hvalid)
    (.const (false, [])) hbr1

end Papers.arxiv_2310_17762
