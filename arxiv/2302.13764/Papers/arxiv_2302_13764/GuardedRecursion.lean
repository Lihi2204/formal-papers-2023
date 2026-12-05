module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.GuardedRecursionCompile

import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Theorem 4.18: Logical Characterization of `AC^i_R` and `NC^i_R`

This module completes Section 4.2 (`Theorem 4.18`, `arxiv_ringcircs.tex:1455-1651`) of
`arXiv:2302.13764`:

* Steps 1 & 2 (`ac_subset_gfr`, `nc_subset_gfr_bound`): simulating any `seqD`-prefixed normal-form
  `AC^i_R` or `NC^i_R` circuit family (`Lemma 4.17`) by a single `GFR^i` / `GFR^i_bound` operator.
* **Theorem 4.18(1)** (`ac_eq_gfr`, `ac_eq_gfr_cmp`):
  `AC^i_R = FO_R[Arb_R] + SUM_R + PROD_R + GFR^i` for all `i : ℕ`.
* **Theorem 4.18(2)** (`nc_eq_gfr_bound`, `nc_eq_gfr_bound_cmp`):
  `NC^i_R = FO_R[Arb_R] + SUM_R + PROD_R + GFR^i_bound` for all `i ≥ 1`.
* **`i = 0` separation witness** (`nc0_ne_gfr_bound_zero`, `nc0_ne_gfr_bound_zero_cmp`):
  `sumZeroLang R` lies in `GFR^0_bound` (`FO_R + SUM_R`) but not in `NC^0_R`, because fan-in-2
  constant-depth circuits depend on at most `2^D` inputs.
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits PaperLib.OrderedRingCircuit

public section

universe u

/-! ## Steps 1 & 2: Simulating `AC^i_R` and `NC^i_R` in `GFR^i` / `GFR^i_bound` -/

/-- Auxiliary symbol vocabulary encoding a `seqD`-prefixed normal-form circuit
(`arxiv_ringcircs.tex:1479-1491`). -/
private inductive RecSimAuxSym (ar : ℕ) : ℕ → Type where
  | acceptEmpty : RecSimAuxSym ar 0
  | isAdd : RecSimAuxSym ar ar
  | isMul : RecSimAuxSym ar ar
  | isLt : RecSimAuxSym ar ar
  | isInp : RecSimAuxSym ar ar
  | isConst : RecSimAuxSym ar ar
  | constVal : RecSimAuxSym ar ar
  | isOut : RecSimAuxSym ar ar
  | edge : RecSimAuxSym ar (ar + ar)
  | edgeLeft : RecSimAuxSym ar (ar + ar)
  | edgeRight : RecSimAuxSym ar (ar + ar)
  deriving DecidableEq

private def recSimCode {ar : ℕ} : (Σ k : ℕ, RecSimAuxSym ar k) → Fin 11
  | ⟨_, .acceptEmpty⟩ => 0 | ⟨_, .isAdd⟩ => 1 | ⟨_, .isMul⟩ => 2 | ⟨_, .isLt⟩ => 3
  | ⟨_, .isInp⟩ => 4 | ⟨_, .isConst⟩ => 5 | ⟨_, .constVal⟩ => 6 | ⟨_, .isOut⟩ => 7
  | ⟨_, .edge⟩ => 8 | ⟨_, .edgeLeft⟩ => 9 | ⟨_, .edgeRight⟩ => 10

private theorem recSimCode_injective {ar : ℕ} :
    Function.Injective (recSimCode (ar := ar)) := by
  rintro ⟨k₁, a⟩ ⟨k₂, b⟩ hab
  cases a <;> cases b <;> simp [recSimCode] at hab ⊢

private noncomputable instance instFintypeRecSimAuxSym (ar k : ℕ) :
    Fintype (RecSimAuxSym ar k) :=
  Fintype.ofInjective (fun s : RecSimAuxSym ar k => recSimCode ⟨k, s⟩) fun _ _ hab =>
    eq_of_heq (Sigma.mk.inj (recSimCode_injective hab)).2

private theorem isEmpty_recSimAuxSym_of_ge (ar k : ℕ) (hk : ar + ar + 1 ≤ k) :
    IsEmpty (RecSimAuxSym ar k) :=
  ⟨fun s => by cases s <;> omega⟩

/-- Extend a finite auxiliary table on `Fin n` to all of `R` via an embedding `idx : Fin n ↪ R`. -/
private noncomputable def extendTableGFR {R : Type u} [Zero R] {n k : ℕ}
    (idx : Fin n ↪ R) (tbl : (Fin k → Fin n) → R) : (Fin k → R) → R := by
  classical
  exact fun args =>
    if h : ∀ j, ∃ i : Fin n, idx i = args j then
      tbl fun j => Classical.choose (h j)
    else 0

private theorem extendTableGFR_comp {R : Type u} [Zero R] {n k : ℕ}
    (idx : Fin n ↪ R) (tbl : (Fin k → Fin n) → R) (args : Fin k → Fin n) :
    extendTableGFR idx tbl (fun j => idx (args j)) = tbl args := by
  classical
  have h : ∀ j, ∃ i : Fin n, idx i = idx (args j) := fun j => ⟨args j, rfl⟩
  dsimp only [extendTableGFR]
  split_ifs
  congr 1; funext j
  exact idx.injective (Classical.choose_spec (h j))

/-- Static circuit-encoding auxiliary tables over `Fin n` for a `seqD`-prefixed circuit `C`. -/
private noncomputable def recSimTable {R : Type u} [CommRing R] {n i c k₀ : ℕ}
    (accept0 : Bool) (C : AlgebraicCircuit R n 1)
    (enc : Wire n C.size ↪ RecCoord n i c (k₀ + 1)) :
    AuxInterp R (Fin n) (RecSimAuxSym (i * c + (k₀ + 1))) := by
  classical
  exact fun {_} sym args =>
    let flatEnc (w : Wire n C.size) : Fin (i * c + (k₀ + 1)) → Fin n := recCoordToTuple (enc w)
    match sym with
    | .acceptEmpty => if accept0 then 1 else 0
    | .isAdd =>
      if ∃ g : Fin C.size, flatEnc (.gate g) = args ∧
          ∃ m, (C.program.lines g).op = AlgOp.add m then 1 else 0
    | .isMul =>
      if ∃ g : Fin C.size, flatEnc (.gate g) = args ∧
          ∃ m, (C.program.lines g).op = AlgOp.mul m then 1 else 0
    | .isLt =>
      if ∃ g : Fin C.size, flatEnc (.gate g) = args ∧
          (C.program.lines g).op = AlgOp.lt then 1 else 0
    | .isInp =>
      if ∃ j : Fin n, flatEnc (.input j) = args then 1 else 0
    | .isConst =>
      if ∃ g : Fin C.size, flatEnc (.gate g) = args ∧
          ∃ a : R, (C.program.lines g).op = AlgOp.const a then 1 else 0
    | .constVal =>
      if h : ∃ g : Fin C.size, flatEnc (.gate g) = args ∧
          ∃ a : R, (C.program.lines g).op = AlgOp.const a then
        Classical.choose (Classical.choose_spec h).2
      else 0
    | .isOut => if flatEnc (C.outputs 0) = args then 1 else 0
    | .edge =>
      let y := fun j => args (Fin.castAdd (i * c + (k₀ + 1)) j)
      let z := fun j => args (Fin.natAdd (i * c + (k₀ + 1)) j)
      if ∃ g : Fin C.size, flatEnc (.gate g) = y ∧
          ∃ a, flatEnc ((C.program.lines g).wires a) = z then 1 else 0
    | .edgeLeft =>
      let y := fun j => args (Fin.castAdd (i * c + (k₀ + 1)) j)
      let z := fun j => args (Fin.natAdd (i * c + (k₀ + 1)) j)
      if ∃ g : Fin C.size, flatEnc (.gate g) = y ∧
          ∃ (h : (C.program.lines g).op = AlgOp.lt),
            flatEnc ((C.program.lines g).wires (Fin.cast (by simp [h]) (0 : Fin 2))) = z
      then 1 else 0
    | .edgeRight =>
      let y := fun j => args (Fin.castAdd (i * c + (k₀ + 1)) j)
      let z := fun j => args (Fin.natAdd (i * c + (k₀ + 1)) j)
      if ∃ g : Fin C.size, flatEnc (.gate g) = y ∧
          ∃ (h : (C.program.lines g).op = AlgOp.lt),
            flatEnc ((C.program.lines g).wires (Fin.cast (by simp [h]) (1 : Fin 2))) = z
      then 1 else 0

private theorem fin_cast_cast {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : Fin a) :
    Fin.cast h2 (Fin.cast h1 x) = Fin.cast (h1.trans h2) x := rfl

private theorem recSimTable_edge_append {R : Type u} [CommRing R] {n i c k₀ : ℕ}
    (accept0 : Bool) (C : AlgebraicCircuit R n 1)
    (enc : Wire n C.size ↪ RecCoord n i c (k₀ + 1))
    (y z : Fin (i * c + (k₀ + 1)) → Fin n) :
    recSimTable accept0 C enc .edge (Fin.append y z) =
      @ite R (∃ g : Fin C.size, recCoordToTuple (enc (.gate g)) = y ∧
          ∃ a, recCoordToTuple (enc ((C.program.lines g).wires a)) = z)
        (Classical.propDecidable _) 1 0 := by
  dsimp only [recSimTable]
  simp only [Fin.append_left, Fin.append_right]
  split_ifs <;> rfl

private theorem recSimTable_edgeLeft_append {R : Type u} [CommRing R] {n i c k₀ : ℕ}
    (accept0 : Bool) (C : AlgebraicCircuit R n 1)
    (enc : Wire n C.size ↪ RecCoord n i c (k₀ + 1))
    (y z : Fin (i * c + (k₀ + 1)) → Fin n) :
    recSimTable accept0 C enc .edgeLeft (Fin.append y z) =
      @ite R (∃ g : Fin C.size, recCoordToTuple (enc (.gate g)) = y ∧
          ∃ (h : (C.program.lines g).op = AlgOp.lt),
            recCoordToTuple (enc ((C.program.lines g).wires (Fin.cast (by simp [h]) (0 : Fin 2))))
              = z)
        (Classical.propDecidable _) 1 0 := by
  have hL : (fun j => Fin.append y z (Fin.castAdd (i * c + (k₀ + 1)) j)) = y :=
    funext fun j => Fin.append_left y z j
  have hR : (fun j => Fin.append y z (Fin.natAdd (i * c + (k₀ + 1)) j)) = z :=
    funext fun j => Fin.append_right y z j
  dsimp only [recSimTable]
  rw [hL, hR]
  split_ifs <;> rfl

private theorem recSimTable_edgeRight_append {R : Type u} [CommRing R] {n i c k₀ : ℕ}
    (accept0 : Bool) (C : AlgebraicCircuit R n 1)
    (enc : Wire n C.size ↪ RecCoord n i c (k₀ + 1))
    (y z : Fin (i * c + (k₀ + 1)) → Fin n) :
    recSimTable accept0 C enc .edgeRight (Fin.append y z) =
      @ite R (∃ g : Fin C.size, recCoordToTuple (enc (.gate g)) = y ∧
          ∃ (h : (C.program.lines g).op = AlgOp.lt),
            recCoordToTuple (enc ((C.program.lines g).wires (Fin.cast (by simp [h]) (1 : Fin 2))))
              = z)
        (Classical.propDecidable _) 1 0 := by
  have hL : (fun j => Fin.append y z (Fin.castAdd (i * c + (k₀ + 1)) j)) = y :=
    funext fun j => Fin.append_left y z j
  have hR : (fun j => Fin.append y z (Fin.natAdd (i * c + (k₀ + 1)) j)) = z :=
    funext fun j => Fin.append_right y z j
  dsimp only [recSimTable]
  rw [hL, hR]
  split_ifs <;> rfl

/-- Direct single-input-wire evaluation as a `NumTerm` for `n = 1`. -/
private def singleInputTermGFR {R : Type u} [CommRing R] [LinearOrder R] {L_a : ℕ → Type}
    {ars : List ℕ} {flags : TermFlags} (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R) :
    ∀ {g : ℕ}, Program (algSignature R) 1 g → Wire 1 g →
      NumTerm R circuitSig (SumAux L_a ars) flags 1
  | _, _, .input _ => .weightApp (k := 1) () (fun _ => .var 0)
  | 0, .empty, .gate j => j.elim0
  | _ + 1, .gate p line, .gate j =>
    Fin.lastCases
      (match line.op, line.wires with
      | .const a, _ => .const a
      | .add m, ws =>
        Fin.foldl (m + 1)
          (fun acc a => .add acc (singleInputTermGFR hcmp p (ws a))) (.const 0)
      | .mul m, ws =>
        Fin.foldl (m + 1)
          (fun acc a => .mul acc (singleInputTermGFR hcmp p (ws a))) (.const 1)
      | .lt, ws =>
        let t₁ := singleInputTermGFR hcmp p (ws 0)
        let t₂ := singleInputTermGFR hcmp p (ws 1)
        match h : flags.hasCmp with
        | true => .cmpLt h t₁ t₂
        | false => .sign (.add t₂ (.mul (.const (-1)) t₁)))
      (fun j' => singleInputTermGFR hcmp p (.gate j')) j

private theorem eval_singleInputTermGFR {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {ars : List ℕ} {flags : TermFlags}
    (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R)
    (x : Fin 1 → R) (aux : AuxInterp R (Fin 1) (SumAux L_a ars)) (env : Fin 1 → Fin 1) :
    ∀ {g : ℕ} (p : Program (algSignature R) 1 g) (w : Wire 1 g),
      (singleInputTermGFR (L_a := L_a) (ars := ars) hcmp p w).eval
        (circuitStructure x) aux env = p.trace (algInterpretation R) x w
  | _, p, .input i => by
    simp only [singleInputTermGFR, NumTerm.eval_weightApp, circuitStructure, IndexTerm.eval_var,
      Program.trace_input]
    congr 1; exact Subsingleton.elim _ _
  | 0, .empty, .gate j => j.elim0
  | g + 1, .gate p line, .gate j => by
    induction j using Fin.lastCases with
    | last =>
      rw [Program.trace_gate_last]
      simp only [singleInputTermGFR, Fin.lastCases_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a => simp
      | add m =>
        have hfold : ∀ (k : ℕ)
            (f : Fin k → NumTerm R circuitSig (SumAux L_a ars) flags 1),
            (Fin.foldl k (fun acc (a : Fin k) => NumTerm.add acc (f a))
                (NumTerm.const 0)).eval (circuitStructure x) aux env =
              ∑ a : Fin k, (f a).eval (circuitStructure x) aux env := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro f
            rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, NumTerm.eval_add,
              ih (fun a => f a.castSucc)]
        have hsum := hfold (m + 1) (fun a => singleInputTermGFR hcmp p (wires a))
        simpa [algInterpretation_add] using hsum.trans (Finset.sum_congr rfl fun a _ =>
          eval_singleInputTermGFR hcmp x aux env p (wires a))
      | mul m =>
        have hfold : ∀ (k : ℕ)
            (f : Fin k → NumTerm R circuitSig (SumAux L_a ars) flags 1),
            (Fin.foldl k (fun acc (a : Fin k) => NumTerm.mul acc (f a))
                (NumTerm.const 1)).eval (circuitStructure x) aux env =
              ∏ a : Fin k, (f a).eval (circuitStructure x) aux env := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro f
            rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc, NumTerm.eval_mul,
              ih (fun a => f a.castSucc)]
        have hprod := hfold (m + 1) (fun a => singleInputTermGFR hcmp p (wires a))
        simpa [algInterpretation_mul] using hprod.trans (Finset.prod_congr rfl fun a _ =>
          eval_singleInputTermGFR hcmp x aux env p (wires a))
      | lt =>
        dsimp only
        rw [algInterpretation_lt]
        have he0 := eval_singleInputTermGFR hcmp x aux env p (wires 0)
        have he1 := eval_singleInputTermGFR hcmp x aux env p (wires 1)
        split
        · simp only [NumTerm.eval_cmpLt, he0, he1]
          split_ifs <;> rfl
        · next hc =>
          have _ : IsOrderedAddMonoid R := hcmp.resolve_left (by simp [hc])
          simp only [NumTerm.eval_sign, NumTerm.eval_add, NumTerm.eval_mul, NumTerm.eval_const,
            neg_one_mul, ← sub_eq_add_neg, he0, he1, signFromOrder_eq_orderSign]
          by_cases hlt : p.trace (algInterpretation R) x (wires 0) <
              p.trace (algInterpretation R) x (wires 1)
          · rw [orderSign_of_pos (sub_pos.mpr hlt)]; simp [hlt]
          · rw [orderSign_of_not_pos (by intro h; exact hlt (sub_pos.mp h))]; simp [hlt]
    | cast j' =>
      have hcast : (Wire.gate j'.castSucc : Wire 1 (g + 1)) = (Wire.gate j').castSucc := rfl
      rw [hcast, Program.trace_gate_castSucc]
      simpa [singleInputTermGFR] using eval_singleInputTermGFR hcmp x aux env p (.gate j')

/-- Unified Steps 1 & 2 simulation for `i ≥ 1` (`AC^i_R ⊆ GFR^i` when `bounded = false`,
`NC^i_R ⊆ GFR^i_bound` when `bounded = true`). -/
private theorem circuit_subset_gfr_pos {R : Type u} [CommRing R] [IsDomain R] [Infinite R]
    [LinearOrder R] {flags : TermFlags} (hsum : flags.hasSum = true)
    (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R)
    {i : ℕ} (hi : 1 ≤ i) (bounded : Bool) {S : Language R}
    (hS : if bounded then S ∈ NCRing R i else S ∈ ACRing R i) :
    S ∈ GFRClass R (Arb R) flags i bounded := by
  have hnorm :
      ∃ (c k₀ : ℕ), 1 ≤ c ∧
        (∃ C₁ : AlgebraicCircuit R 1 1, DecidesSlice C₁ (S.slice 1)) ∧
        ∀ (n : ℕ) (hn : 2 ≤ n),
          ∃ (C : AlgebraicCircuit R n 1)
            (enc : Wire n C.size ↪ RecCoord n i c (k₀ + 1)),
            IsSimpleDAG C ∧ ProgramHasUniformDepths C.program ∧
            (bounded = true → C.FanInAtMost 2) ∧
            DecidesSlice C (S.slice n) ∧
            (∀ j : Fin n, (enc (.input j)).2 (Fin.last k₀) = j) ∧
            (∀ (g : Fin C.size) (a : Fin (C.program.lines g).op.arity),
              C.program.wireDepths (.gate g) ≤ C.depth →
              recCoordGuard (enc (.gate g)) (enc ((C.program.lines g).wires a))) := by
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte] at hS
      have hS' := mem_AC_iff.mp hS
      obtain ⟨_, _, _, hfam⟩ := hS'
      obtain ⟨C₁, -, hdec₁, -, -⟩ := hfam 1
      obtain ⟨c, k₀, _, hc, _, hnf⟩ := exists_seqD_normal_form_AC hi hS
      refine ⟨c, k₀, hc, ⟨C₁, hdec₁⟩, fun n hn => ?_⟩
      obtain ⟨C, enc, hsimp, hunif, hdec, _, _, _, _, hlast, hguard⟩ := hnf n hn
      exact ⟨C, enc, hsimp, hunif, (fun h => by cases h), hdec, hlast,
        fun g a hle => recCoordGuard_iff.mpr (hguard g a hle)⟩
    · simp only [↓reduceIte] at hS
      have hS' := mem_NC_iff.mp hS
      obtain ⟨_, _, _, hfam⟩ := hS'
      obtain ⟨C₁, -, -, hdec₁, -, -⟩ := hfam 1
      obtain ⟨c, k₀, _, hc, _, hnf⟩ := exists_seqD_normal_form_NC hi hS
      refine ⟨c, k₀, hc, ⟨C₁, hdec₁⟩, fun n hn => ?_⟩
      obtain ⟨C, enc, hsimp, hunif, hfan, hdec, _, _, _, _, hlast, hguard⟩ := hnf n hn
      exact ⟨C, enc, hsimp, hunif, fun _ => hfan, hdec, hlast,
        fun g a hle => recCoordGuard_iff.mpr (hguard g a hle)⟩
  obtain ⟨c, k₀, _, ⟨C₁, hdec₁⟩, hnf⟩ := hnorm
  let ar := i * c + (k₀ + 1)
  let L_a := RecSimAuxSym ar
  let varY0 : Fin ar → IndexTerm circuitSig (0 + (0 + 1) * ar) :=
    fun j => .var (Fin.cast (by ring) j)
  let varY1 : Fin ar → IndexTerm emptyWeightSig (0 + (0 + 2) * ar) :=
    fun j => .var (Fin.cast (by omega) (Fin.castAdd ar j))
  let varZ1 : Fin ar → IndexTerm emptyWeightSig (0 + (0 + 2) * ar) :=
    fun j => .var (Fin.cast (by omega) (Fin.natAdd ar j))
  let varY2 : Fin ar → IndexTerm emptyWeightSig (0 + (1 + 2) * ar) :=
    fun j => .var (Fin.cast (by omega) (Fin.castAdd ar (Fin.castAdd ar j)))
  let varB2 : Fin ar → IndexTerm emptyWeightSig (0 + (1 + 2) * ar) :=
    fun j => .var (Fin.cast (by omega) (Fin.natAdd (ar + ar) j))
  let guardEdge : FOFormula R emptyWeightSig L_a flags (0 + (0 + 2) * ar) :=
    .numEq (.auxApp .edge (Fin.append varY1 varZ1)) (.const 1)
  let guardRight : FOFormula R emptyWeightSig L_a flags (0 + (0 + 2) * ar) :=
    .numEq (.auxApp .edgeRight (Fin.append varY1 varZ1)) (.const 1)
  let guardLeft : FOFormula R emptyWeightSig L_a flags (0 + (1 + 2) * ar) :=
    .numEq (.auxApp .edgeLeft (Fin.append varY2 varB2)) (.const 1)
  let ltBody : GFRBodyTerm R L_a [] flags i bounded 0 c (k₀ + 1) 2 :=
    match h : flags.hasCmp with
    | true => .cmpLt h (.recCall 1) (.recCall 0)
    | false => .sign (.add (.recCall 0) (.mul (.base (.const (-1))) (.recCall 1)))
  let lastIdx : IndexTerm circuitSig (0 + (0 + 1) * ar) :=
    varY0 (Fin.natAdd (i * c) (Fin.last k₀))
  let recBody : GFRBodyTerm R L_a [] flags i bounded 0 c (k₀ + 1) 0 :=
    .add
      (.add
        (.mul (.base (.auxApp (.inl .isAdd) varY0))
          (.guardedAgg .sum guardEdge (.recCall 0)))
        (.mul (.base (.auxApp (.inl .isMul) varY0))
          (.guardedAgg .prod guardEdge (.recCall 0))))
      (.add
        (.mul (.base (.auxApp (.inl .isLt) varY0))
          (.guardedAgg .sum guardRight (.guardedAgg .sum guardLeft ltBody)))
        (.add
          (.mul (.base (.auxApp (.inl .isInp) varY0))
            (.base (.weightApp (k := 1) () fun _ => lastIdx)))
          (.mul (.base (.auxApp (.inl .isConst) varY0))
            (.base (.auxApp (.inl .constVal) varY0)))))
  let ars1 : List ℕ := [0 + ar]
  let isEmpty : FOFormula R circuitSig (SumAux L_a ars1) flags 0 :=
    .not (.ex (.idxEq (.var 0) (.var 0)))
  let isOne : FOFormula R circuitSig (SumAux L_a ars1) flags 0 :=
    .and (.ex (.idxEq (.var 0) (.var 0))) (.not (.ex (.ex (.idxLt (.var 0) (.var 1)))))
  let emptyClause : FOFormula R circuitSig (SumAux L_a ars1) flags 0 :=
    .numEq (.auxApp (.inl .acceptEmpty) Fin.elim0) (.const 1)
  let oneClause : FOFormula R circuitSig (SumAux L_a ars1) flags 0 :=
    .ex (.numEq (singleInputTermGFR hcmp C₁.program (C₁.outputs 0)) (.const 1))
  let varOut : Fin ar → IndexTerm circuitSig (0 + ar) := fun j => .var (Fin.natAdd 0 j)
  let recSym : DynAux ars1 ar := ⟨0, Nat.zero_add ar⟩
  let geTwoClause : FOFormula R circuitSig (SumAux L_a ars1) flags 0 :=
    .numEq (.sum hsum ar (.mul (.auxApp (.inl .isOut) varOut)
      (.auxApp (.inr recSym) varOut))) (.const 1)
  let ψ : FOFormula R circuitSig (SumAux L_a ars1) flags 0 :=
    .or (.and isEmpty emptyClause)
      (.or (.and isOne oneClause)
        (.and (.and (.not isEmpty) (.not isOne)) geTwoClause))
  let φ : GFRSentence R L_a flags i bounded := .recBind 0 c (k₀ + 1) recBody (.fo ψ)
  rw [mem_gfrClass_iff]
  refine ⟨L_a, fun _ => inferInstance, ar + ar + 1, isEmpty_recSimAuxSym_of_ge ar, φ, fun n => ?_⟩
  let idxEmb : Fin n ↪ R :=
    ⟨fun j => Infinite.natEmbedding R j.1, fun _ _ hij =>
      Fin.ext ((Infinite.natEmbedding R).injective hij)⟩
  let accept0 : Bool := @decide (([] : List R) ∈ S) (Classical.propDecidable _)
  by_cases hn0 : n = 0
  · subst hn0
    let tbl : AuxInterp R (Fin 0) L_a := fun {_} sym _ =>
      match sym with | .acceptEmpty => if accept0 then 1 else 0 | _ => 0
    refine ⟨idxEmb, fun {_} g => extendTableGFR idxEmb (tbl g), fun _ => mem_arb _, fun x => ?_⟩
    have hauxEq : (fun {a} (g : L_a a) (args : Fin a → Fin 0) =>
        extendTableGFR idxEmb (tbl g) (fun j => idxEmb (args j))) =
        fun {a} g args => tbl g args := by
      funext a g args; exact extendTableGFR_comp idxEmb (tbl g) args
    rw [GFRFormula.realize_recBind, GFRFormula.realize_fo, hauxEq]
    have hEmptyTrue : ∀ aux, isEmpty.Realize (circuitStructure x) aux Fin.elim0 := fun _ => by
      simp [isEmpty, FOFormula.realize_ex]
    have hOneFalse : ∀ aux, ¬ isOne.Realize (circuitStructure x) aux Fin.elim0 := fun _ => by
      simp [isOne, FOFormula.realize_and, FOFormula.realize_ex]
    have hxNil : List.ofFn x = [] := by simp
    simp only [ψ, FOFormula.realize_or, FOFormula.realize_and, FOFormula.realize_not, hEmptyTrue,
      hOneFalse, true_and, false_and, not_true_eq_false, or_false, emptyClause,
      FOFormula.realize_numEq, NumTerm.eval_auxApp, NumTerm.eval_const, sumAuxInterp_inl, tbl,
      hxNil, accept0]
    by_cases hmem : ([] : List R) ∈ S
    · simp [hmem]
    · simp [hmem, zero_ne_one]
  · by_cases hn1 : n = 1
    · subst hn1
      let tbl : AuxInterp R (Fin 1) L_a := fun {_} _ _ => 0
      refine ⟨idxEmb, fun {_} g => extendTableGFR idxEmb (tbl g), fun _ => mem_arb _, fun x => ?_⟩
      have hauxEq : (fun {a} (g : L_a a) (args : Fin a → Fin 1) =>
          extendTableGFR idxEmb (tbl g) (fun j => idxEmb (args j))) =
          fun {a} g args => tbl g args := by
        funext a g args; exact extendTableGFR_comp idxEmb (tbl g) args
      rw [GFRFormula.realize_recBind, GFRFormula.realize_fo, hauxEq]
      have hEmptyFalse : ∀ aux, ¬ isEmpty.Realize (circuitStructure x) aux Fin.elim0 :=
        fun _ => by
        simp only [isEmpty, FOFormula.realize_not, FOFormula.realize_ex, FOFormula.realize_idxEq,
          not_not]
        exact ⟨0, trivial⟩
      have hOneTrue : ∀ aux, isOne.Realize (circuitStructure x) aux Fin.elim0 := fun _ => by
        rw [FOFormula.realize_and, FOFormula.realize_ex, FOFormula.realize_not,
          FOFormula.realize_ex]
        refine ⟨⟨0, by simp⟩, ?_⟩
        rintro ⟨a, ha⟩
        rw [FOFormula.realize_ex] at ha
        obtain ⟨b, hab⟩ := ha
        simp only [FOFormula.realize_idxLt, IndexTerm.eval_var,
          Subsingleton.elim a 0, Subsingleton.elim b 0] at hab
        exact lt_irrefl 0 hab
      simp only [ψ, FOFormula.realize_or, FOFormula.realize_and, FOFormula.realize_not, hEmptyFalse,
        hOneTrue, false_and, true_and, not_true_eq_false, and_false, or_false, false_or, oneClause,
        FOFormula.realize_ex, FOFormula.realize_numEq, NumTerm.eval_const]
      have hev1 : ∀ (aux : AuxInterp R (Fin 1) (SumAux L_a ars1)) (a : Fin 1),
          (singleInputTermGFR (L_a := L_a) (ars := ars1) hcmp C₁.program (C₁.outputs 0)).eval
            (circuitStructure x) aux (Fin.snoc Fin.elim0 a) = C₁.eval (algInterpretation R) x 0 :=
        fun aux a => eval_singleInputTermGFR hcmp x aux (Fin.snoc Fin.elim0 a)
          C₁.program (C₁.outputs 0)
      simp only [hev1, exists_const]
      have hdecX := decidesSlice_iff.mp hdec₁ x
      rw [← Language.slice_eq_true_iff]
      cases hslice : S.slice 1 x
      · rw [hslice] at hdecX; simp [hdecX, zero_ne_one]
      · rw [hslice] at hdecX; simpa using hdecX
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨C, enc, hsimp, hunif, hfan, hdec, hlast, hguard⟩ := hnf n hn2
      let tbl : AuxInterp R (Fin n) L_a := recSimTable accept0 C enc
      refine ⟨idxEmb, fun {_} g => extendTableGFR idxEmb (tbl g), fun _ => mem_arb _, fun x => ?_⟩
      have hauxEq : (fun {a} (g : L_a a) (args : Fin a → Fin n) =>
          extendTableGFR idxEmb (tbl g) (fun j => idxEmb (args j))) =
          fun {a} g args => tbl g args := by
        funext a g args; exact extendTableGFR_comp idxEmb (tbl g) args
      rw [GFRFormula.realize_recBind, GFRFormula.realize_fo, hauxEq]
      have hrecTrace : ∀ d (w : Wire n C.size),
          C.program.wireDepths w = d → C.program.wireDepths w ≤ C.depth →
          gfrRecVal recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0 (enc w) =
            C.program.trace (algInterpretation R) x w := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro w hwd hle
          rw [gfrRecVal_eq]
          let flatEnc (w' : Wire n C.size) : Fin ar → Fin n := recCoordToTuple (enc w')
          have hflatInj : Function.Injective flatEnc :=
            (recCoordToTuple_injective n i c (k₀ + 1)).comp enc.injective
          have hvarY0 : (fun j => (varY0 j).eval (circuitStructure x)
              (bodyEnv Fin.elim0 (enc w) Fin.elim0)) = flatEnc w := by
            funext j
            simp only [varY0, IndexTerm.eval_var, bodyEnv_zero, Function.comp_apply, flatEnc]
            have hc : Fin.cast (by ring : 0 + (0 + 1) * ar = 0 + ar)
                (Fin.cast (by ring : ar = 0 + (0 + 1) * ar) j) = Fin.natAdd 0 j := by ext; simp
            rw [hc, Fin.append_right]
          have hguardEq1 : ∀ (sym : L_a (ar + ar)) (z : RecCoord n i c (k₀ + 1)),
              (FOFormula.numEq (flags := flags)
                (.auxApp sym (Fin.append varY1 varZ1)) (.const 1)).Realize
                (emptyWeightStructure R n) tbl (bodyEnv Fin.elim0 (enc w) (Fin.snoc Fin.elim0 z)) ↔
              tbl sym (Fin.append (flatEnc w) (recCoordToTuple z)) = 1 := by
            intro sym z
            simp only [FOFormula.realize_numEq, NumTerm.eval_auxApp, NumTerm.eval_const]
            have hargs : (fun j => (Fin.append varY1 varZ1 j).eval (emptyWeightStructure R n)
                (bodyEnv Fin.elim0 (enc w) (Fin.snoc Fin.elim0 z))) =
                Fin.append (flatEnc w) (recCoordToTuple z) := by
              funext p
              induction p using Fin.addCases with
              | left p₁ =>
                simp only [Fin.append_left, varY1, IndexTerm.eval_var, bodyEnv_succ, bodyEnv_zero,
                  Function.comp_apply, flatEnc]
                rw [fin_cast_cast]
                have h1 : Fin.cast (by omega : ar + ar = 0 + (0 + 1) * ar + ar)
                    (Fin.castAdd ar p₁) =
                    Fin.castAdd ar (Fin.cast (by omega : ar = 0 + (0 + 1) * ar) p₁) := by ext; simp
                rw [h1, Fin.append_left]
                dsimp only [Function.comp_apply]
                rw [fin_cast_cast]
                have h2 : Fin.cast (by omega : ar = 0 + ar) p₁ = Fin.natAdd 0 p₁ := by ext; simp
                rw [h2, Fin.append_right, Fin.append_left]
              | right p₂ =>
                simp only [Fin.append_right, varZ1, IndexTerm.eval_var, bodyEnv_succ,
                  Function.comp_apply]
                rw [fin_cast_cast]
                have h1 : Fin.cast (by omega : ar + ar = 0 + (0 + 1) * ar + ar)
                    (Fin.natAdd ar p₂) =
                    Fin.natAdd (0 + (0 + 1) * ar) p₂ := by ext; simp; omega
                rw [h1, Fin.append_right, Fin.snoc_last]
            rw [hargs]
          have hguardEq2 : ∀ (sym : L_a (ar + ar)) (z b : RecCoord n i c (k₀ + 1)),
              (FOFormula.numEq (flags := flags)
                (.auxApp sym (Fin.append varY2 varB2)) (.const 1)).Realize
                (emptyWeightStructure R n) tbl
                (bodyEnv Fin.elim0 (enc w) (Fin.snoc (Fin.snoc Fin.elim0 z) b)) ↔
              tbl sym (Fin.append (flatEnc w) (recCoordToTuple b)) = 1 := by
            intro sym z b
            simp only [FOFormula.realize_numEq, NumTerm.eval_auxApp, NumTerm.eval_const]
            have hargs : (fun j => (Fin.append varY2 varB2 j).eval (emptyWeightStructure R n)
                (bodyEnv Fin.elim0 (enc w) (Fin.snoc (Fin.snoc Fin.elim0 z) b))) =
                Fin.append (flatEnc w) (recCoordToTuple b) := by
              funext p
              induction p using Fin.addCases with
              | left p₁ =>
                simp only [Fin.append_left, varY2, IndexTerm.eval_var, bodyEnv_succ, bodyEnv_zero,
                  Function.comp_apply, flatEnc]
                rw [fin_cast_cast]
                have h1 : Fin.cast (by omega : ar + ar + ar = 0 + (1 + 1) * ar + ar)
                    (Fin.castAdd ar (Fin.castAdd ar p₁)) =
                    Fin.castAdd ar (Fin.cast (by omega : ar + ar = 0 + (1 + 1) * ar)
                      (Fin.castAdd ar p₁)) := by ext; simp
                rw [h1, Fin.append_left]
                dsimp only [Function.comp_apply]
                rw [fin_cast_cast]
                have h2 : Fin.cast (by omega : ar + ar = 0 + (0 + 1) * ar + ar)
                    (Fin.castAdd ar p₁) =
                    Fin.castAdd ar (Fin.cast (by omega : ar = 0 + (0 + 1) * ar) p₁) := by ext; simp
                rw [h2, Fin.append_left]
                dsimp only [Function.comp_apply]
                rw [fin_cast_cast]
                have h3 : Fin.cast (by omega : ar = 0 + ar) p₁ = Fin.natAdd 0 p₁ := by ext; simp
                rw [h3, Fin.append_right, Fin.append_left]
              | right p₂ =>
                simp only [Fin.append_right, varB2, IndexTerm.eval_var, bodyEnv_succ,
                  Function.comp_apply]
                rw [fin_cast_cast]
                have h1 : Fin.cast (by omega : ar + ar + ar = 0 + (1 + 1) * ar + ar)
                    (Fin.natAdd (ar + ar) p₂) =
                    Fin.natAdd (0 + (1 + 1) * ar) p₂ := by ext; simp
                rw [h1, Fin.append_right, Fin.snoc_last]
            rw [hargs]
          cases w with
          | input j =>
            have hnoGate : ∀ g : Fin C.size, flatEnc (.gate g) ≠ flatEnc (.input j) :=
              fun g hg => by cases hflatInj hg
            have hadd0 : tbl .isAdd (flatEnc (.input j)) = 0 := by
              simp [tbl, recSimTable, flatEnc, hnoGate]
            have hmul0 : tbl .isMul (flatEnc (.input j)) = 0 := by
              simp [tbl, recSimTable, flatEnc, hnoGate]
            have hlt0 : tbl .isLt (flatEnc (.input j)) = 0 := by
              simp [tbl, recSimTable, flatEnc, hnoGate]
            have hconst0 : tbl .isConst (flatEnc (.input j)) = 0 := by
              simp [tbl, recSimTable, flatEnc, hnoGate]
            have hinp1 : tbl .isInp (flatEnc (.input j)) = 1 := by
              have hex : ∃ j', flatEnc (.input j') = flatEnc (.input j) := ⟨j, rfl⟩
              simp [tbl, recSimTable, flatEnc, hex]
            have hlastEq : lastIdx.eval (circuitStructure x)
                (bodyEnv Fin.elim0 (enc (.input j)) Fin.elim0) = j := by
              have h0 := congrFun hvarY0 (Fin.natAdd (i * c) (Fin.last k₀))
              dsimp only [flatEnc] at h0
              rw [recCoordToTuple_right, hlast j] at h0
              exact h0
            simp only [recBody, GFRBodyTerm.eval_add, GFRBodyTerm.eval_mul, GFRBodyTerm.eval_base,
              NumTerm.eval_auxApp, NumTerm.eval_weightApp, sumAuxInterp_inl,
              hvarY0, hadd0, hmul0, hlt0, hconst0, hinp1, hlastEq,
              zero_mul, one_mul, zero_add, add_zero, Program.trace_input]
          | gate g =>
            have hnoInp : ∀ j : Fin n, flatEnc (.input j) ≠ flatEnc (.gate g) :=
              fun j hj => by cases hflatInj hj
            have hinp0 : tbl .isInp (flatEnc (.gate g)) = 0 := by
              simp [tbl, recSimTable, flatEnc, hnoInp]
            have huniqG : ∀ g' : Fin C.size, flatEnc (.gate g') = flatEnc (.gate g) → g' = g :=
              fun g' hg => Wire.gate.inj (hflatInj hg)
            have hpredDepth : ∀ a : Fin (C.program.lines g).op.arity,
                C.program.wireDepths ((C.program.lines g).wires a) < d := by
              intro a
              have hstep := programHasUniformDepths_iff.mp hunif g a
              change C.program.depths g = d at hwd
              omega
            have hpredVal : ∀ a : Fin (C.program.lines g).op.arity,
                gfrRecVal recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0
                  (enc ((C.program.lines g).wires a)) =
                C.program.trace (algInterpretation R) x ((C.program.lines g).wires a) := fun a =>
              ih _ (hpredDepth a) _ rfl (le_of_lt ((hpredDepth a).trans_le (by omega)))
            have hS_edge : activeGuardSet bounded tbl Fin.elim0 (enc (.gate g)) Fin.elim0
                guardEdge =
                Finset.univ.image (fun a => enc ((C.program.lines g).wires a)) := by
              have hiff : ∀ z, z ∈ Finset.univ.image (fun a => enc ((C.program.lines g).wires a)) ↔
                  recCoordGuard (enc (.gate g)) z ∧
                    guardEdge.Realize (emptyWeightStructure R n) tbl
                      (bodyEnv Fin.elim0 (enc (.gate g)) (Fin.snoc Fin.elim0 z)) := by
                intro z
                simp only [guardEdge, Finset.mem_image, Finset.mem_univ, true_and,
                  hguardEq1 .edge z]
                change _ ↔ _ ∧ recSimTable accept0 C enc .edge
                  (Fin.append (flatEnc (.gate g)) (recCoordToTuple z)) = 1
                rw [recSimTable_edge_append]
                constructor
                · rintro ⟨a, rfl⟩
                  refine ⟨hguard g a hle, ?_⟩
                  have hex : ∃ g' : Fin C.size,
                      recCoordToTuple (enc (.gate g')) = flatEnc (.gate g) ∧
                      ∃ a', recCoordToTuple (enc ((C.program.lines g').wires a')) =
                        recCoordToTuple (enc ((C.program.lines g).wires a)) := ⟨g, rfl, a, rfl⟩
                  simp [hex]
                · rintro ⟨_, hedge⟩
                  have hex : ∃ g' : Fin C.size,
                      recCoordToTuple (enc (.gate g')) = flatEnc (.gate g) ∧
                      ∃ a, recCoordToTuple (enc ((C.program.lines g').wires a)) =
                        recCoordToTuple z := by
                    by_contra hnot
                    simp only [hnot, ↓reduceIte] at hedge
                    exact zero_ne_one hedge
                  obtain ⟨g', hg', a, ha⟩ := hex
                  obtain rfl := huniqG g' hg'
                  exact ⟨a, recCoordToTuple_injective n i c (k₀ + 1) ha⟩
              rw [activeGuardSet_eq bounded tbl Fin.elim0 (enc (.gate g)) Fin.elim0 guardEdge hiff]
              cases bounded
              · rfl
              · simp only [↓reduceIte]
                have hfanG : (C.program.lines g).op.arity ≤ 2 :=
                  Program.fanInAtMost_iff.mp (hfan rfl) g
                exact @topTwo_eq_self_of_card_le_two _ (recCoordLinearOrder n i c (k₀ + 1)) _
                  (Finset.card_image_le.trans (by simpa using hfanG))
            have hpredInj : Function.Injective (fun a => enc ((C.program.lines g).wires a)) :=
              enc.injective.comp (isSimpleDAG_iff.mp hsimp g)
            cases hop : (C.program.lines g).op with
            | const a =>
              have hadd0 : tbl .isAdd (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', m, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hmul0 : tbl .isMul (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', m, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hlt0 : tbl .isLt (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hconst1 : tbl .isConst (flatEnc (.gate g)) = 1 := by
                have hex : ∃ g' : Fin C.size, flatEnc (.gate g') = flatEnc (.gate g) ∧
                    ∃ a', (C.program.lines g').op = AlgOp.const a' := ⟨g, rfl, a, hop⟩
                simp [tbl, recSimTable, flatEnc, hex]
              have hvalEq : tbl .constVal (flatEnc (.gate g)) = a := by
                have hex : ∃ g' : Fin C.size, flatEnc (.gate g') = flatEnc (.gate g) ∧
                    ∃ a', (C.program.lines g').op = AlgOp.const a' := ⟨g, rfl, a, hop⟩
                simp only [tbl, recSimTable, flatEnc]
                split_ifs with h'
                · have hspec1 := Classical.choose_spec h'
                  have hgEq : Classical.choose h' = g := huniqG _ hspec1.1
                  set g' := Classical.choose h'
                  set a' := Classical.choose hspec1.2
                  have ha' : (C.program.lines g').op = AlgOp.const a' :=
                    Classical.choose_spec hspec1.2
                  rw [hgEq, hop] at ha'
                  exact (AlgOp.const.inj ha').symm
                · exact absurd hex h'
              simp only [recBody, GFRBodyTerm.eval_add, GFRBodyTerm.eval_mul, GFRBodyTerm.eval_base,
                NumTerm.eval_auxApp, sumAuxInterp_inl, hvarY0, hadd0, hmul0, hlt0, hinp0, hconst1,
                hvalEq, zero_mul, one_mul, zero_add, add_zero]
              rw [Program.trace_gate]
              generalize hline : C.program.lines g = l
              rw [hline] at hop
              cases l with
              | mk op ws =>
                simp only at hop; subst hop; exact (algInterpretation_const a _).symm
            | add m =>
              have hadd1 : tbl .isAdd (flatEnc (.gate g)) = 1 := by
                have hex : ∃ g' : Fin C.size, flatEnc (.gate g') = flatEnc (.gate g) ∧
                    ∃ m', (C.program.lines g').op = AlgOp.add m' := ⟨g, rfl, m, hop⟩
                simp [tbl, recSimTable, flatEnc, hex]
              have hmul0 : tbl .isMul (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', _, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hlt0 : tbl .isLt (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hconst0 : tbl .isConst (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', _, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              simp only [recBody, GFRBodyTerm.eval_add, GFRBodyTerm.eval_mul, GFRBodyTerm.eval_base,
                GFRBodyTerm.eval_guardedAgg, GFRBodyTerm.eval_recCall, NumTerm.eval_auxApp,
                sumAuxInterp_inl, hvarY0, hadd1, hmul0, hlt0, hinp0, hconst0, zero_mul, one_mul,
                add_zero, hS_edge, evalAgg_sum]
              rw [Finset.sum_image (fun a _ b _ hab => hpredInj hab)]
              rw [Program.trace_gate]
              have hsum' : ∑ a, gfrRecVal recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0)
                  Fin.elim0 (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                    (enc ((C.program.lines g).wires a)) (0 : Fin 1)) =
                  ∑ a, C.program.trace (algInterpretation R) x ((C.program.lines g).wires a) :=
                Finset.sum_congr rfl fun a _ => by
                  have hs : Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                      (enc ((C.program.lines g).wires a)) (0 : Fin 1) =
                      enc ((C.program.lines g).wires a) := Fin.snoc_last _ _
                  rw [hs]
                  exact hpredVal a
              rw [hsum']
              have haddEval : (∑ a, C.program.trace (algInterpretation R) x
                  ((C.program.lines g).wires a)) =
                  algInterpretation R (C.program.lines g).op
                    (fun a => C.program.trace (algInterpretation R) x
                      ((C.program.lines g).wires a)) := by
                generalize hline : C.program.lines g = l
                rw [hline] at hop
                cases l with
                | mk op ws =>
                  simp only at hop; subst hop; simp [algInterpretation_add]
              exact haddEval
            | mul m =>
              have hadd0 : tbl .isAdd (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', _, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hmul1 : tbl .isMul (flatEnc (.gate g)) = 1 := by
                have hex : ∃ g' : Fin C.size, flatEnc (.gate g') = flatEnc (.gate g) ∧
                    ∃ m', (C.program.lines g').op = AlgOp.mul m' := ⟨g, rfl, m, hop⟩
                simp [tbl, recSimTable, flatEnc, hex]
              have hlt0 : tbl .isLt (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hconst0 : tbl .isConst (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', _, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              simp only [recBody, GFRBodyTerm.eval_add, GFRBodyTerm.eval_mul, GFRBodyTerm.eval_base,
                GFRBodyTerm.eval_guardedAgg, GFRBodyTerm.eval_recCall, NumTerm.eval_auxApp,
                sumAuxInterp_inl, hvarY0, hadd0, hmul1, hlt0, hinp0, hconst0, zero_mul, one_mul,
                zero_add, add_zero, hS_edge, evalAgg_prod]
              rw [Finset.prod_image (fun a _ b _ hab => hpredInj hab)]
              rw [Program.trace_gate]
              have hprod' : ∏ a, gfrRecVal recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0)
                  Fin.elim0 (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                    (enc ((C.program.lines g).wires a)) (0 : Fin 1)) =
                  ∏ a, C.program.trace (algInterpretation R) x ((C.program.lines g).wires a) :=
                Finset.prod_congr rfl fun a _ => by
                  have hs : Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                      (enc ((C.program.lines g).wires a)) (0 : Fin 1) =
                      enc ((C.program.lines g).wires a) := Fin.snoc_last _ _
                  rw [hs]
                  exact hpredVal a
              rw [hprod']
              have hmulEval : (∏ a, C.program.trace (algInterpretation R) x
                  ((C.program.lines g).wires a)) =
                  algInterpretation R (C.program.lines g).op
                    (fun a => C.program.trace (algInterpretation R) x
                      ((C.program.lines g).wires a)) := by
                generalize hline : C.program.lines g = l
                rw [hline] at hop
                cases l with
                | mk op ws =>
                  simp only at hop; subst hop; simp [algInterpretation_mul]
              exact hmulEval
            | lt =>
              have hadd0 : tbl .isAdd (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', _, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hmul0 : tbl .isMul (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', _, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              have hlt1 : tbl .isLt (flatEnc (.gate g)) = 1 := by
                have hex : ∃ g' : Fin C.size, flatEnc (.gate g') = flatEnc (.gate g) ∧
                    (C.program.lines g').op = AlgOp.lt := ⟨g, rfl, hop⟩
                simp [tbl, recSimTable, flatEnc, hex]
              have hconst0 : tbl .isConst (flatEnc (.gate g)) = 0 := by
                simp only [tbl, recSimTable, flatEnc, ite_eq_right_iff, one_ne_zero]
                rintro ⟨g', hg', _, hm⟩; obtain rfl := huniqG g' hg'; rw [hop] at hm; cases hm
              let a0 : Fin (C.program.lines g).op.arity := Fin.cast (by simp [hop]) (0 : Fin 2)
              let a1 : Fin (C.program.lines g).op.arity := Fin.cast (by simp [hop]) (1 : Fin 2)
              have hS_right : activeGuardSet bounded tbl Fin.elim0 (enc (.gate g)) Fin.elim0
                  guardRight = {enc ((C.program.lines g).wires a1)} := by
                have hiff : ∀ z, z ∈ ({enc ((C.program.lines g).wires a1)} :
                    Finset (RecCoord n i c (k₀ + 1))) ↔
                    recCoordGuard (enc (.gate g)) z ∧
                      guardRight.Realize (emptyWeightStructure R n) tbl
                        (bodyEnv Fin.elim0 (enc (.gate g)) (Fin.snoc Fin.elim0 z)) := by
                  intro z
                  simp only [guardRight, Finset.mem_singleton, hguardEq1 .edgeRight z]
                  change _ ↔ _ ∧ recSimTable accept0 C enc .edgeRight
                    (Fin.append (flatEnc (.gate g)) (recCoordToTuple z)) = 1
                  rw [recSimTable_edgeRight_append]
                  constructor
                  · rintro rfl
                    refine ⟨hguard g a1 hle, ?_⟩
                    have hex : ∃ g' : Fin C.size,
                        recCoordToTuple (enc (.gate g')) = flatEnc (.gate g) ∧
                        ∃ (h : (C.program.lines g').op = AlgOp.lt),
                          recCoordToTuple (enc ((C.program.lines g').wires
                              (Fin.cast (by simp [h]) (1 : Fin 2)))) =
                            recCoordToTuple (enc ((C.program.lines g).wires a1)) :=
                      ⟨g, rfl, hop, rfl⟩
                    simp [hex]
                  · rintro ⟨_, hr⟩
                    have hex : ∃ g' : Fin C.size,
                        recCoordToTuple (enc (.gate g')) = flatEnc (.gate g) ∧
                        ∃ (h : (C.program.lines g').op = AlgOp.lt),
                          recCoordToTuple (enc ((C.program.lines g').wires
                              (Fin.cast (by simp [h]) (1 : Fin 2)))) =
                            recCoordToTuple z := by
                      by_contra hnot
                      simp only [hnot, ↓reduceIte] at hr
                      exact zero_ne_one hr
                    obtain ⟨g', hg', h', ha⟩ := hex
                    obtain rfl := huniqG g' hg'
                    exact (recCoordToTuple_injective n i c (k₀ + 1) ha).symm
                rw [activeGuardSet_eq bounded tbl Fin.elim0 (enc (.gate g)) Fin.elim0 guardRight
                  hiff]
                cases bounded
                · rfl
                · exact @topTwo_eq_self_of_card_le_two _ (recCoordLinearOrder n i c (k₀ + 1)) _
                    (by simp)
              have hS_left : ∀ z : RecCoord n i c (k₀ + 1),
                  activeGuardSet bounded tbl Fin.elim0 (enc (.gate g)) (Fin.snoc Fin.elim0 z)
                    guardLeft = {enc ((C.program.lines g).wires a0)} := by
                intro z
                have hiff : ∀ b, b ∈ ({enc ((C.program.lines g).wires a0)} :
                    Finset (RecCoord n i c (k₀ + 1))) ↔
                    recCoordGuard (enc (.gate g)) b ∧
                      guardLeft.Realize (emptyWeightStructure R n) tbl
                        (bodyEnv Fin.elim0 (enc (.gate g))
                          (Fin.snoc (Fin.snoc Fin.elim0 z) b)) := by
                  intro b
                  simp only [guardLeft, Finset.mem_singleton, hguardEq2 .edgeLeft z b]
                  change _ ↔ _ ∧ recSimTable accept0 C enc .edgeLeft
                    (Fin.append (flatEnc (.gate g)) (recCoordToTuple b)) = 1
                  rw [recSimTable_edgeLeft_append]
                  constructor
                  · rintro rfl
                    refine ⟨hguard g a0 hle, ?_⟩
                    have hex : ∃ g' : Fin C.size,
                        recCoordToTuple (enc (.gate g')) = flatEnc (.gate g) ∧
                        ∃ (h : (C.program.lines g').op = AlgOp.lt),
                          recCoordToTuple (enc ((C.program.lines g').wires
                              (Fin.cast (by simp [h]) (0 : Fin 2)))) =
                            recCoordToTuple (enc ((C.program.lines g).wires a0)) :=
                      ⟨g, rfl, hop, rfl⟩
                    simp [hex]
                  · rintro ⟨_, hl⟩
                    have hex : ∃ g' : Fin C.size,
                        recCoordToTuple (enc (.gate g')) = flatEnc (.gate g) ∧
                        ∃ (h : (C.program.lines g').op = AlgOp.lt),
                          recCoordToTuple (enc ((C.program.lines g').wires
                              (Fin.cast (by simp [h]) (0 : Fin 2)))) =
                            recCoordToTuple b := by
                      by_contra hnot
                      simp only [hnot, ↓reduceIte] at hl
                      exact zero_ne_one hl
                    obtain ⟨g', hg', h', ha⟩ := hex
                    obtain rfl := huniqG g' hg'
                    exact (recCoordToTuple_injective n i c (k₀ + 1) ha).symm
                rw [activeGuardSet_eq bounded tbl Fin.elim0 (enc (.gate g)) (Fin.snoc Fin.elim0 z)
                  guardLeft hiff]
                cases bounded
                · rfl
                · exact @topTwo_eq_self_of_card_le_two _ (recCoordLinearOrder n i c (k₀ + 1)) _
                    (by simp)
              simp only [recBody, GFRBodyTerm.eval_add, GFRBodyTerm.eval_mul, GFRBodyTerm.eval_base,
                GFRBodyTerm.eval_guardedAgg, NumTerm.eval_auxApp, sumAuxInterp_inl, hvarY0,
                hadd0, hmul0, hlt1, hinp0, hconst0, zero_mul, one_mul, zero_add, add_zero,
                hS_right, evalAgg_sum, Finset.sum_singleton, hS_left]
              have h0eval : ltBody.eval x tbl (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0
                  (enc (.gate g))
                  (gfrRecVal recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0)
                  (Fin.snoc (Fin.snoc Fin.elim0 (enc ((C.program.lines g).wires a1)))
                    (enc ((C.program.lines g).wires a0))) =
                  @ite R (C.program.trace (algInterpretation R) x ((C.program.lines g).wires a0) <
                    C.program.trace (algInterpretation R) x ((C.program.lines g).wires a1))
                    (Classical.propDecidable _) 1 0 := by
                have hv0 := hpredVal a0
                have hv1 := hpredVal a1
                have hs0 : (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1))
                    (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1))
                      Fin.elim0 (enc ((C.program.lines g).wires a1)))
                    (enc ((C.program.lines g).wires a0))) (0 : Fin 2) =
                    enc ((C.program.lines g).wires a1) := by
                  change Fin.snoc (Fin.snoc _ _) _ (Fin.castSucc (Fin.last 0)) = _
                  rw [Fin.snoc_castSucc, Fin.snoc_last]
                have hs1 : (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1))
                    (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1))
                      Fin.elim0 (enc ((C.program.lines g).wires a1)))
                    (enc ((C.program.lines g).wires a0))) (1 : Fin 2) =
                    enc ((C.program.lines g).wires a0) := by
                  change Fin.snoc _ _ (Fin.last 1) = _
                  exact Fin.snoc_last _ _
                dsimp only [ltBody]
                split
                · simp only [GFRBodyTerm.eval_cmpLt, GFRBodyTerm.eval_recCall, hs0, hs1, hv0, hv1]
                  split_ifs <;> rfl
                · next hc =>
                  have _ : IsOrderedAddMonoid R := hcmp.resolve_left (by simp [hc])
                  simp only [GFRBodyTerm.eval_sign, GFRBodyTerm.eval_add, GFRBodyTerm.eval_mul,
                    GFRBodyTerm.eval_base, GFRBodyTerm.eval_recCall, NumTerm.eval_const, hs0, hs1,
                    hv0, hv1, neg_one_mul, ← sub_eq_add_neg, signFromOrder_eq_orderSign]
                  by_cases hlt : C.program.trace (algInterpretation R) x
                      ((C.program.lines g).wires a0) <
                      C.program.trace (algInterpretation R) x ((C.program.lines g).wires a1)
                  · rw [orderSign_of_pos (sub_pos.mpr hlt)]; simp [hlt]
                  · rw [orderSign_of_not_pos (by intro h; exact hlt (sub_pos.mp h))]; simp [hlt]
              rw [h0eval, Program.trace_gate]
              have hltEval : ∀ (l : Line (algSignature R) n C.size) (h : l.op = AlgOp.lt),
                  algInterpretation R l.op (fun a => C.program.trace (algInterpretation R) x
                    (l.wires a)) =
                  @ite R (C.program.trace (algInterpretation R) x
                      (l.wires (Fin.cast (by simp [h]) (0 : Fin 2))) <
                    C.program.trace (algInterpretation R) x
                      (l.wires (Fin.cast (by simp [h]) (1 : Fin 2))))
                    (Classical.propDecidable _) 1 0 := by
                rintro ⟨op, ws⟩ h
                simp only at h; subst h
                rw [algInterpretation_lt]; simp only [Fin.cast_refl, id_eq]; split_ifs <;> rfl
              exact (hltEval (C.program.lines g) hop).symm
      let h0 : Fin n := ⟨0, by omega⟩
      let h1 : Fin n := ⟨1, by omega⟩
      have hEmptyFalse : ∀ aux, ¬ isEmpty.Realize (circuitStructure x) aux Fin.elim0 := fun _ => by
        simp only [isEmpty, FOFormula.realize_not, FOFormula.realize_ex, FOFormula.realize_idxEq,
          not_not]
        exact ⟨h0, trivial⟩
      have hOneFalse : ∀ aux, ¬ isOne.Realize (circuitStructure x) aux Fin.elim0 := fun _ => by
        rw [FOFormula.realize_and, FOFormula.realize_not]
        rintro ⟨-, hnotLt⟩
        apply hnotLt
        rw [FOFormula.realize_ex]; refine ⟨h0, ?_⟩
        rw [FOFormula.realize_ex]; refine ⟨h1, ?_⟩
        simp only [FOFormula.realize_idxLt, IndexTerm.eval_var]
        exact Fin.mk_lt_mk.mpr (by omega)
      simp only [ψ, FOFormula.realize_or, FOFormula.realize_and, FOFormula.realize_not, hEmptyFalse,
        hOneFalse, false_and, not_false_eq_true, and_self, true_and, false_or, geTwoClause,
        FOFormula.realize_numEq, NumTerm.eval_sum, NumTerm.eval_mul, NumTerm.eval_auxApp,
        NumTerm.eval_const, sumAuxInterp_inl, sumAuxInterp_inr, recSym, ars1, consDynInterp_zero,
        IndexTerm.eval_var, varOut]
      have hsumOut : (∑ tup : Fin ar → Fin n,
          tbl .isOut (fun j => Fin.append Fin.elim0 tup (Fin.natAdd 0 j)) *
            gfrRecFun recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0)
              ((fun j => Fin.append Fin.elim0 tup (Fin.natAdd 0 j)) ∘
                Fin.cast (Nat.zero_add ar))) =
          C.eval (algInterpretation R) x 0 := by
        have hsimpTup : ∀ tup : Fin ar → Fin n,
            (fun j => Fin.append Fin.elim0 tup (Fin.natAdd 0 j)) = tup := fun tup => by
          funext j; exact Fin.append_right Fin.elim0 tup j
        simp only [hsimpTup]
        rw [Finset.sum_eq_single (recCoordToTuple (enc (C.outputs 0)))]
        · have hisOut : tbl .isOut (recCoordToTuple (enc (C.outputs 0))) = 1 := by
            simp [tbl, recSimTable]
          rw [hisOut, one_mul]
          have hfun : gfrRecFun recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0)
              (recCoordToTuple (enc (C.outputs 0)) ∘ Fin.cast (Nat.zero_add ar)) =
              gfrRecVal recBody x tbl (fun {_} (d : DynAux [] _) => d.1.elim0)
                Fin.elim0 (enc (C.outputs 0)) := by
            rw [gfrRecFun_apply]
            have h0eq : (fun j : Fin 0 => (recCoordToTuple (enc (C.outputs 0)) ∘
                Fin.cast (Nat.zero_add ar)) (Fin.castAdd ar j)) = Fin.elim0 :=
              funext fun j => j.elim0
            have h1eq : (fun j : Fin ar => (recCoordToTuple (enc (C.outputs 0)) ∘
                Fin.cast (Nat.zero_add ar)) (Fin.natAdd 0 j)) =
                recCoordToTuple (enc (C.outputs 0)) := by
              funext j; simp
            rw [h0eq, h1eq, tupleToRecCoord_recCoordToTuple]
          rw [hfun]
          exact hrecTrace _ (C.outputs 0) rfl (C.outputDepths_le_depth 0)
        · intro tup _ hne
          have hisOut : tbl .isOut tup = 0 := by simp [tbl, recSimTable, hne.symm]
          rw [hisOut, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsumOut]
      have hdecX := decidesSlice_iff.mp hdec x
      rw [← Language.slice_eq_true_iff]
      cases hslice : S.slice n x
      · rw [hslice] at hdecX; simp [hdecX, zero_ne_one]
      · rw [hslice] at hdecX; simpa using hdecX

/-- **Theorem 4.18 (Step 1)** (`arxiv_ringcircs.tex:1471-1600`):
`AC^i_R ⊆ FO_R[Arb_R] + SUM_R + PROD_R + GFR^i` for every `i : ℕ`. -/
theorem ac_subset_gfr {R : Type u} [CommRing R] [IsDomain R] [Infinite R] [LinearOrder R]
    {flags : TermFlags} (hsum : flags.hasSum = true) (hprod : flags.hasProd = true)
    (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R) (i : ℕ) :
    ACRing R i ⊆ GFRClass R (Arb R) flags i false := by
  intro S hS
  cases i with
  | zero =>
    exact foRingExt_subset_gfrClass (Arb R) flags 0 false
      (ac0_subset_foArb_sum_prod hsum hprod hcmp hS)
  | succ i' =>
    exact circuit_subset_gfr_pos hsum hcmp (Nat.succ_pos i') false hS

/-- **Theorem 4.18 (Step 2)** (`arxiv_ringcircs.tex:1602-1604`):
`NC^i_R ⊆ FO_R[Arb_R] + SUM_R + PROD_R + GFR^i_bound` for every `i : ℕ`. -/
theorem nc_subset_gfr_bound {R : Type u} [CommRing R] [IsDomain R] [Infinite R] [LinearOrder R]
    {flags : TermFlags} (hsum : flags.hasSum = true) (hprod : flags.hasProd = true)
    (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R) (i : ℕ) :
    NCRing R i ⊆ GFRClass R (Arb R) flags i true := by
  intro S hS
  cases i with
  | zero =>
    exact foRingExt_subset_gfrClass (Arb R) flags 0 true
      (ac0_subset_foArb_sum_prod hsum hprod hcmp (NC_subset_AC R 0 hS))
  | succ i' =>
    exact circuit_subset_gfr_pos hsum hcmp (Nat.succ_pos i') true hS

/-! ## Headline Theorem 4.18 -/

/-- **Theorem 4.18(1)** (`arxiv_ringcircs.tex:1455-1461`): for every infinite integral domain `R`
with a translation-invariant linear order (`[IsOrderedAddMonoid R]`) and every `i : ℕ`,
`AC^i_R = FO_R[Arb_R] + SUM_R + PROD_R + GFR^i`. -/
theorem ac_eq_gfr (R : Type u) [CommRing R] [IsDomain R] [Infinite R] [LinearOrder R]
    [IsOrderedAddMonoid R] (i : ℕ) :
    ACRing R i = GFRClass R (Arb R) foSumProdFlags i false :=
  Set.Subset.antisymm
    (ac_subset_gfr rfl rfl (Or.inr inferInstance) i)
    (gfr_subset_ac (Arb R) rfl i)

/-- **Theorem 4.18(1) (general linear order variant)**: over any infinite integral domain `R` with
an arbitrary linear order `[LinearOrder R]`, `AC^i_R = FO_{R, <}[Arb_R] + SUM_R + PROD_R + GFR^i`
for every `i : ℕ`. -/
theorem ac_eq_gfr_cmp (R : Type u) [CommRing R] [IsDomain R] [Infinite R] [LinearOrder R]
    (i : ℕ) :
    ACRing R i = GFRClass R (Arb R) foSumProdCmpFlags i false :=
  Set.Subset.antisymm
    (ac_subset_gfr rfl rfl (Or.inl rfl) i)
    (gfr_subset_ac (Arb R) rfl i)

/-- **Theorem 4.18(2)** (`arxiv_ringcircs.tex:1455-1461`, repaired for `i ≥ 1`): for every infinite
integral domain `R` with `[IsOrderedAddMonoid R]` and every `i ≥ 1`,
`NC^i_R = FO_R[Arb_R] + SUM_R + PROD_R + GFR^i_bound`. (See `nc0_ne_gfr_bound_zero` below for the
`i = 0` separation.) -/
theorem nc_eq_gfr_bound (R : Type u) [CommRing R] [IsDomain R] [Infinite R] [LinearOrder R]
    [IsOrderedAddMonoid R] {i : ℕ} (hi : 1 ≤ i) :
    NCRing R i = GFRClass R (Arb R) foSumProdFlags i true :=
  Set.Subset.antisymm
    (nc_subset_gfr_bound rfl rfl (Or.inr inferInstance) i)
    (gfr_bound_subset_nc (Arb R) rfl hi)

/-- **Theorem 4.18(2) (general linear order variant, `i ≥ 1`)**: over any infinite integral domain
`R` with `[LinearOrder R]` and every `i ≥ 1`,
`NC^i_R = FO_{R, <}[Arb_R] + SUM_R + PROD_R + GFR^i_bound`. -/
theorem nc_eq_gfr_bound_cmp (R : Type u) [CommRing R] [IsDomain R] [Infinite R] [LinearOrder R]
    {i : ℕ} (hi : 1 ≤ i) :
    NCRing R i = GFRClass R (Arb R) foSumProdCmpFlags i true :=
  Set.Subset.antisymm
    (nc_subset_gfr_bound rfl rfl (Or.inl rfl) i)
    (gfr_bound_subset_nc (Arb R) rfl hi)

/-! ## Separation at `i = 0` for `NC^0_R` vs. `FO_R[Arb_R] + SUM_R + PROD_R + GFR^0_bound` -/

/-- The language of input tuples whose entries sum to `0`. -/
def sumZeroLang (R : Type u) [AddCommMonoid R] : Language R :=
  { w : List R | w.sum = 0 }

/-- `sumZeroLang R` is definable in `FO_R[Arb_R] + SUM_R + PROD_R + GFR^0_bound` (in fact already
in `FO_R + SUM_R` with empty auxiliary signature and zero recursion bindings). -/
theorem sumZeroLang_mem_gfr_bound_zero (R : Type u) [CommRing R] [Infinite R]
    [LinearOrder R] {flags : TermFlags} (hsum : flags.hasSum = true) :
    sumZeroLang R ∈ GFRClass R (Arb R) flags 0 true := by
  let φ : GFRSentence R (fun _ => Empty) flags 0 true :=
    .fo (.numEq (.sum hsum 1 (.weightApp (k := 1) () fun _ => .var 0)) (.const 0))
  rw [mem_gfrClass_iff]
  refine ⟨fun _ => Empty, fun _ => inferInstance, 0, fun _ _ => inferInstance, φ, fun n => ?_⟩
  let idxEmb : Fin n ↪ R :=
    ⟨fun j => Infinite.natEmbedding R j.1, fun _ _ hij =>
      Fin.ext ((Infinite.natEmbedding R).injective hij)⟩
  refine ⟨idxEmb, (fun {_} (e : Empty) => nomatch e),
    (fun {_} (e : Empty) => nomatch e), fun x => ?_⟩
  change (List.ofFn x).sum = 0 ↔ _
  simp only [φ, GFRFormula.realize_fo, FOFormula.realize_numEq,
    NumTerm.eval_sum, NumTerm.eval_weightApp, NumTerm.eval_const,
    IndexTerm.eval_var]
  have hsumEq : (∑ tup : Fin 1 → Fin n, x (Fin.append Fin.elim0 tup 0)) = ∑ j : Fin n, x j := by
    let e : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  rw [hsumEq, List.sum_ofFn]

/-- `sumZeroLang R` does NOT lie in `NC^0_R` over any nontrivial commutative ring `R`: every
fan-in-2 circuit of constant depth `≤ D` depends on at most `2 ^ D` inputs. -/
theorem sumZeroLang_notMem_nc0 (R : Type u) [CommRing R] [IsDomain R] [LT R] :
    sumZeroLang R ∉ NCRing R 0 := by
  intro hmem
  rw [NCRing_eq_NC, mem_NC_iff] at hmem
  obtain ⟨D, _, _, hC⟩ := hmem
  let n := 2 ^ D + 1
  obtain ⟨C, -, hfan, hdec, hdepth, -⟩ := hC n
  have hd : C.depth ≤ D := by simpa [pow_zero, mul_one] using hdepth
  have hsupp : C.inputSupport.card < n := by
    have h1 := C.card_inputSupport_le_depth hfan
    have h2 : max 1 2 ^ C.depth ≤ 2 ^ D := by
      have : max 1 2 = 2 := by omega
      rw [this]
      exact Nat.pow_le_pow_right (by omega) hd
    omega
  have hnotUniv : C.inputSupport ≠ Finset.univ := by
    intro hEq
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hsupp
    exact lt_irrefl n hsupp
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ∉ C.inputSupport := by
    by_contra hall
    push Not at hall
    exact hnotUniv (Finset.eq_univ_iff_forall.mpr hall)
  let x : Fin n → R := fun _ => 0
  let y : Fin n → R := Function.update x j₀ 1
  have hEvalEq : C.eval (algInterpretation R) x = C.eval (algInterpretation R) y := by
    refine eval_eq_of_eq_on_inputSupport (algInterpretation R) C fun i hi => ?_
    have hne : i ≠ j₀ := fun heq => hj₀ (heq ▸ hi)
    simp [y, hne]
  have hxIn : (sumZeroLang R).slice n x = true := by
    rw [Language.slice_eq_true_iff]
    change (List.ofFn x).sum = 0
    rw [List.sum_ofFn]
    simp [x]
  have hyOut : (sumZeroLang R).slice n y = false := by
    cases h : (sumZeroLang R).slice n y with
    | false => rfl
    | true =>
      rw [Language.slice_eq_true_iff] at h
      change (List.ofFn y).sum = 0 at h
      rw [List.sum_ofFn] at h
      have hsumY : ∑ i : Fin n, y i = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [y]
        · intro i _ hne; simp [y, x, hne]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [hsumY] at h
      exact absurd h one_ne_zero
  have hxEv := decidesSlice_iff.mp hdec x
  have hyEv := decidesSlice_iff.mp hdec y
  rw [hxIn] at hxEv
  rw [hyOut] at hyEv
  simp only [↓reduceIte, Bool.false_eq_true] at hxEv hyEv
  have h01 : (1 : R) = 0 := by rw [← hxEv, hEvalEq, hyEv]
  exact one_ne_zero h01

/-- **Separation witness for Theorem 4.18(2) at `i = 0`**:
`NC^0_R ≠ FO_R[Arb_R] + SUM_R + PROD_R + GFR^0_bound` over every infinite integral domain `R`
with linear order (`arxiv_ringcircs.tex:1459`). -/
theorem nc0_ne_gfr_bound_zero (R : Type u) [CommRing R] [IsDomain R] [Infinite R] [LinearOrder R] :
    NCRing R 0 ≠ GFRClass R (Arb R) foSumProdFlags 0 true := fun hEq =>
  sumZeroLang_notMem_nc0 R (hEq ▸ sumZeroLang_mem_gfr_bound_zero R rfl)

/-- General-order variant of the `i = 0` separation witness for Theorem 4.18(2). -/
theorem nc0_ne_gfr_bound_zero_cmp (R : Type u) [CommRing R] [IsDomain R] [Infinite R]
    [LinearOrder R] :
    NCRing R 0 ≠ GFRClass R (Arb R) foSumProdCmpFlags 0 true := fun hEq =>
  sumZeroLang_notMem_nc0 R (hEq ▸ sumZeroLang_mem_gfr_bound_zero R rfl)

/-- Intended-domain non-vacuity witness for Theorem 4.18 (`ℤ`). -/
theorem int_theorem418_witness (i : ℕ) (hi : 1 ≤ i) :
    ACRing ℤ i = GFRClass ℤ (Arb ℤ) foSumProdFlags i false ∧
    NCRing ℤ i = GFRClass ℤ (Arb ℤ) foSumProdFlags i true ∧
    NCRing ℤ 0 ≠ GFRClass ℤ (Arb ℤ) foSumProdFlags 0 true :=
  ⟨ac_eq_gfr ℤ i, nc_eq_gfr_bound ℤ hi, nc0_ne_gfr_bound_zero ℤ⟩

end

end Papers.arxiv_2302_13764
