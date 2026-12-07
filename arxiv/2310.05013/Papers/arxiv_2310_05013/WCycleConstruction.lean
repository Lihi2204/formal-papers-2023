module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v3), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.BasicOracles
public import Papers.arxiv_2310_05013.Combinatorics

import Mathlib.Tactic.FinCases

/-!
# W-Cycle Recursive Oracle Builders and Queue Consumption

Formalization of the W-cycle recursive circuit constructors from Section 3.2 of `arXiv:2310.05013v3`
(Algorithms 1–2) under standard Lean axioms, defining the queue-popping primitive (`popBoolEq`),
ancilla-prefix `MCX` and all-ancilla `MCZ` gates (`ancillaPrefixMCX`, `allAncillaMCZ`), block and
gate-level recursive subcircuit builders (`uCircuitBlocksBuild`, `uCircuitBuild`, `uCircuit`), and
the full level-`ℓ` W-cycle oracle builders (`wCycleOracleBlocksBuild`, `wCycleOracleBuild`,
`wCycleOracle`), together with exact queue-length formulas bridging to `Combinatorics.lean`.

## Main declarations

- **Queue pop and multi-ancilla control gates**: `popBoolEq`, `ancillaPrefixCtrls`,
  `ancillaPrefixMCX`, `ancillaPrefixMCX_eval_jointKet`, `allAncillaMCZ`,
  `allAncillaMCZ_eval_jointKet`.
- **Block representation and sequential threading**: `WCycleBlock`, `WCycleBlock.toGates`,
  `WCycleBlock.isFuncCtrlNot`, `threadBlocks`, `threadBlocks_flatMap`, `threadBlocks_snd`,
  `threadBlocks_countP`, `threadBlocks_qubits_lt`, `threadBlocks_eval_cancel`.
- **Recursive subcircuit and oracle builders**: `uCircuitBlocksBuild`, `uCircuitBlocks`,
  `uCircuitBuild`, `uCircuit`, `wCycleOracleBlocksBuild`, `wCycleOracleBlocks`,
  `wCycleOracleBuild`, `wCycleOracle`, `uCircuitBuild_snd`, `wCycleOracleBuild_snd`.

## Source correspondence

From `main.tex` (`main.tex:729-919`):
- Section 3.2, Algorithm 1 (`\label{alg:Ucircuit}`): `popBoolEq`, `ancillaPrefixMCX`,
  `uCircuitBlocksBuild`, `uCircuitBuild`, `uCircuit`, `uCircuitBuild_snd`.
- Section 3.2, Algorithm 2 (`\label{alg:oraclecircuit}`): `allAncillaMCZ`,
  `wCycleOracleBlocksBuild`, `wCycleOracleBuild`, `wCycleOracle`, `wCycleOracleBuild_snd`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation

/-! ### Equation-Queue Pop, Ancilla-Prefix `MCX`, and All-Ancilla `MCZ` -/

/-- Pop the next Boolean equation from the queue, yielding `0 ≡ 0` when empty. -/
noncomputable def popBoolEq {n : ℕ} (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    MvPolynomial (Fin n) (ZMod 2) × List (MvPolynomial (Fin n) (ZMod 2)) :=
  match eqs with | [] => (0, []) | f :: rest => (f, rest)

theorem popBoolEq_def {n : ℕ} (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    popBoolEq eqs = match eqs with | [] => (0, []) | f :: rest => (f, rest) := by rfl

@[simp] theorem popBoolEq_nil {n : ℕ} :
    popBoolEq ([] : List (MvPolynomial (Fin n) (ZMod 2))) = (0, []) := by rfl

@[simp] theorem popBoolEq_cons {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (rest : List (MvPolynomial (Fin n) (ZMod 2))) : popBoolEq (f :: rest) = (f, rest) := by rfl

@[simp] theorem popBoolEq_snd {n : ℕ} (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (popBoolEq eqs).2 = eqs.drop 1 := by cases eqs <;> rfl

theorem evalBoolPoly_popBoolEq_fst_eq_zero_iff {n : ℕ}
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (x : Fin n → Bool) :
    evalBoolPoly (popBoolEq eqs).1 x = 0 ↔ ∀ f ∈ eqs.take 1, evalBoolPoly f x = 0 := by
  cases eqs <;> simp

/-- Ancilla control qubit set `{Fin.natAdd n i | i < k - 1}` for `ancillaPrefixMCX`. -/
def ancillaPrefixCtrls (n m k : ℕ) : Finset (Fin (n + m)) :=
  (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k - 1).map
    ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩

theorem ancillaPrefixCtrls_def (n m k : ℕ) :
    ancillaPrefixCtrls n m k =
      (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k - 1).map
        ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩ := by rfl

@[simp] theorem mem_ancillaPrefixCtrls (n m k : ℕ) (q : Fin (n + m)) :
    q ∈ ancillaPrefixCtrls n m k ↔ ∃ i : Fin m, (i : ℕ) < k - 1 ∧ Fin.natAdd n i = q := by
  simp [ancillaPrefixCtrls_def]

theorem natAdd_pred_notMem_ancillaPrefixCtrls (n m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    Fin.natAdd n ⟨k - 1, by omega⟩ ∉ ancillaPrefixCtrls n m k := by
  rw [mem_ancillaPrefixCtrls]; rintro ⟨i, hi, heq⟩
  have hval := congrArg Fin.val (Fin.natAdd_injective m n heq); dsimp at hval; omega

/-- Multi-controlled `NOT` gate controlling from ancilla wires `0, …, k - 2` to ancilla wire
`k - 1`. -/
def ancillaPrefixMCX (n m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) : OracleGate (n + m) :=
  OracleGate.mcx (ancillaPrefixCtrls n m k) (Fin.natAdd n ⟨k - 1, by omega⟩)
    (natAdd_pred_notMem_ancillaPrefixCtrls n m k hk2 hkm)

theorem ancillaPrefixMCX_def (n m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    ancillaPrefixMCX n m k hk2 hkm =
      OracleGate.mcx (ancillaPrefixCtrls n m k) (Fin.natAdd n ⟨k - 1, by omega⟩)
        (natAdd_pred_notMem_ancillaPrefixCtrls n m k hk2 hkm) := by rfl

theorem ancillaPrefixMCX_qubits_lt (n m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    ∀ q ∈ (ancillaPrefixMCX n m k hk2 hkm).qubits, (q : ℕ) < n + k := by
  intro q hq
  rw [ancillaPrefixMCX_def, OracleGate.qubits_mcx, Finset.mem_insert, mem_ancillaPrefixCtrls] at hq
  rcases hq with rfl | ⟨i, hi, rfl⟩ <;> simp <;> omega

theorem ancillaPrefixMCX_ctrls_ne_empty (n m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    ancillaPrefixCtrls n m k ≠ ∅ := by
  rw [← Finset.nonempty_iff_ne_empty]
  exact ⟨Fin.natAdd n ⟨0, by omega⟩, (mem_ancillaPrefixCtrls n m k _).mpr
    ⟨⟨0, by omega⟩, by simp; omega, rfl⟩⟩

private lemma bitFlip_natAdd_append {n m : ℕ} (targ : Fin m) (x : Fin n → Bool)
    (a : Fin m → Bool) :
    bitFlip (Fin.natAdd n targ) (Fin.append x a) = Fin.append x (bitFlip targ a) := by
  ext k; by_cases hk : (k : ℕ) < n
  · have hne : k ≠ Fin.natAdd n targ := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega
    rw [bitFlip_ne _ hne, show k = Fin.castAdd m ⟨k, hk⟩ from rfl, Fin.append_left,
      Fin.append_left]
  · rw [show k = Fin.natAdd n ⟨k - n, by omega⟩ from Fin.ext (by simp; omega)]
    by_cases hj : (⟨(k : ℕ) - n, by omega⟩ : Fin m) = targ
    · rw [hj, bitFlip_same, Fin.append_right, Fin.append_right, bitFlip_same]
    · have hne : Fin.natAdd n (⟨(k : ℕ) - n, by omega⟩ : Fin m) ≠ Fin.natAdd n targ :=
        fun h ↦ hj (Fin.natAdd_injective m n h)
      rw [bitFlip_ne _ hne, Fin.append_right, Fin.append_right, bitFlip_ne _ hj]

/-- Basis-state action of `ancillaPrefixMCX`: flips ancilla `k - 1` iff ancillae `0, …, k - 2`
are all `true`. -/
@[simp] theorem ancillaPrefixMCX_eval_jointKet (n m k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m)
    (x : Fin n → Bool) (a : Fin m → Bool) :
    (ancillaPrefixMCX n m k hk2 hkm).eval (jointKet x a) =
      jointKet x (if ∀ i : Fin m, (i : ℕ) < k - 1 → a i = true
        then bitFlip ⟨k - 1, by omega⟩ a else a) := by
  rw [ancillaPrefixMCX_def, OracleGate.eval_mcx, jointKet_def, mcxGate_ket]
  have hcond : (∀ c ∈ ancillaPrefixCtrls n m k, Fin.append x a c = true) ↔
      ∀ i : Fin m, (i : ℕ) < k - 1 → a i = true := by
    simp only [mem_ancillaPrefixCtrls]
    exact ⟨fun h i hi ↦ by simpa [Fin.append_right] using h (Fin.natAdd n i) ⟨i, hi, rfl⟩,
      fun h c ⟨i, hi, hc⟩ ↦ by subst hc; simpa [Fin.append_right] using h i hi⟩
  simp only [hcond, bitFlip_natAdd_append, ← jointKet_def]; split_ifs <;> rfl

/-- Multi-controlled `Z` gate acting jointly on all `m` ancilla qubits. -/
def allAncillaMCZ (n m : ℕ) : OracleGate (n + m) :=
  OracleGate.mcz (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩)

theorem allAncillaMCZ_def (n m : ℕ) :
    allAncillaMCZ n m =
      OracleGate.mcz (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩) := by rfl

/-- Basis-state action of `allAncillaMCZ`: negates `|x⟩|a⟩` iff every ancilla qubit is `true`. -/
@[simp] theorem allAncillaMCZ_eval_jointKet (n m : ℕ) (x : Fin n → Bool) (a : Fin m → Bool) :
    (allAncillaMCZ n m).eval (jointKet x a) =
      (if ∀ i : Fin m, a i = true then (-1 : ℂ) else 1) • jointKet x a := by
  rw [allAncillaMCZ_def, OracleGate.eval_mcz, jointKet_def, mczGate_ket]
  have hcond : (∀ q ∈ Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩,
      Fin.append x a q = true) ↔ ∀ i : Fin m, a i = true := by simp [Fin.append_right]
  simp only [hcond, ← jointKet_def]; split_ifs <;> simp

/-! ### Block Representation and Sequential Threading Helper -/

/-- Structural block of a W-cycle recursive circuit. -/
inductive WCycleBlock (n m : ℕ) : Type
  | funcCtrlNot (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m)
  | prefixMCX (k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m)
  | allAncillaMCZ
  deriving DecidableEq

/-- Expand a `WCycleBlock` into its elementary `OracleGate` list. -/
noncomputable def WCycleBlock.toGates {n m : ℕ} : WCycleBlock n m → List (OracleGate (n + m))
  | .funcCtrlNot f targ => funcCtrlNotGates n m f targ
  | .prefixMCX k hk2 hkm => [ancillaPrefixMCX n m k hk2 hkm]
  | .allAncillaMCZ => [Papers.arxiv_2310_05013.allAncillaMCZ n m]

theorem WCycleBlock.toGates_def {n m : ℕ} (b : WCycleBlock n m) :
    b.toGates = match b with
      | .funcCtrlNot f targ => funcCtrlNotGates n m f targ
      | .prefixMCX k hk2 hkm => [ancillaPrefixMCX n m k hk2 hkm]
      | .allAncillaMCZ => [Papers.arxiv_2310_05013.allAncillaMCZ n m] := by rfl

@[simp] theorem WCycleBlock.toGates_funcCtrlNot {n m : ℕ}
    (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m) :
    (WCycleBlock.funcCtrlNot f targ).toGates = funcCtrlNotGates n m f targ := by rfl

@[simp] theorem WCycleBlock.toGates_prefixMCX {n m : ℕ} (k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    (WCycleBlock.prefixMCX k hk2 hkm : WCycleBlock n m).toGates =
      [ancillaPrefixMCX n m k hk2 hkm] := by rfl

@[simp] theorem WCycleBlock.toGates_allAncillaMCZ {n m : ℕ} :
    (WCycleBlock.allAncillaMCZ : WCycleBlock n m).toGates =
      [Papers.arxiv_2310_05013.allAncillaMCZ n m] := by rfl

/-- Indicator predicate identifying `funcCtrlNot` blocks. -/
def WCycleBlock.isFuncCtrlNot {n m : ℕ} : WCycleBlock n m → Bool
  | .funcCtrlNot _ _ => true
  | .prefixMCX _ _ _ => false
  | .allAncillaMCZ => false

theorem WCycleBlock.isFuncCtrlNot_def {n m : ℕ} (b : WCycleBlock n m) :
    b.isFuncCtrlNot = match b with
      | .funcCtrlNot _ _ => true | .prefixMCX _ _ _ => false | .allAncillaMCZ => false := by rfl

@[simp] theorem WCycleBlock.isFuncCtrlNot_funcCtrlNot {n m : ℕ}
    (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m) :
    (WCycleBlock.funcCtrlNot f targ).isFuncCtrlNot = true := by rfl

@[simp] theorem WCycleBlock.isFuncCtrlNot_prefixMCX {n m : ℕ} (k : ℕ) (hk2 : 2 ≤ k)
    (hkm : k ≤ m) : (WCycleBlock.prefixMCX k hk2 hkm : WCycleBlock n m).isFuncCtrlNot = false := by
  rfl

@[simp] theorem WCycleBlock.isFuncCtrlNot_allAncillaMCZ {n m : ℕ} :
    (WCycleBlock.allAncillaMCZ : WCycleBlock n m).isFuncCtrlNot = false := by rfl

/-- Thread equation consumption sequentially over `j = N, N - 1, …, 1`, returning forward
segment `(sub_N ++ … ++ sub_1)`, reset segment `(sub_1 ++ … ++ sub_N)`, and remaining queue. -/
def threadBlocks {α : Type*} {n : ℕ} (N : ℕ)
    (step : (j : ℕ) → 1 ≤ j → j ≤ N → List (MvPolynomial (Fin n) (ZMod 2)) →
      List α × List (MvPolynomial (Fin n) (ZMod 2)))
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    List α × List α × List (MvPolynomial (Fin n) (ZMod 2)) :=
  match N with
  | 0 => ([], [], eqs)
  | N + 1 =>
    let (sub, eqs₁) := step (N + 1) (Nat.succ_pos N) le_rfl eqs
    let (fwd, bwd, eqs₂) :=
      threadBlocks N (fun j hj1 hjN e ↦ step j hj1 (Nat.le_succ_of_le hjN) e) eqs₁
    (sub ++ fwd, bwd ++ sub, eqs₂)

@[simp] theorem threadBlocks_zero {α : Type*} {n : ℕ}
    (step : (j : ℕ) → 1 ≤ j → j ≤ 0 → List (MvPolynomial (Fin n) (ZMod 2)) →
      List α × List (MvPolynomial (Fin n) (ZMod 2)))
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    threadBlocks 0 step eqs = ([], [], eqs) := by rfl

theorem threadBlocks_succ {α : Type*} {n : ℕ} (N : ℕ)
    (step : (j : ℕ) → 1 ≤ j → j ≤ N + 1 → List (MvPolynomial (Fin n) (ZMod 2)) →
      List α × List (MvPolynomial (Fin n) (ZMod 2)))
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    threadBlocks (N + 1) step eqs =
      let (sub, eqs₁) := step (N + 1) (Nat.succ_pos N) le_rfl eqs
      let (fwd, bwd, eqs₂) :=
        threadBlocks N (fun j hj1 hjN e ↦ step j hj1 (Nat.le_succ_of_le hjN) e) eqs₁
      (sub ++ fwd, bwd ++ sub, eqs₂) := by rfl

/-- Mapping `List.flatMap f` over each step commutes with `threadBlocks`. -/
theorem threadBlocks_flatMap {α β : Type*} {n : ℕ} (f : α → List β) :
    ∀ (N : ℕ) (step : (j : ℕ) → 1 ≤ j → j ≤ N → List (MvPolynomial (Fin n) (ZMod 2)) →
      List α × List (MvPolynomial (Fin n) (ZMod 2)))
      (eqs : List (MvPolynomial (Fin n) (ZMod 2))),
      let res := threadBlocks N step eqs
      let res' := threadBlocks N (fun j hj1 hjN e ↦
        ((step j hj1 hjN e).1.flatMap f, (step j hj1 hjN e).2)) eqs
      res'.1 = res.1.flatMap f ∧ res'.2.1 = res.2.1.flatMap f ∧ res'.2.2 = res.2.2
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | N + 1, step, eqs => by
    have ih := threadBlocks_flatMap f N
      (fun j hj1 hjN e ↦ step j hj1 (Nat.le_succ_of_le hjN) e)
      (step (N + 1) (Nat.succ_pos N) le_rfl eqs).2
    simp only [threadBlocks_succ, List.flatMap_append]
    exact ⟨by rw [ih.1], by rw [ih.2.1], ih.2.2⟩

/-- If each step `j` drops `cap j` equations from the queue, then `threadBlocks N step eqs` drops
`∑ j ∈ Finset.Icc 1 N, cap j` equations in total. -/
theorem threadBlocks_snd {α : Type*} {n : ℕ} (cap : ℕ → ℕ) :
    ∀ (N : ℕ) (step : (j : ℕ) → 1 ≤ j → j ≤ N → List (MvPolynomial (Fin n) (ZMod 2)) →
      List α × List (MvPolynomial (Fin n) (ZMod 2)))
      (_hstep : ∀ j hj1 hjN e, (step j hj1 hjN e).2 = e.drop (cap j))
      (eqs : List (MvPolynomial (Fin n) (ZMod 2))),
      (threadBlocks N step eqs).2.2 = eqs.drop (∑ j ∈ Finset.Icc 1 N, cap j)
  | 0, _, _, _ => by simp
  | N + 1, step, hstep, eqs => by
    have ih := threadBlocks_snd cap N
      (fun j hj1 hjN e ↦ step j hj1 (Nat.le_succ_of_le hjN) e)
      (fun j hj1 hjN e ↦ hstep j hj1 (Nat.le_succ_of_le hjN) e)
      (step (N + 1) (Nat.succ_pos N) le_rfl eqs).2
    rw [threadBlocks_succ]; dsimp only
    rw [ih, hstep (N + 1) (Nat.succ_pos N) le_rfl eqs, List.drop_drop,
      Finset.sum_Icc_succ_top (by omega), Nat.add_comm]

/-- If each step `j` produces `cnt j` elements satisfying `p`, then both the forward and reset
segments of `threadBlocks N step eqs` contain `∑ j ∈ Finset.Icc 1 N, cnt j` elements satisfying
`p`. -/
theorem threadBlocks_countP {α : Type*} {n : ℕ} (p : α → Bool) (cnt : ℕ → ℕ) :
    ∀ (N : ℕ) (step : (j : ℕ) → 1 ≤ j → j ≤ N → List (MvPolynomial (Fin n) (ZMod 2)) →
      List α × List (MvPolynomial (Fin n) (ZMod 2)))
      (_hstep : ∀ j hj1 hjN e, (step j hj1 hjN e).1.countP p = cnt j)
      (eqs : List (MvPolynomial (Fin n) (ZMod 2))),
      (threadBlocks N step eqs).1.countP p = ∑ j ∈ Finset.Icc 1 N, cnt j ∧
        (threadBlocks N step eqs).2.1.countP p = ∑ j ∈ Finset.Icc 1 N, cnt j
  | 0, _, _, _ => by simp
  | N + 1, step, hstep, eqs => by
    have ih := threadBlocks_countP p cnt N
      (fun j hj1 hjN e ↦ step j hj1 (Nat.le_succ_of_le hjN) e)
      (fun j hj1 hjN e ↦ hstep j hj1 (Nat.le_succ_of_le hjN) e)
      (step (N + 1) (Nat.succ_pos N) le_rfl eqs).2
    rw [threadBlocks_succ]; dsimp only
    rw [List.countP_append, List.countP_append, hstep (N + 1) (Nat.succ_pos N) le_rfl eqs,
      ih.1, ih.2, Finset.sum_Icc_succ_top (by omega)]
    exact ⟨by omega, by omega⟩

/-- Qubit-support upper bound across `threadBlocks`: if step `j` only acts on qubits `< n + j`,
then all gates in both segments act on qubits `< n + N`. -/
theorem threadBlocks_qubits_lt {n m : ℕ} :
    ∀ (N : ℕ) (step : (j : ℕ) → 1 ≤ j → j ≤ N → List (MvPolynomial (Fin n) (ZMod 2)) →
      List (OracleGate (n + m)) × List (MvPolynomial (Fin n) (ZMod 2)))
      (_hstep : ∀ j hj1 hjN e, ∀ g ∈ (step j hj1 hjN e).1, ∀ q ∈ g.qubits, (q : ℕ) < n + j)
      (eqs : List (MvPolynomial (Fin n) (ZMod 2))),
      (∀ g ∈ (threadBlocks N step eqs).1, ∀ q ∈ g.qubits, (q : ℕ) < n + N) ∧
        (∀ g ∈ (threadBlocks N step eqs).2.1, ∀ q ∈ g.qubits, (q : ℕ) < n + N)
  | 0, _, _, _ => by simp
  | N + 1, step, hstep, eqs => by
    have ih := threadBlocks_qubits_lt N
      (fun j hj1 hjN e ↦ step j hj1 (Nat.le_succ_of_le hjN) e)
      (fun j hj1 hjN e g hg q hq ↦ hstep j hj1 (Nat.le_succ_of_le hjN) e g hg q hq)
      (step (N + 1) (Nat.succ_pos N) le_rfl eqs).2
    rw [threadBlocks_succ]; dsimp only
    constructor <;> intro g hg q hq <;> rcases List.mem_append.mp hg with hg | hg
    · exact hstep (N + 1) (Nat.succ_pos N) le_rfl eqs g hg q hq
    · exact Nat.lt_succ_of_lt (ih.1 g hg q hq)
    · exact Nat.lt_succ_of_lt (ih.2 g hg q hq)
    · exact hstep (N + 1) (Nat.succ_pos N) le_rfl eqs g hg q hq

/-- If every step circuit in `threadBlocks` is self-inverse on `QubitSpace (n + m)`, then the
forward and reset segments of `threadBlocks` are mutually inverse. -/
theorem threadBlocks_eval_cancel {n m : ℕ} :
    ∀ (N : ℕ) (step : (j : ℕ) → 1 ≤ j → j ≤ N → List (MvPolynomial (Fin n) (ZMod 2)) →
      List (OracleGate (n + m)) × List (MvPolynomial (Fin n) (ZMod 2)))
      (_hself : ∀ j hj1 hjN e (v : QubitSpace (n + m)),
        evalCircuit (step j hj1 hjN e).1 (evalCircuit (step j hj1 hjN e).1 v) = v)
      (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (v : QubitSpace (n + m)),
      evalCircuit (threadBlocks N step eqs).2.1 (evalCircuit (threadBlocks N step eqs).1 v) = v ∧
        evalCircuit (threadBlocks N step eqs).1 (evalCircuit (threadBlocks N step eqs).2.1 v) = v
  | 0, _, _, _, _ => by simp
  | N + 1, step, hself, eqs, v => by
    have hstep_self := hself (N + 1) (Nat.succ_pos N) le_rfl eqs
    have ih := threadBlocks_eval_cancel N
      (fun j hj1 hjN e ↦ step j hj1 (Nat.le_succ_of_le hjN) e)
      (fun j hj1 hjN e w ↦ hself j hj1 (Nat.le_succ_of_le hjN) e w)
      (step (N + 1) (Nat.succ_pos N) le_rfl eqs).2
    rw [threadBlocks_succ]; dsimp only
    exact ⟨by rw [evalCircuit_append_apply, evalCircuit_append_apply, (ih _).1, hstep_self],
      by rw [evalCircuit_append_apply, evalCircuit_append_apply, hstep_self, (ih _).2]⟩

/-! ### Algorithms 1 and 2: `uCircuit` and `wCycleOracle` -/

/-- Block-level builder for the recursive W-cycle subcircuit `U_k^{(ℓ)}`. -/
noncomputable def uCircuitBlocksBuild (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    List (WCycleBlock n m) × List (MvPolynomial (Fin n) (ZMod 2)) :=
  if _hk0 : k = 0 then if ℓ = 0 then ([], eqs.drop 1) else ([], eqs)
  else if _hℓ0 : ℓ = 0 then
    ([.funcCtrlNot (popBoolEq eqs).1 ⟨k - 1, by omega⟩], (popBoolEq eqs).2)
  else if _hk1 : k = 1 then ([.funcCtrlNot (popBoolEq eqs).1 ⟨0, by omega⟩], (popBoolEq eqs).2)
  else if _hgt : ℓ > k then uCircuitBlocksBuild n m k k hkm eqs
  else
    let res := threadBlocks (k - 1)
      (fun j _ hj e ↦ uCircuitBlocksBuild n m (ℓ - 1) j (by omega) e) eqs
    (res.1 ++ [.prefixMCX k (by omega) hkm] ++ res.2.1, res.2.2)
termination_by (k, ℓ)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

/-- Block list of `U_k^{(ℓ)}`. -/
noncomputable def uCircuitBlocks (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) : List (WCycleBlock n m) :=
  (uCircuitBlocksBuild n m ℓ k hkm eqs).1

theorem uCircuitBlocks_def (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBlocks n m ℓ k hkm eqs = (uCircuitBlocksBuild n m ℓ k hkm eqs).1 := by rfl

/-- Gate-level builder for the recursive W-cycle subcircuit `U_k^{(ℓ)}`. -/
noncomputable def uCircuitBuild (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    List (OracleGate (n + m)) × List (MvPolynomial (Fin n) (ZMod 2)) :=
  let res := uCircuitBlocksBuild n m ℓ k hkm eqs
  (res.1.flatMap WCycleBlock.toGates, res.2)

theorem uCircuitBuild_def (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBuild n m ℓ k hkm eqs =
      ((uCircuitBlocksBuild n m ℓ k hkm eqs).1.flatMap WCycleBlock.toGates,
        (uCircuitBlocksBuild n m ℓ k hkm eqs).2) := by rfl

/-- Quantum gate list implementing `U_k^{(ℓ)}` on `QubitSpace (n + m)`. -/
noncomputable def uCircuit (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) : List (OracleGate (n + m)) :=
  (uCircuitBuild n m ℓ k hkm eqs).1

theorem uCircuit_def (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuit n m ℓ k hkm eqs = (uCircuitBuild n m ℓ k hkm eqs).1 := by rfl

theorem uCircuit_eq_flatMap_uCircuitBlocks (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuit n m ℓ k hkm eqs = (uCircuitBlocks n m ℓ k hkm eqs).flatMap WCycleBlock.toGates := by
  rfl

@[simp] theorem uCircuitBlocksBuild_zero_right (n m ℓ : ℕ) (h0m : 0 ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBlocksBuild n m ℓ 0 h0m eqs = if ℓ = 0 then ([], eqs.drop 1) else ([], eqs) := by
  rw [uCircuitBlocksBuild]; simp only [↓reduceDIte]

@[simp] theorem uCircuitBlocksBuild_zero_left (n m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBlocksBuild n m 0 k hkm eqs =
      ([.funcCtrlNot (popBoolEq eqs).1 ⟨k - 1, by omega⟩], (popBoolEq eqs).2) := by
  rw [uCircuitBlocksBuild]; simp [show k ≠ 0 by omega]

@[simp] theorem uCircuitBlocksBuild_succ_one (n m ℓ : ℕ) (h1m : 1 ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBlocksBuild n m (ℓ + 1) 1 h1m eqs =
      ([.funcCtrlNot (popBoolEq eqs).1 ⟨0, by omega⟩], (popBoolEq eqs).2) := by
  rw [uCircuitBlocksBuild]; simp

theorem uCircuitBlocksBuild_of_gt (n m ℓ k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (hgt : ℓ > k)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBlocksBuild n m ℓ k hkm eqs = uCircuitBlocksBuild n m k k hkm eqs := by
  rw [uCircuitBlocksBuild]
  simp [show k ≠ 0 by omega, show ℓ ≠ 0 by omega, show k ≠ 1 by omega, hgt]

theorem uCircuitBlocksBuild_rec (n m ℓ k : ℕ) (hℓ : 1 ≤ ℓ) (hk : 2 ≤ k) (hle : ℓ ≤ k)
    (hkm : k ≤ m) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBlocksBuild n m ℓ k hkm eqs =
      let res := threadBlocks (k - 1)
        (fun j _ hj e ↦ uCircuitBlocksBuild n m (ℓ - 1) j (by omega) e) eqs
      (res.1 ++ [.prefixMCX k (by omega) hkm] ++ res.2.1, res.2.2) := by
  rw [uCircuitBlocksBuild]
  simp [show k ≠ 0 by omega, show ℓ ≠ 0 by omega, show k ≠ 1 by omega, show ¬ ℓ > k by omega]

@[simp] theorem uCircuitBuild_zero_right (n m ℓ : ℕ) (h0m : 0 ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBuild n m ℓ 0 h0m eqs = if ℓ = 0 then ([], eqs.drop 1) else ([], eqs) := by
  rw [uCircuitBuild_def, uCircuitBlocksBuild_zero_right]; split_ifs <;> simp

@[simp] theorem uCircuitBuild_zero_left (n m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBuild n m 0 k hkm eqs =
      (funcCtrlNotGates n m (popBoolEq eqs).1 ⟨k - 1, by omega⟩, (popBoolEq eqs).2) := by
  rw [uCircuitBuild_def, uCircuitBlocksBuild_zero_left n m k hk hkm eqs]; simp

theorem uCircuitBuild_zero_left_succ (n m k : ℕ) (hkm : k + 1 ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBuild n m 0 (k + 1) hkm eqs =
      (funcCtrlNotGates n m (popBoolEq eqs).1 ⟨k, by omega⟩, (popBoolEq eqs).2) :=
  uCircuitBuild_zero_left n m (k + 1) (Nat.succ_pos k) hkm eqs

@[simp] theorem uCircuitBuild_succ_one (n m ℓ : ℕ) (h1m : 1 ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBuild n m (ℓ + 1) 1 h1m eqs =
      (funcCtrlNotGates n m (popBoolEq eqs).1 ⟨0, by omega⟩, (popBoolEq eqs).2) := by
  rw [uCircuitBuild_def, uCircuitBlocksBuild_succ_one]; simp

theorem uCircuitBuild_of_gt (n m ℓ k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (hgt : ℓ > k)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBuild n m ℓ k hkm eqs = uCircuitBuild n m k k hkm eqs := by
  rw [uCircuitBuild_def, uCircuitBlocksBuild_of_gt n m ℓ k hk hkm hgt eqs, ← uCircuitBuild_def]

theorem uCircuitBuild_rec (n m ℓ k : ℕ) (hℓ : 1 ≤ ℓ) (hk : 2 ≤ k) (hle : ℓ ≤ k)
    (hkm : k ≤ m) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuitBuild n m ℓ k hkm eqs =
      let res := threadBlocks (k - 1)
        (fun j _ hj e ↦ uCircuitBuild n m (ℓ - 1) j (by omega) e) eqs
      (res.1 ++ [ancillaPrefixMCX n m k hk hkm] ++ res.2.1, res.2.2) := by
  rw [uCircuitBuild_def, uCircuitBlocksBuild_rec n m ℓ k hℓ hk hle hkm eqs]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    WCycleBlock.toGates_prefixMCX, List.append_nil]
  have hfm := threadBlocks_flatMap (WCycleBlock.toGates (n := n) (m := m)) (k - 1)
    (fun j _ hj e ↦ uCircuitBlocksBuild n m (ℓ - 1) j (by omega) e) eqs
  dsimp only at hfm ⊢; simp only [uCircuitBuild_def, ← hfm.1, ← hfm.2.1, hfm.2.2]

/-- Block-level builder for the W-cycle recursive oracle circuit. -/
noncomputable def wCycleOracleBlocksBuild (n m ℓ : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    List (WCycleBlock n m) × List (MvPolynomial (Fin n) (ZMod 2)) :=
  match ℓ with
  | 0 => ([], eqs)
  | ℓ + 1 =>
    let res := threadBlocks m (fun j _ hj e ↦ uCircuitBlocksBuild n m ℓ j hj e) eqs
    (res.1 ++ [.allAncillaMCZ] ++ res.2.1, res.2.2)

/-- Block list of the level-`ℓ` W-cycle recursive oracle circuit on `m` ancilla qubits. -/
noncomputable def wCycleOracleBlocks (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    List (WCycleBlock n m) :=
  (wCycleOracleBlocksBuild n m ℓ eqs).1

theorem wCycleOracleBlocks_def (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracleBlocks n m ℓ eqs = (wCycleOracleBlocksBuild n m ℓ eqs).1 := by rfl

@[simp] theorem wCycleOracleBlocksBuild_zero (n m : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracleBlocksBuild n m 0 eqs = ([], eqs) := by rfl

theorem wCycleOracleBlocksBuild_succ (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracleBlocksBuild n m (ℓ + 1) eqs =
      let res := threadBlocks m (fun j _ hj e ↦ uCircuitBlocksBuild n m ℓ j hj e) eqs
      (res.1 ++ [.allAncillaMCZ] ++ res.2.1, res.2.2) := by rfl

/-- Gate-level builder for the level-`ℓ` W-cycle recursive oracle circuit. -/
noncomputable def wCycleOracleBuild (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    List (OracleGate (n + m)) × List (MvPolynomial (Fin n) (ZMod 2)) :=
  let res := wCycleOracleBlocksBuild n m ℓ eqs
  (res.1.flatMap WCycleBlock.toGates, res.2)

theorem wCycleOracleBuild_def (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracleBuild n m ℓ eqs =
      ((wCycleOracleBlocksBuild n m ℓ eqs).1.flatMap WCycleBlock.toGates,
        (wCycleOracleBlocksBuild n m ℓ eqs).2) := by rfl

/-- Quantum gate list implementing the level-`ℓ` W-cycle recursive oracle circuit on
`QubitSpace (n + m)`. -/
noncomputable def wCycleOracle (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    List (OracleGate (n + m)) :=
  (wCycleOracleBuild n m ℓ eqs).1

theorem wCycleOracle_def (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracle n m ℓ eqs = (wCycleOracleBuild n m ℓ eqs).1 := by rfl

theorem wCycleOracle_eq_flatMap_wCycleOracleBlocks (n m ℓ : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracle n m ℓ eqs = (wCycleOracleBlocks n m ℓ eqs).flatMap WCycleBlock.toGates := by rfl

@[simp] theorem wCycleOracleBuild_zero (n m : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracleBuild n m 0 eqs = ([], eqs) := by simp [wCycleOracleBuild_def]

theorem wCycleOracleBuild_succ (n m ℓ : ℕ) (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    wCycleOracleBuild n m (ℓ + 1) eqs =
      let res := threadBlocks m (fun j _ hj e ↦ uCircuitBuild n m ℓ j hj e) eqs
      (res.1 ++ [allAncillaMCZ n m] ++ res.2.1, res.2.2) := by
  rw [wCycleOracleBuild_def, wCycleOracleBlocksBuild_succ]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    WCycleBlock.toGates_allAncillaMCZ, List.append_nil]
  have hfm := threadBlocks_flatMap (WCycleBlock.toGates (n := n) (m := m)) m
    (fun j _ hj e ↦ uCircuitBlocksBuild n m ℓ j hj e) eqs
  dsimp only at hfm ⊢; simp only [uCircuitBuild_def, ← hfm.1, ← hfm.2.1, hfm.2.2]

/-! ### Queue Consumption Bridge (`uCapacity` and `oracleCapacity`) -/

theorem uCircuitBlocksBuild_snd (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (uCircuitBlocksBuild n m ℓ k hkm eqs).2 = eqs.drop (uCapacity ℓ k) := by
  induction k using Nat.strong_induction_on generalizing ℓ eqs with
  | ind k ihk =>
    induction ℓ using Nat.strong_induction_on generalizing eqs with
    | ind ℓ ihℓ =>
      by_cases hk0 : k = 0
      · subst hk0; rw [uCircuitBlocksBuild_zero_right]; cases ℓ <;> simp
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0; rw [uCircuitBlocksBuild_zero_left n m k (by omega) hkm eqs]; simp
        · by_cases hk1 : k = 1
          · subst hk1
            obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
            rw [uCircuitBlocksBuild_succ_one]; simp
          · by_cases hgt : ℓ > k
            · rw [uCircuitBlocksBuild_of_gt n m ℓ k (by omega) hkm hgt eqs,
                ihℓ k hgt eqs, uCapacity_of_gt (by omega) hgt]
            · rw [uCircuitBlocksBuild_rec n m ℓ k (by omega) (by omega) (by omega) hkm eqs]
              dsimp only
              rw [threadBlocks_snd (uCapacity (ℓ - 1)) (k - 1) _
                (fun j _ hj e ↦ ihk j (by omega) (ℓ - 1) (by omega) e) eqs]
              rcases eq_or_lt_of_le (show 1 ≤ ℓ by omega) with rfl | hℓ2
              · have hsum1 : ∑ j ∈ Finset.Icc 1 (k - 1), uCapacity 0 j = k - 1 := by simp
                rw [uCapacity_one_of_two_le (by omega), hsum1]
              · rw [uCapacity_rec hℓ2 (by omega)]

/-- Remaining equation queue after constructing `uCircuitBuild n m ℓ k hkm eqs` is
`eqs.drop (uCapacity ℓ k)`. -/
theorem uCircuitBuild_snd (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (uCircuitBuild n m ℓ k hkm eqs).2 = eqs.drop (uCapacity ℓ k) := by
  rw [uCircuitBuild_def, uCircuitBlocksBuild_snd]

theorem wCycleOracleBlocksBuild_snd (n m ℓ : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (wCycleOracleBlocksBuild n m ℓ eqs).2 = eqs.drop (oracleCapacity ℓ m) := by
  cases ℓ with
  | zero => simp [wCycleOracleBlocksBuild]
  | succ ℓ =>
    rw [wCycleOracleBlocksBuild]; dsimp only
    rw [threadBlocks_snd (uCapacity ℓ) m _
      (fun j _ hj e ↦ uCircuitBlocksBuild_snd n m ℓ j hj e) eqs, oracleCapacity_succ]

/-- Remaining equation queue after constructing `wCycleOracleBuild n m ℓ eqs` is
`eqs.drop (oracleCapacity ℓ m)`. -/
theorem wCycleOracleBuild_snd (n m ℓ : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (wCycleOracleBuild n m ℓ eqs).2 = eqs.drop (oracleCapacity ℓ m) := by
  rw [wCycleOracleBuild_def, wCycleOracleBlocksBuild_snd]

end Papers.arxiv_2310_05013
