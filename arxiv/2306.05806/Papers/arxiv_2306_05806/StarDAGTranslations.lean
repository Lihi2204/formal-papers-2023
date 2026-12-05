module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.Expressiveness
public import Papers.arxiv_2306_05806.RPCTLAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Data.List.GetD

/-!
# Linear-Size Formula DAG Encodings and Translations (Theorem 2 Semantics)

This module defines the multi-tape binary encodings `encStarDAGNode` and `encPCTLStarDAG` of
subformula-shared `PCTL*(◇,□)` / `rPCTL*` formula DAGs (matching `|φ| = |cl(φ)| + max |λ|` at
`main.tex:329`), together with the linear-size forward (`pctlStarElimImpDAG`) and backward
(`rpctlStarToPCTLStarDAG`) DAG translations and their validity and semantic correctness proofs.

Polynomial-time computability (`ComputableInPolyTime`) and the full combined Theorem 2 are proved
in `Papers.arxiv_2306_05806.PolyTimeTranslation`.
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM

private theorem getD_map_range' {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

/-! ### Binary Encoding of Formula DAGs -/

/-- Operator tags for `StarDAGNode`. -/
inductive StarDAGNodeKind : Type
  | stateAtom
  | stateNeg
  | stateAnd
  | stateOr
  | stateImp
  | stateProb
  | pathOfState
  | pathNeg
  | pathAnd
  | pathOr
  | pathImp
  | pathNext
  | pathEventually
  | pathAlways
  deriving DecidableEq, Repr

instance instFinEnumStarDAGNodeKind : FinEnum StarDAGNodeKind :=
  FinEnum.ofList
    [.stateAtom, .stateNeg, .stateAnd, .stateOr, .stateImp, .stateProb,
     .pathOfState, .pathNeg, .pathAnd, .pathOr, .pathImp, .pathNext,
     .pathEventually, .pathAlways]
    fun x => by cases x <;> simp

/-- Unary-rank encoding of `StarDAGNodeKind`. -/
abbrev encStarDAGNodeKind : StarDAGNodeKind ↪ List Bool := encFinEnum StarDAGNodeKind

/-- Flattened field tuple for `StarDAGNode`. -/
@[expose] def StarDAGNode.toFields :
    StarDAGNode → StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ
  | .stateAtom p => (.stateAtom, p, 0, .ge, 0)
  | .stateNeg i => (.stateNeg, i, 0, .ge, 0)
  | .stateAnd i j => (.stateAnd, i, j, .ge, 0)
  | .stateOr i j => (.stateOr, i, j, .ge, 0)
  | .stateImp i j => (.stateImp, i, j, .ge, 0)
  | .stateProb op lam i => (.stateProb, i, 0, op, lam)
  | .pathOfState i => (.pathOfState, i, 0, .ge, 0)
  | .pathNeg i => (.pathNeg, i, 0, .ge, 0)
  | .pathAnd i j => (.pathAnd, i, j, .ge, 0)
  | .pathOr i j => (.pathOr, i, j, .ge, 0)
  | .pathImp i j => (.pathImp, i, j, .ge, 0)
  | .pathNext i => (.pathNext, i, 0, .ge, 0)
  | .pathEventually i => (.pathEventually, i, 0, .ge, 0)
  | .pathAlways i => (.pathAlways, i, 0, .ge, 0)

/-- Reconstruct a `StarDAGNode` from its flattened field tuple. -/
@[expose] def StarDAGNode.ofFields :
    StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ → StarDAGNode
  | (.stateAtom, p, _, _, _) => .stateAtom p
  | (.stateNeg, i, _, _, _) => .stateNeg i
  | (.stateAnd, i, j, _, _) => .stateAnd i j
  | (.stateOr, i, j, _, _) => .stateOr i j
  | (.stateImp, i, j, _, _) => .stateImp i j
  | (.stateProb, i, _, op, lam) => .stateProb op lam i
  | (.pathOfState, i, _, _, _) => .pathOfState i
  | (.pathNeg, i, _, _, _) => .pathNeg i
  | (.pathAnd, i, j, _, _) => .pathAnd i j
  | (.pathOr, i, j, _, _) => .pathOr i j
  | (.pathImp, i, j, _, _) => .pathImp i j
  | (.pathNext, i, _, _, _) => .pathNext i
  | (.pathEventually, i, _, _, _) => .pathEventually i
  | (.pathAlways, i, _, _, _) => .pathAlways i

theorem StarDAGNode.ofFields_toFields (nd : StarDAGNode) :
    StarDAGNode.ofFields nd.toFields = nd := by
  cases nd <;> rfl

@[simp] theorem StarDAGNode.toFields_stateAtom (p : ℕ) :
    (StarDAGNode.stateAtom p).toFields = (.stateAtom, p, 0, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_stateNeg (i : ℕ) :
    (StarDAGNode.stateNeg i).toFields = (.stateNeg, i, 0, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_stateAnd (i j : ℕ) :
    (StarDAGNode.stateAnd i j).toFields = (.stateAnd, i, j, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_stateOr (i j : ℕ) :
    (StarDAGNode.stateOr i j).toFields = (.stateOr, i, j, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_stateImp (i j : ℕ) :
    (StarDAGNode.stateImp i j).toFields = (.stateImp, i, j, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_stateProb (op : CompOp) (lam : ℚ) (i : ℕ) :
    (StarDAGNode.stateProb op lam i).toFields = (.stateProb, i, 0, op, lam) := rfl
@[simp] theorem StarDAGNode.toFields_pathOfState (i : ℕ) :
    (StarDAGNode.pathOfState i).toFields = (.pathOfState, i, 0, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_pathNeg (i : ℕ) :
    (StarDAGNode.pathNeg i).toFields = (.pathNeg, i, 0, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_pathAnd (i j : ℕ) :
    (StarDAGNode.pathAnd i j).toFields = (.pathAnd, i, j, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_pathOr (i j : ℕ) :
    (StarDAGNode.pathOr i j).toFields = (.pathOr, i, j, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_pathImp (i j : ℕ) :
    (StarDAGNode.pathImp i j).toFields = (.pathImp, i, j, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_pathNext (i : ℕ) :
    (StarDAGNode.pathNext i).toFields = (.pathNext, i, 0, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_pathEventually (i : ℕ) :
    (StarDAGNode.pathEventually i).toFields = (.pathEventually, i, 0, .ge, 0) := rfl
@[simp] theorem StarDAGNode.toFields_pathAlways (i : ℕ) :
    (StarDAGNode.pathAlways i).toFields = (.pathAlways, i, 0, .ge, 0) := rfl

@[simp] theorem StarDAGNode.ofFields_stateAtom (p b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.stateAtom, p, b, op, lam) = .stateAtom p := rfl
@[simp] theorem StarDAGNode.ofFields_stateNeg (i b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.stateNeg, i, b, op, lam) = .stateNeg i := rfl
@[simp] theorem StarDAGNode.ofFields_stateAnd (i j : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.stateAnd, i, j, op, lam) = .stateAnd i j := rfl
@[simp] theorem StarDAGNode.ofFields_stateOr (i j : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.stateOr, i, j, op, lam) = .stateOr i j := rfl
@[simp] theorem StarDAGNode.ofFields_stateImp (i j : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.stateImp, i, j, op, lam) = .stateImp i j := rfl
@[simp] theorem StarDAGNode.ofFields_stateProb (i b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.stateProb, i, b, op, lam) = .stateProb op lam i := rfl
@[simp] theorem StarDAGNode.ofFields_pathOfState (i b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathOfState, i, b, op, lam) = .pathOfState i := rfl
@[simp] theorem StarDAGNode.ofFields_pathNeg (i b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathNeg, i, b, op, lam) = .pathNeg i := rfl
@[simp] theorem StarDAGNode.ofFields_pathAnd (i j : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathAnd, i, j, op, lam) = .pathAnd i j := rfl
@[simp] theorem StarDAGNode.ofFields_pathOr (i j : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathOr, i, j, op, lam) = .pathOr i j := rfl
@[simp] theorem StarDAGNode.ofFields_pathImp (i j : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathImp, i, j, op, lam) = .pathImp i j := rfl
@[simp] theorem StarDAGNode.ofFields_pathNext (i b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathNext, i, b, op, lam) = .pathNext i := rfl
@[simp] theorem StarDAGNode.ofFields_pathEventually (i b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathEventually, i, b, op, lam) = .pathEventually i := rfl
@[simp] theorem StarDAGNode.ofFields_pathAlways (i b : ℕ) (op : CompOp) (lam : ℚ) :
    StarDAGNode.ofFields (.pathAlways, i, b, op, lam) = .pathAlways i := rfl

/-- Binary encoding of the flattened fields of `StarDAGNode`. -/
abbrev encStarDAGNodeFields : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ ↪ List Bool :=
  encPair encStarDAGNodeKind (encPair encUnary (encPair encUnary (encPair encCompOp encRat)))

/-- Binary encoding of `StarDAGNode`. -/
@[expose] def encStarDAGNode : StarDAGNode ↪ List Bool where
  toFun nd := encStarDAGNodeFields nd.toFields
  inj' a b h := by
    have h' := encStarDAGNodeFields.injective h
    simpa [StarDAGNode.ofFields_toFields] using congrArg StarDAGNode.ofFields h'

/-- Structured binary encoding of `PCTLStarDAG`. -/
enc_structure encPCTLStarDAG : PCTLStarDAG where
  nodes : (encList encStarDAGNode),
  root : encUnary

/-! ### Forward Translation: `PCTL*(◇,□) → rPCTL*` on DAGs (Stride 2) -/

/-- Odd-slot output node for implication elimination at input index `k`. -/
@[expose] def elimImpOddNode (k : ℕ) : StarDAGNode → StarDAGNode
  | .stateAtom p => .stateAtom p
  | .stateNeg i => .stateNeg (2 * i + 1)
  | .stateAnd i j => .stateAnd (2 * i + 1) (2 * j + 1)
  | .stateOr i j => .stateOr (2 * i + 1) (2 * j + 1)
  | .stateImp _ j => .stateOr (2 * k) (2 * j + 1)
  | .stateProb op lam i => .stateProb op lam (2 * i + 1)
  | .pathOfState i => .pathOfState (2 * i + 1)
  | .pathNeg i => .pathNeg (2 * i + 1)
  | .pathAnd i j => .pathAnd (2 * i + 1) (2 * j + 1)
  | .pathOr i j => .pathOr (2 * i + 1) (2 * j + 1)
  | .pathImp _ j => .pathOr (2 * k) (2 * j + 1)
  | .pathNext i => .pathNext (2 * i + 1)
  | .pathEventually i => .pathEventually (2 * i + 1)
  | .pathAlways i => .pathAlways (2 * i + 1)

/-- Emit output node at index `idx = 2 * k + r` (`r ∈ {0, 1}`) for implication elimination. -/
@[expose] def elimImpNodeAt (nodes : List StarDAGNode) (idx : ℕ) : StarDAGNode :=
  let k := idx / 2
  let r := idx % 2
  let nd := nodes.getD k (.stateAtom 0)
  if r = 0 then
    match nd with
    | .stateImp i _ => .stateNeg (2 * i + 1)
    | .pathImp i _ => .pathNeg (2 * i + 1)
    | _ => .stateAtom 0
  else
    elimImpOddNode k nd

theorem elimImpNodeAt_of_even (nodes : List StarDAGNode) {idx : ℕ} (h : idx % 2 = 0) :
    elimImpNodeAt nodes idx =
      match nodes.getD (idx / 2) (.stateAtom 0) with
      | .stateImp i _ => .stateNeg (2 * i + 1)
      | .pathImp i _ => .pathNeg (2 * i + 1)
      | _ => .stateAtom 0 := by simp [elimImpNodeAt, h]

theorem elimImpNodeAt_of_odd (nodes : List StarDAGNode) {idx : ℕ} (h : idx % 2 ≠ 0) :
    elimImpNodeAt nodes idx = elimImpOddNode (idx / 2) (nodes.getD (idx / 2) (.stateAtom 0)) := by
  simp [elimImpNodeAt, h]

/-- Linear-size implication elimination on `PCTL*(◇,□)` DAGs (`2 * D.nodes.length` nodes). -/
@[expose] def pctlStarElimImpDAG (D : PCTLStarDAG) : RPCTLStarDAG where
  nodes := (List.range (2 * D.nodes.length)).map (elimImpNodeAt D.nodes)
  root := 2 * D.root + 1

private theorem elimImpNodeAt_odd_isState (nodes : List StarDAGNode) (k : ℕ) :
    (elimImpNodeAt nodes (2 * k + 1)).isState = (nodes.getD k (.stateAtom 0)).isState := by
  have hk : (2 * k + 1) / 2 = k := by omega
  have hr : (2 * k + 1) % 2 = 1 := by omega
  simp only [elimImpNodeAt, elimImpOddNode, hk, hr, one_ne_zero, ↓reduceIte]
  cases nodes.getD k (.stateAtom 0) <;> rfl

/-- `pctlStarElimImpDAG` preserves DAG validity (`numAP > 0` for padding dummy `stateAtom 0`). -/
theorem pctlStarElimImpDAG_valid (D : PCTLStarDAG) {numAP : ℕ} (hAP : 0 < numAP)
    (hD : D.Valid numAP) : (pctlStarElimImpDAG D).Valid numAP := by
  obtain ⟨hroot_lt, hroot_st, hnodes⟩ := hD
  refine ⟨by simp [pctlStarElimImpDAG]; omega, ?_, ?_⟩
  · simp only [pctlStarElimImpDAG]
    rw [getD_map_range' _ _ (by omega : 2 * D.root + 1 < 2 * D.nodes.length)]
    rw [elimImpNodeAt_odd_isState]
    exact hroot_st
  · intro idx hidx
    simp only [pctlStarElimImpDAG, List.length_map, List.length_range] at hidx
    simp only [pctlStarElimImpDAG, List.getElem_map, List.getElem_range]
    set k := idx / 2
    have hk_lt : k < D.nodes.length := by omega
    have hnd_get : D.nodes.getD (idx / 2) (.stateAtom 0) = D.nodes[k] :=
      List.getD_eq_getElem D.nodes (.stateAtom 0) hk_lt
    have hvalid := hnodes k hk_lt
    have hget_odd : ∀ m < D.nodes.length,
        (((List.range (2 * D.nodes.length)).map (elimImpNodeAt D.nodes)).getD (2 * m + 1)
          (.stateAtom 0)).isState =
        (D.nodes.getD m (.stateAtom 0)).isState := fun m hm => by
      rw [getD_map_range' _ _ (by omega : 2 * m + 1 < 2 * D.nodes.length)]
      exact elimImpNodeAt_odd_isState D.nodes m
    by_cases hr : idx % 2 = 0
    · simp only [elimImpNodeAt, hr, ↓reduceIte, hnd_get]
      cases hcase : D.nodes[k] with
      | stateImp i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, _, hsi, _⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | pathImp i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, _, hsi, _⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateProb _ _ _
      | pathOfState _ | pathNeg _ | pathAnd _ _ | pathOr _ _ | pathNext _
      | pathEventually _ | pathAlways _ =>
        exact hAP
    · simp only [elimImpNodeAt, elimImpOddNode, hr, ↓reduceIte, hnd_get]
      cases hcase : D.nodes[k] with
      | stateAtom p => rw [hcase] at hvalid; exact hvalid
      | stateNeg i =>
        rw [hcase] at hvalid
        obtain ⟨hi, hsi⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | stateAnd i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, hj, hsi, hsj⟩ := hvalid
        exact ⟨by omega, by omega, by rw [hget_odd i (by omega)]; exact hsi,
          by rw [hget_odd j (by omega)]; exact hsj⟩
      | stateOr i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, hj, hsi, hsj⟩ := hvalid
        exact ⟨by omega, by omega, by rw [hget_odd i (by omega)]; exact hsi,
          by rw [hget_odd j (by omega)]; exact hsj⟩
      | stateImp i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, hj, _, hsj⟩ := hvalid
        refine ⟨by omega, by omega, ?_, by rw [hget_odd j (by omega)]; exact hsj⟩
        rw [getD_map_range' _ _ (by omega : 2 * k < 2 * D.nodes.length)]
        have hk0 : (2 * k) / 2 = k := by omega
        have hr0 : (2 * k) % 2 = 0 := by omega
        simp only [elimImpNodeAt, hk0, hr0, ↓reduceIte,
          List.getD_eq_getElem D.nodes (.stateAtom 0) hk_lt, hcase, StarDAGNode.isState_stateNeg]
      | stateProb op lam i =>
        rw [hcase] at hvalid
        obtain ⟨h0, h1, hi, hsi⟩ := hvalid
        exact ⟨h0, h1, by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | pathOfState i =>
        rw [hcase] at hvalid
        obtain ⟨hi, hsi⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | pathNeg i =>
        rw [hcase] at hvalid
        obtain ⟨hi, hsi⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | pathAnd i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, hj, hsi, hsj⟩ := hvalid
        exact ⟨by omega, by omega, by rw [hget_odd i (by omega)]; exact hsi,
          by rw [hget_odd j (by omega)]; exact hsj⟩
      | pathOr i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, hj, hsi, hsj⟩ := hvalid
        exact ⟨by omega, by omega, by rw [hget_odd i (by omega)]; exact hsi,
          by rw [hget_odd j (by omega)]; exact hsj⟩
      | pathImp i j =>
        rw [hcase] at hvalid
        obtain ⟨hi, hj, _, hsj⟩ := hvalid
        refine ⟨by omega, by omega, ?_, by rw [hget_odd j (by omega)]; exact hsj⟩
        rw [getD_map_range' _ _ (by omega : 2 * k < 2 * D.nodes.length)]
        have hk0 : (2 * k) / 2 = k := by omega
        have hr0 : (2 * k) % 2 = 0 := by omega
        simp only [elimImpNodeAt, hk0, hr0, ↓reduceIte,
          List.getD_eq_getElem D.nodes (.stateAtom 0) hk_lt, hcase, StarDAGNode.isState_pathNeg]
      | pathNext i =>
        rw [hcase] at hvalid
        obtain ⟨hi, hsi⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | pathEventually i =>
        rw [hcase] at hvalid
        obtain ⟨hi, hsi⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩
      | pathAlways i =>
        rw [hcase] at hvalid
        obtain ⟨hi, hsi⟩ := hvalid
        exact ⟨by omega, by rw [hget_odd i (by omega)]; exact hsi⟩

private theorem elimImpDAG_unfold_eq {numAP : ℕ} (nodes : List StarDAGNode)
    (hvalid : ∀ k (hk : k < nodes.length), (nodes[k]).ValidAt nodes numAP k) :
    ∀ k < nodes.length,
      PCTLStarDAG.unfoldState ((List.range (2 * nodes.length)).map (elimImpNodeAt nodes))
        (2 * k + 1) = (PCTLStarDAG.unfoldState nodes k).elimImp ∧
      PCTLStarDAG.unfoldPath ((List.range (2 * nodes.length)).map (elimImpNodeAt nodes))
        (2 * k + 1) = (PCTLStarDAG.unfoldPath nodes k).elimImp := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk_lt
    set out := (List.range (2 * nodes.length)).map (elimImpNodeAt nodes)
    have hodd : out.getD (2 * k + 1) (.stateAtom 0) = elimImpNodeAt nodes (2 * k + 1) :=
      getD_map_range' _ _ (by omega)
    have heven : out.getD (2 * k) (.stateAtom 0) = elimImpNodeAt nodes (2 * k) :=
      getD_map_range' _ _ (by omega)
    have hk1 : (2 * k + 1) / 2 = k := by omega
    have hr1 : (2 * k + 1) % 2 = 1 := by omega
    have hk0 : (2 * k) / 2 = k := by omega
    have hr0 : (2 * k) % 2 = 0 := by omega
    have hgetk : nodes.getD k (.stateAtom 0) = nodes[k] :=
      List.getD_eq_getElem nodes (.stateAtom 0) hk_lt
    have hv := hvalid k hk_lt
    constructor
    · rw [PCTLStarDAG.unfoldState, PCTLStarDAG.unfoldState, hodd]
      simp only [elimImpNodeAt, elimImpOddNode, hk1, hr1, one_ne_zero, ↓reduceIte, hgetk]
      cases hnd : nodes[k] with
      | stateAtom p => rfl
      | stateNeg i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have h2i : 2 * i + 1 < 2 * k + 1 := by omega
        simp only [hi, h2i, ↓reduceDIte, PCTLStarState.elimImp, (ih i hi (by omega)).1]
      | stateAnd i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have h2ij : 2 * i + 1 < 2 * k + 1 ∧ 2 * j + 1 < 2 * k + 1 := by omega
        simp only [hij, h2ij, and_self, ↓reduceDIte, PCTLStarState.elimImp,
          (ih i hij.1 (by omega)).1, (ih j hij.2 (by omega)).1]
      | stateOr i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have h2ij : 2 * i + 1 < 2 * k + 1 ∧ 2 * j + 1 < 2 * k + 1 := by omega
        simp only [hij, h2ij, and_self, ↓reduceDIte, PCTLStarState.elimImp,
          (ih i hij.1 (by omega)).1, (ih j hij.2 (by omega)).1]
      | stateImp i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have h2k : 2 * k < 2 * k + 1 ∧ 2 * j + 1 < 2 * k + 1 := by omega
        have h2i : 2 * i + 1 < 2 * k := by omega
        simp only [hij, h2k, and_self, ↓reduceDIte, PCTLStarState.elimImp]
        rw [PCTLStarDAG.unfoldState, heven]
        simp only [elimImpNodeAt, hk0, hr0, ↓reduceIte, hgetk, hnd, h2i, ↓reduceDIte,
          (ih i hij.1 (by omega)).1, (ih j hij.2 (by omega)).1]
      | stateProb op lam i =>
        rw [hnd] at hv
        have hi : i < k := hv.2.2.1
        have h2i : 2 * i + 1 < 2 * k + 1 := by omega
        simp only [hi, h2i, ↓reduceDIte, PCTLStarState.elimImp, (ih i hi (by omega)).2]
      | pathOfState _ | pathNeg _ | pathAnd _ _ | pathOr _ _ | pathImp _ _
      | pathNext _ | pathEventually _ | pathAlways _ => rfl
    · rw [PCTLStarDAG.unfoldPath, PCTLStarDAG.unfoldPath, hodd]
      simp only [elimImpNodeAt, elimImpOddNode, hk1, hr1, one_ne_zero, ↓reduceIte, hgetk]
      cases hnd : nodes[k] with
      | pathOfState i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have h2i : 2 * i + 1 < 2 * k + 1 := by omega
        simp only [hi, h2i, ↓reduceDIte, PCTLStarPath.elimImp, (ih i hi (by omega)).1]
      | pathNeg i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have h2i : 2 * i + 1 < 2 * k + 1 := by omega
        simp only [hi, h2i, ↓reduceDIte, PCTLStarPath.elimImp, (ih i hi (by omega)).2]
      | pathAnd i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have h2ij : 2 * i + 1 < 2 * k + 1 ∧ 2 * j + 1 < 2 * k + 1 := by omega
        simp only [hij, h2ij, and_self, ↓reduceDIte, PCTLStarPath.elimImp,
          (ih i hij.1 (by omega)).2, (ih j hij.2 (by omega)).2]
      | pathOr i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have h2ij : 2 * i + 1 < 2 * k + 1 ∧ 2 * j + 1 < 2 * k + 1 := by omega
        simp only [hij, h2ij, and_self, ↓reduceDIte, PCTLStarPath.elimImp,
          (ih i hij.1 (by omega)).2, (ih j hij.2 (by omega)).2]
      | pathImp i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have h2k : 2 * k < 2 * k + 1 ∧ 2 * j + 1 < 2 * k + 1 := by omega
        have h2i : 2 * i + 1 < 2 * k := by omega
        simp only [hij, h2k, and_self, ↓reduceDIte, PCTLStarPath.elimImp]
        rw [PCTLStarDAG.unfoldPath, heven]
        simp only [elimImpNodeAt, hk0, hr0, ↓reduceIte, hgetk, hnd, h2i, ↓reduceDIte,
          (ih i hij.1 (by omega)).2, (ih j hij.2 (by omega)).2]
      | pathNext i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have h2i : 2 * i + 1 < 2 * k + 1 := by omega
        simp only [hi, h2i, ↓reduceDIte, PCTLStarPath.elimImp, (ih i hi (by omega)).2]
      | pathEventually i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have h2i : 2 * i + 1 < 2 * k + 1 := by omega
        simp only [hi, h2i, ↓reduceDIte, PCTLStarPath.elimImp, (ih i hi (by omega)).2]
      | pathAlways i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have h2i : 2 * i + 1 < 2 * k + 1 := by omega
        simp only [hi, h2i, ↓reduceDIte, PCTLStarPath.elimImp, (ih i hi (by omega)).2]
      | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateImp _ _
      | stateProb _ _ _ => rfl

/-- Unfolding `pctlStarElimImpDAG D` yields `D.toFormula.elimImp`. -/
theorem pctlStarElimImpDAG_toFormula {numAP : ℕ} (D : PCTLStarDAG) (hD : D.Valid numAP) :
    (pctlStarElimImpDAG D).toFormula = D.toFormula.elimImp :=
  (elimImpDAG_unfold_eq D.nodes hD.2.2 D.root hD.1).1

/-- Semantic correctness of the forward DAG translation `PCTL*(◇,□) → rPCTL*`. -/
theorem pctlStarElimImpDAG_sem {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {numAP : ℕ} (D : PCTLStarDAG) (hD : D.Valid numAP) (M : DTMC S ℕ) (s : S) :
    D.toFormula.Sat M s ↔ (pctlStarElimImpDAG D).toFormula.rEval M s = TruthVal.v1111 := by
  rw [pctlStarElimImpDAG_toFormula D hD]
  exact theorem2_pctlStar_to_rpctlStar M D.toFormula s

/-! ### Backward Translation: `rPCTL* → PCTL*(◇,□)` on DAGs (Stride 10) -/

/-- Canonical output slot index for input node `k` and nonzero truth value `t` in the stride-10
backward translation DAG (with 4 header nodes at indices `0..3`). -/
@[expose] def backSlot (k : ℕ) : TruthVal → ℕ
  | .v0000 => 2
  | .v1111 => 4 + 10 * k + 6
  | .v0111 => 4 + 10 * k + 7
  | .v0011 => 4 + 10 * k + 8
  | .v0001 => 4 + 10 * k + 9

@[simp] theorem backSlot_v0000 (k : ℕ) : backSlot k .v0000 = 2 := rfl
@[simp] theorem backSlot_v1111 (k : ℕ) : backSlot k .v1111 = 4 + 10 * k + 6 := rfl
@[simp] theorem backSlot_v0111 (k : ℕ) : backSlot k .v0111 = 4 + 10 * k + 7 := rfl
@[simp] theorem backSlot_v0011 (k : ℕ) : backSlot k .v0011 = 4 + 10 * k + 8 := rfl
@[simp] theorem backSlot_v0001 (k : ℕ) : backSlot k .v0001 = 4 + 10 * k + 9 := rfl

/-- Emit node at offset `off ∈ {0, ..., 9}` in block `k` (base `4 + 10 * k`) for node `nd`. -/
@[expose] def backBlockNode (p₀ k off : ℕ) (nd : StarDAGNode) : StarDAGNode :=
  let b := 4 + 10 * k
  match nd with
  | .stateAtom p =>
      if 6 ≤ off then .stateAtom p else .stateAtom p₀
  | .stateNeg i =>
      if 6 ≤ off then .stateNeg (backSlot i .v1111) else .stateAtom p₀
  | .stateAnd i j =>
      match off with
      | 6 => .stateAnd (backSlot i .v1111) (backSlot j .v1111)
      | 7 => .stateAnd (backSlot i .v0111) (backSlot j .v0111)
      | 8 => .stateAnd (backSlot i .v0011) (backSlot j .v0011)
      | 9 => .stateAnd (backSlot i .v0001) (backSlot j .v0001)
      | _ => .stateAtom p₀
  | .stateOr i j =>
      match off with
      | 6 => .stateOr (backSlot i .v1111) (backSlot j .v1111)
      | 7 => .stateOr (backSlot i .v0111) (backSlot j .v0111)
      | 8 => .stateOr (backSlot i .v0011) (backSlot j .v0011)
      | 9 => .stateOr (backSlot i .v0001) (backSlot j .v0001)
      | _ => .stateAtom p₀
  | .stateImp i j =>
      match off with
      | 0 => .stateImp (backSlot i .v1111) (backSlot j .v1111)
      | 1 => .stateImp (backSlot i .v0111) (backSlot j .v0111)
      | 2 => .stateImp (backSlot i .v0011) (backSlot j .v0011)
      | 3 => .stateImp (backSlot i .v0001) (backSlot j .v0001)
      | 4 => .stateAnd (b + 0) (b + 1)
      | 5 => .stateAnd (b + 2) (b + 3)
      | 6 => .stateAnd (b + 4) (b + 5)
      | 7 => .stateOr (b + 6) (backSlot j .v0111)
      | 8 => .stateOr (b + 6) (backSlot j .v0011)
      | 9 => .stateOr (b + 6) (backSlot j .v0001)
      | _ => .stateAtom p₀
  | .stateProb op lam i =>
      match off with
      | 0 => .stateProb op lam (backSlot i .v1111)
      | 1 => .stateProb op lam (backSlot i .v0111)
      | 2 => .stateProb op lam (backSlot i .v0011)
      | 3 => .stateProb op lam (backSlot i .v0001)
      | 6 => .stateProb op lam (backSlot i .v1111)
      | 7 => .stateOr (b + 0) (b + 1)
      | 8 => .stateOr (b + 7) (b + 2)
      | 9 => .stateOr (b + 8) (b + 3)
      | _ => .stateAtom p₀
  | .pathOfState i =>
      match off with
      | 6 => .pathOfState (backSlot i .v1111)
      | 7 => .pathOfState (backSlot i .v0111)
      | 8 => .pathOfState (backSlot i .v0011)
      | 9 => .pathOfState (backSlot i .v0001)
      | _ => .stateAtom p₀
  | .pathNeg i =>
      if 6 ≤ off then .pathNeg (backSlot i .v1111) else .stateAtom p₀
  | .pathAnd i j =>
      match off with
      | 6 => .pathAnd (backSlot i .v1111) (backSlot j .v1111)
      | 7 => .pathAnd (backSlot i .v0111) (backSlot j .v0111)
      | 8 => .pathAnd (backSlot i .v0011) (backSlot j .v0011)
      | 9 => .pathAnd (backSlot i .v0001) (backSlot j .v0001)
      | _ => .stateAtom p₀
  | .pathOr i j =>
      match off with
      | 6 => .pathOr (backSlot i .v1111) (backSlot j .v1111)
      | 7 => .pathOr (backSlot i .v0111) (backSlot j .v0111)
      | 8 => .pathOr (backSlot i .v0011) (backSlot j .v0011)
      | 9 => .pathOr (backSlot i .v0001) (backSlot j .v0001)
      | _ => .stateAtom p₀
  | .pathImp i j =>
      match off with
      | 0 => .pathImp (backSlot i .v1111) (backSlot j .v1111)
      | 1 => .pathImp (backSlot i .v0111) (backSlot j .v0111)
      | 2 => .pathImp (backSlot i .v0011) (backSlot j .v0011)
      | 3 => .pathImp (backSlot i .v0001) (backSlot j .v0001)
      | 4 => .pathAnd (b + 0) (b + 1)
      | 5 => .pathAnd (b + 2) (b + 3)
      | 6 => .pathAnd (b + 4) (b + 5)
      | 7 => .pathOr (b + 6) (backSlot j .v0111)
      | 8 => .pathOr (b + 6) (backSlot j .v0011)
      | 9 => .pathOr (b + 6) (backSlot j .v0001)
      | _ => .stateAtom p₀
  | .pathNext i =>
      match off with
      | 6 => .pathNext (backSlot i .v1111)
      | 7 => .pathNext (backSlot i .v0111)
      | 8 => .pathNext (backSlot i .v0011)
      | 9 => .pathNext (backSlot i .v0001)
      | _ => .stateAtom p₀
  | .pathEventually i =>
      match off with
      | 6 => .pathEventually (backSlot i .v1111)
      | 7 => .pathEventually (backSlot i .v0111)
      | 8 => .pathEventually (backSlot i .v0011)
      | 9 => .pathEventually (backSlot i .v0001)
      | _ => .stateAtom p₀
  | .pathAlways i =>
      match off with
      | 0 => .pathAlways (backSlot i .v0111)
      | 1 => .pathEventually (backSlot i .v0011)
      | 6 => .pathAlways (backSlot i .v1111)
      | 7 => .pathEventually (b + 0)
      | 8 => .pathAlways (b + 1)
      | 9 => .pathEventually (backSlot i .v0001)
      | _ => .stateAtom p₀

/-- Emit output node at index `idx` of the backward translation DAG. -/
@[expose] def backNodeAt (p₀ : ℕ) (nodes : List StarDAGNode) (idx : ℕ) : StarDAGNode :=
  match idx with
  | 0 => .stateAtom p₀
  | 1 => .stateNeg 0
  | 2 => .stateOr 0 1
  | 3 => .pathOfState 2
  | idx =>
      let k := (idx - 4) / 10
      let off := (idx - 4) % 10
      backBlockNode p₀ k off (nodes.getD k (.stateAtom 0))

/-- Linear-size backward translation `rPCTL* → PCTL*(◇,□)` on formula DAGs (`4 + 10 * n` nodes). -/
@[expose] def rpctlStarToPCTLStarDAG (p₀ : ℕ) (D : RPCTLStarDAG) (t : TruthVal) : PCTLStarDAG where
  nodes := (List.range (4 + 10 * D.nodes.length)).map (backNodeAt p₀ D.nodes)
  root := backSlot D.root t

private theorem backNodeAt_block (p₀ : ℕ) (nodes : List StarDAGNode) (k off : ℕ) (hoff : off < 10) :
    backNodeAt p₀ nodes (4 + 10 * k + off) =
      backBlockNode p₀ k off (nodes.getD k (.stateAtom 0)) := by
  have hge : 4 ≤ 4 + 10 * k + off := by omega
  have hcase : ∃ m, 4 + 10 * k + off = m + 4 := ⟨10 * k + off, by omega⟩
  obtain ⟨m, hm⟩ := hcase
  rw [hm]
  simp only [backNodeAt]
  have hdiv : (m + 4 - 4) / 10 = k := by omega
  have hmod : (m + 4 - 4) % 10 = off := by omega
  rw [hdiv, hmod]

theorem backNodeAt_add_four (p₀ : ℕ) (nodes : List StarDAGNode) (idx : ℕ) :
    backNodeAt p₀ nodes (idx + 4) =
      backBlockNode p₀ (idx / 10) (idx % 10) (nodes.getD (idx / 10) (.stateAtom 0)) := rfl

private theorem backBlockNode_slot_isState (p₀ k : ℕ) (nd : StarDAGNode) {t : TruthVal}
    (ht : t ≠ TruthVal.v0000) :
    (backBlockNode p₀ k (backSlot k t - (4 + 10 * k)) nd).isState = nd.isState := by
  cases t
  · exact False.elim (ht rfl)
  · cases nd <;> simp [backSlot, backBlockNode]
  · cases nd <;> simp [backSlot, backBlockNode]
  · cases nd <;> simp [backSlot, backBlockNode]
  · cases nd <;> simp [backSlot, backBlockNode]

private theorem backOut_getD_block (p₀ : ℕ) (nodes : List StarDAGNode) {k off : ℕ}
    (hk : k < nodes.length) (hoff : off < 10) :
    ((List.range (4 + 10 * nodes.length)).map (backNodeAt p₀ nodes)).getD
      (4 + 10 * k + off) (.stateAtom 0) =
    backBlockNode p₀ k off (nodes.getD k (.stateAtom 0)) := by
  rw [getD_map_range' _ _ (by omega : 4 + 10 * k + off < 4 + 10 * nodes.length),
    backNodeAt_block p₀ nodes k off hoff]

private theorem backOut_getD_slot_isState (p₀ : ℕ) (nodes : List StarDAGNode) {k : ℕ}
    (hk : k < nodes.length) {t : TruthVal} (ht : t ≠ TruthVal.v0000) :
    (((List.range (4 + 10 * nodes.length)).map (backNodeAt p₀ nodes)).getD
      (backSlot k t) (.stateAtom 0)).isState =
    (nodes.getD k (.stateAtom 0)).isState := by
  cases t
  · exact False.elim (ht rfl)
  · rw [backSlot, backOut_getD_block p₀ nodes hk (off := 9) (by omega)]
    cases nodes.getD k (.stateAtom 0) <;> rfl
  · rw [backSlot, backOut_getD_block p₀ nodes hk (off := 8) (by omega)]
    cases nodes.getD k (.stateAtom 0) <;> rfl
  · rw [backSlot, backOut_getD_block p₀ nodes hk (off := 7) (by omega)]
    cases nodes.getD k (.stateAtom 0) <;> rfl
  · rw [backSlot, backOut_getD_block p₀ nodes hk (off := 6) (by omega)]
    cases nodes.getD k (.stateAtom 0) <;> rfl

/-- `rpctlStarToPCTLStarDAG` preserves DAG validity whenever `p₀ < numAP`. -/
theorem rpctlStarToPCTLStarDAG_valid {numAP : ℕ} (p₀ : ℕ) (hp₀ : p₀ < numAP)
    (D : RPCTLStarDAG) (hD : D.Valid numAP) (t : TruthVal) :
    (rpctlStarToPCTLStarDAG p₀ D t).Valid numAP := by
  obtain ⟨hroot_lt, hroot_st, hnodes⟩ := hD
  set out := (List.range (4 + 10 * D.nodes.length)).map (backNodeAt p₀ D.nodes)
  have hlen : out.length = 4 + 10 * D.nodes.length := by simp [out]
  refine ⟨?_, ?_, ?_⟩
  · cases t <;> simp only [rpctlStarToPCTLStarDAG, backSlot, List.length_map, List.length_range] <;>
      omega
  · cases t with
    | v0000 =>
      simp only [rpctlStarToPCTLStarDAG, backSlot]
      rw [getD_map_range' _ _ (by omega : 2 < 4 + 10 * D.nodes.length)]
      rfl
    | v0001 | v0011 | v0111 | v1111 =>
      simp only [rpctlStarToPCTLStarDAG]
      rw [backOut_getD_slot_isState p₀ D.nodes hroot_lt (by decide)]
      exact hroot_st
  · intro idx hidx
    simp only [rpctlStarToPCTLStarDAG, List.length_map, List.length_range] at hidx
    simp only [rpctlStarToPCTLStarDAG, List.getElem_map, List.getElem_range]
    have hout_eq : (List.range (4 + 10 * D.nodes.length)).map (backNodeAt p₀ D.nodes) = out := rfl
    rw [hout_eq]
    match idx with
    | 0 => exact hp₀
    | 1 =>
      refine ⟨by omega, ?_⟩
      rw [show out.getD 0 (.stateAtom 0) = .stateAtom p₀ from getD_map_range' _ _ (by omega)]
      rfl
    | 2 =>
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [show out.getD 0 (.stateAtom 0) = .stateAtom p₀ from getD_map_range' _ _ (by omega)]; rfl
      · rw [show out.getD 1 (.stateAtom 0) = .stateNeg 0 from getD_map_range' _ _ (by omega)]; rfl
    | 3 =>
      refine ⟨by omega, ?_⟩
      rw [show out.getD 2 (.stateAtom 0) = .stateOr 0 1 from getD_map_range' _ _ (by omega)]; rfl
    | idx + 4 =>
      set k := idx / 10
      set off := idx % 10
      have hk_lt : k < D.nodes.length := by omega
      have hoff : off < 10 := by omega
      have hidx_eq : idx + 4 = 4 + 10 * k + off := by omega
      have hnd_get : D.nodes.getD k (.stateAtom 0) = D.nodes[k] :=
        List.getD_eq_getElem D.nodes (.stateAtom 0) hk_lt
      have hv := hnodes k hk_lt
      have hnode_eq : backNodeAt p₀ D.nodes (idx + 4) = backBlockNode p₀ k off D.nodes[k] := by
        rw [hidx_eq, backNodeAt_block p₀ D.nodes k off hoff, hnd_get]
      rw [hnode_eq]
      have hslot_st : ∀ m < D.nodes.length, ∀ u : TruthVal, u ≠ .v0000 →
          (out.getD (backSlot m u) (.stateAtom 0)).isState =
            (D.nodes.getD m (.stateAtom 0)).isState :=
        fun m hm u hu => backOut_getD_slot_isState p₀ D.nodes hm hu
      have hblk_get : ∀ o < 10,
          out.getD (4 + 10 * k + o) (.stateAtom 0) = backBlockNode p₀ k o D.nodes[k] :=
        fun o ho => by rw [backOut_getD_block p₀ D.nodes hk_lt ho, hnd_get]
      cases hnd : D.nodes[k] with
      | stateAtom p =>
        rw [hnd] at hv
        simp only [backBlockNode]
        split_ifs <;> assumption
      | stateNeg i =>
        rw [hnd] at hv
        obtain ⟨hi, hsi⟩ := hv
        simp only [backBlockNode]
        split_ifs
        · exact ⟨by simp [backSlot]; omega,
            by rw [hslot_st i (by omega) .v1111 (by decide)]; exact hsi⟩
        · exact hp₀
      | stateAnd i j =>
        rw [hnd] at hv
        obtain ⟨hi, hj, hsi, hsj⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega, by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
      | stateOr i j =>
        rw [hnd] at hv
        obtain ⟨hi, hj, hsi, hsj⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega, by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
      | stateImp i j =>
        rw [hnd] at hv
        obtain ⟨hi, hj, hsi, hsj⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact ⟨by simp [backSlot]; omega, by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
          | exact ⟨by omega, by omega,
              by rw [hblk_get _ (by omega), hnd]; rfl,
              by rw [hblk_get _ (by omega), hnd]; rfl⟩
          | exact ⟨by omega, by simp [backSlot]; omega,
              by rw [hblk_get 6 (by omega), hnd]; rfl,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
      | stateProb op lam i =>
        rw [hnd] at hv
        obtain ⟨h0, h1, hi, hsi⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨h0, h1, by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi⟩
          | exact ⟨by omega, by omega,
              by rw [hblk_get _ (by omega), hnd]; rfl,
              by rw [hblk_get _ (by omega), hnd]; rfl⟩
      | pathOfState i =>
        rw [hnd] at hv
        obtain ⟨hi, hsi⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi⟩
      | pathNeg i =>
        rw [hnd] at hv
        obtain ⟨hi, hsi⟩ := hv
        simp only [backBlockNode]
        split_ifs
        · exact ⟨by simp [backSlot]; omega,
            by rw [hslot_st i (by omega) .v1111 (by decide)]; exact hsi⟩
        · exact hp₀
      | pathAnd i j =>
        rw [hnd] at hv
        obtain ⟨hi, hj, hsi, hsj⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega, by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
      | pathOr i j =>
        rw [hnd] at hv
        obtain ⟨hi, hj, hsi, hsj⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega, by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
      | pathImp i j =>
        rw [hnd] at hv
        obtain ⟨hi, hj, hsi, hsj⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact ⟨by simp [backSlot]; omega, by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
          | exact ⟨by omega, by omega,
              by rw [hblk_get _ (by omega), hnd]; rfl,
              by rw [hblk_get _ (by omega), hnd]; rfl⟩
          | exact ⟨by omega, by simp [backSlot]; omega,
              by rw [hblk_get 6 (by omega), hnd]; rfl,
              by rw [hslot_st j (by omega) _ (by decide)]; exact hsj⟩
      | pathNext i =>
        rw [hnd] at hv
        obtain ⟨hi, hsi⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi⟩
      | pathEventually i =>
        rw [hnd] at hv
        obtain ⟨hi, hsi⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi⟩
      | pathAlways i =>
        rw [hnd] at hv
        obtain ⟨hi, hsi⟩ := hv
        interval_cases off <;> simp only [backBlockNode]
        all_goals first
          | exact hp₀
          | exact ⟨by simp [backSlot]; omega,
              by rw [hslot_st i (by omega) _ (by decide)]; exact hsi⟩
          | exact ⟨by omega, by rw [hblk_get _ (by omega), hnd]; rfl⟩

private theorem backDAG_unfold_sem {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {numAP : ℕ} (M : DTMC S ℕ) (p₀ : ℕ) (nodes : List StarDAGNode)
    (hvalid : ∀ k (hk : k < nodes.length), (nodes[k]).ValidAt nodes numAP k) :
    ∀ k (hk : k < nodes.length),
      ((nodes[k]).isState = true → ∀ t : TruthVal, t ≠ .v0000 → ∀ s : S,
        t ≤ (PCTLStarDAG.unfoldState nodes k).rEval M s ↔
          (PCTLStarDAG.unfoldState ((List.range (4 + 10 * nodes.length)).map (backNodeAt p₀ nodes))
            (backSlot k t)).Sat M s) ∧
      ((nodes[k]).isState = false → ∀ t : TruthVal, t ≠ .v0000 → ∀ π : ℕ → S,
        t ≤ (PCTLStarDAG.unfoldPath nodes k).rEval M π ↔
          (PCTLStarDAG.unfoldPath ((List.range (4 + 10 * nodes.length)).map (backNodeAt p₀ nodes))
            (backSlot k t)).Sat M π) := by
  set out := (List.range (4 + 10 * nodes.length)).map (backNodeAt p₀ nodes)
  have hle_imp_equiv : ∀ a b : TruthVal,
      a ≤ b ↔ ((TruthVal.v1111 ≤ a → TruthVal.v1111 ≤ b) ∧
        (TruthVal.v0111 ≤ a → TruthVal.v0111 ≤ b)) ∧
        ((TruthVal.v0011 ≤ a → TruthVal.v0011 ≤ b) ∧
        (TruthVal.v0001 ≤ a → TruthVal.v0001 ≤ b)) := by
    intro a b; cases a <;> cases b <;> decide
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk_lt
    have hgetk : nodes.getD k (.stateAtom 0) = nodes[k] :=
      List.getD_eq_getElem nodes (.stateAtom 0) hk_lt
    have hv := hvalid k hk_lt
    have hblk : ∀ o < 10, out.getD (4 + 10 * k + o) (.stateAtom 0) =
        backBlockNode p₀ k o nodes[k] := fun o ho => by
      rw [backOut_getD_block p₀ nodes hk_lt ho, hgetk]
    have hst_of : ∀ m (hm : m < nodes.length),
        (nodes.getD m (.stateAtom 0)).isState = (nodes[m]).isState := fun m hm => by
      rw [List.getD_eq_getElem nodes (.stateAtom 0) hm]
    constructor
    · intro hst t ht s
      rw [PCTLStarDAG.unfoldState, hgetk]
      cases hnd : nodes[k] with
      | stateAtom p =>
        classical
        have hu : PCTLStarDAG.unfoldState out (backSlot k t) = .atom p := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 9 (by omega), hnd]; rfl
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 8 (by omega), hnd]; rfl
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 7 (by omega), hnd]; rfl
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 6 (by omega), hnd]; rfl
        rw [hu]
        simp only [PCTLStarState.rEval, PCTLStarState.Sat]
        split_ifs with hp
        · exact iff_of_true (TruthVal.le_v1111 t) hp
        · exact iff_of_false (fun hle => ht (le_antisymm hle (TruthVal.v0000_le t))) hp
      | stateNeg i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have hist : (nodes[i]'(by omega)).isState = true := by
          rw [← hst_of i (by omega)]; exact hv.2
        have hu : PCTLStarDAG.unfoldState out (backSlot k t) =
            .neg (PCTLStarDAG.unfoldState out (backSlot i .v1111)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [show backSlot k .v0001 = 4 + 10 * k + 9 from rfl, PCTLStarDAG.unfoldState,
              hblk 9 (by omega), hnd]
            simp only [backBlockNode, show (6 : ℕ) ≤ 9 by omega, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 9 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [show backSlot k .v0011 = 4 + 10 * k + 8 from rfl, PCTLStarDAG.unfoldState,
              hblk 8 (by omega), hnd]
            simp only [backBlockNode, show (6 : ℕ) ≤ 8 by omega, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 8 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [show backSlot k .v0111 = 4 + 10 * k + 7 from rfl, PCTLStarDAG.unfoldState,
              hblk 7 (by omega), hnd]
            simp only [backBlockNode, show (6 : ℕ) ≤ 7 by omega, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 7 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [show backSlot k .v1111 = 4 + 10 * k + 6 from rfl, PCTLStarDAG.unfoldState,
              hblk 6 (by omega), hnd]
            simp only [backBlockNode, le_rfl, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 6 by simp [backSlot]; omega, ↓reduceDIte]
        rw [hu]
        simp only [hi, ↓reduceDIte, PCTLStarState.rEval, PCTLStarState.Sat,
          ← (ih i hi (by omega)).1 hist .v1111 (by decide) s]
        exact TruthVal.le_rNeg_iff ht
      | stateAnd i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have hist : (nodes[i]'(by omega)).isState = true := by
          rw [← hst_of i (by omega)]; exact hv.2.2.1
        have hjst : (nodes[j]'(by omega)).isState = true := by
          rw [← hst_of j (by omega)]; exact hv.2.2.2
        have hu : PCTLStarDAG.unfoldState out (backSlot k t) =
            .and (PCTLStarDAG.unfoldState out (backSlot i t))
              (PCTLStarDAG.unfoldState out (backSlot j t)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 9 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0001 < 4 + 10 * k + 9 ∧ backSlot j .v0001 < 4 + 10 * k + 9 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 8 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0011 < 4 + 10 * k + 8 ∧ backSlot j .v0011 < 4 + 10 * k + 8 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 7 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0111 < 4 + 10 * k + 7 ∧ backSlot j .v0111 < 4 + 10 * k + 7 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 6 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 6 ∧ backSlot j .v1111 < 4 + 10 * k + 6 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
        rw [hu]
        simp only [hij, and_self, ↓reduceDIte, PCTLStarState.rEval, PCTLStarState.Sat,
          TruthVal.le_rAnd_iff,
          (ih i hij.1 (by omega)).1 hist t ht s, (ih j hij.2 (by omega)).1 hjst t ht s]
      | stateOr i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have hist : (nodes[i]'(by omega)).isState = true := by
          rw [← hst_of i (by omega)]; exact hv.2.2.1
        have hjst : (nodes[j]'(by omega)).isState = true := by
          rw [← hst_of j (by omega)]; exact hv.2.2.2
        have hu : PCTLStarDAG.unfoldState out (backSlot k t) =
            .or (PCTLStarDAG.unfoldState out (backSlot i t))
              (PCTLStarDAG.unfoldState out (backSlot j t)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 9 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0001 < 4 + 10 * k + 9 ∧ backSlot j .v0001 < 4 + 10 * k + 9 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 8 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0011 < 4 + 10 * k + 8 ∧ backSlot j .v0011 < 4 + 10 * k + 8 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 7 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0111 < 4 + 10 * k + 7 ∧ backSlot j .v0111 < 4 + 10 * k + 7 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldState, hblk 6 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 6 ∧ backSlot j .v1111 < 4 + 10 * k + 6 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
        rw [hu]
        simp only [hij, and_self, ↓reduceDIte, PCTLStarState.rEval, PCTLStarState.Sat,
          TruthVal.le_rOr_iff,
          (ih i hij.1 (by omega)).1 hist t ht s, (ih j hij.2 (by omega)).1 hjst t ht s]
      | stateImp i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have hist : (nodes[i]'(by omega)).isState = true := by
          rw [← hst_of i (by omega)]; exact hv.2.2.1
        have hjst : (nodes[j]'(by omega)).isState = true := by
          rw [← hst_of j (by omega)]; exact hv.2.2.2
        have h6 : (PCTLStarDAG.unfoldState out (4 + 10 * k + 6)).Sat M s ↔
            (PCTLStarDAG.unfoldState nodes i).rEval M s ≤
              (PCTLStarDAG.unfoldState nodes j).rEval M s := by
          have hu6 : PCTLStarDAG.unfoldState out (4 + 10 * k + 6) =
              .and (.and (.imp (PCTLStarDAG.unfoldState out (backSlot i .v1111))
                          (PCTLStarDAG.unfoldState out (backSlot j .v1111)))
                        (.imp (PCTLStarDAG.unfoldState out (backSlot i .v0111))
                          (PCTLStarDAG.unfoldState out (backSlot j .v0111))))
                   (.and (.imp (PCTLStarDAG.unfoldState out (backSlot i .v0011))
                          (PCTLStarDAG.unfoldState out (backSlot j .v0011)))
                        (.imp (PCTLStarDAG.unfoldState out (backSlot i .v0001))
                          (PCTLStarDAG.unfoldState out (backSlot j .v0001)))) := by
            rw [PCTLStarDAG.unfoldState, hblk 6 (by omega), hnd]
            simp only [backBlockNode, show 4 + 10 * k + 4 < 4 + 10 * k + 6 ∧
              4 + 10 * k + 5 < 4 + 10 * k + 6 by omega, and_self, ↓reduceDIte]
            rw [PCTLStarDAG.unfoldState, hblk 4 (by omega), hnd,
              PCTLStarDAG.unfoldState, hblk 5 (by omega), hnd]
            simp only [backBlockNode,
              show 4 + 10 * k + 0 < 4 + 10 * k + 4 ∧ 4 + 10 * k + 1 < 4 + 10 * k + 4 by omega,
              show 4 + 10 * k + 2 < 4 + 10 * k + 5 ∧ 4 + 10 * k + 3 < 4 + 10 * k + 5 by omega,
              and_self, ↓reduceDIte]
            rw [PCTLStarDAG.unfoldState, hblk 0 (by omega), hnd,
              PCTLStarDAG.unfoldState, hblk 1 (by omega), hnd,
              PCTLStarDAG.unfoldState, hblk 2 (by omega), hnd,
              PCTLStarDAG.unfoldState, hblk 3 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 0 ∧ backSlot j .v1111 < 4 + 10 * k + 0 by
                simp [backSlot]; omega,
              show backSlot i .v0111 < 4 + 10 * k + 1 ∧ backSlot j .v0111 < 4 + 10 * k + 1 by
                simp [backSlot]; omega,
              show backSlot i .v0011 < 4 + 10 * k + 2 ∧ backSlot j .v0011 < 4 + 10 * k + 2 by
                simp [backSlot]; omega,
              show backSlot i .v0001 < 4 + 10 * k + 3 ∧ backSlot j .v0001 < 4 + 10 * k + 3 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          rw [hu6]
          simp only [PCTLStarState.Sat,
            ← (ih i hij.1 (by omega)).1 hist .v1111 (by decide) s,
            ← (ih i hij.1 (by omega)).1 hist .v0111 (by decide) s,
            ← (ih i hij.1 (by omega)).1 hist .v0011 (by decide) s,
            ← (ih i hij.1 (by omega)).1 hist .v0001 (by decide) s,
            ← (ih j hij.2 (by omega)).1 hjst .v1111 (by decide) s,
            ← (ih j hij.2 (by omega)).1 hjst .v0111 (by decide) s,
            ← (ih j hij.2 (by omega)).1 hjst .v0011 (by decide) s,
            ← (ih j hij.2 (by omega)).1 hjst .v0001 (by decide) s]
          exact (hle_imp_equiv _ _).symm
        simp only [hij, and_self, ↓reduceDIte, PCTLStarState.rEval]
        cases t
        · exact False.elim (ht rfl)
        · rw [TruthVal.le_rImp_iff_of_ne_bot _ _ (by decide), backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldState, hblk 9 (by omega), hnd]
          simp only [backBlockNode,
            show 4 + 10 * k + 6 < 4 + 10 * k + 9 ∧ backSlot j .v0001 < 4 + 10 * k + 9 by
              simp [backSlot]; omega, and_self, ↓reduceDIte, PCTLStarState.Sat, h6,
            (ih j hij.2 (by omega)).1 hjst .v0001 (by decide) s]
        · rw [TruthVal.le_rImp_iff_of_ne_bot _ _ (by decide), backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldState, hblk 8 (by omega), hnd]
          simp only [backBlockNode,
            show 4 + 10 * k + 6 < 4 + 10 * k + 8 ∧ backSlot j .v0011 < 4 + 10 * k + 8 by
              simp [backSlot]; omega, and_self, ↓reduceDIte, PCTLStarState.Sat, h6,
            (ih j hij.2 (by omega)).1 hjst .v0011 (by decide) s]
        · rw [TruthVal.le_rImp_iff_of_ne_bot _ _ (by decide), backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldState, hblk 7 (by omega), hnd]
          simp only [backBlockNode,
            show 4 + 10 * k + 6 < 4 + 10 * k + 7 ∧ backSlot j .v0111 < 4 + 10 * k + 7 by
              simp [backSlot]; omega, and_self, ↓reduceDIte, PCTLStarState.Sat, h6,
            (ih j hij.2 (by omega)).1 hjst .v0111 (by decide) s]
        · rw [TruthVal.v1111_le_iff, TruthVal.rImp_eq_v1111_iff, backSlot, h6]
      | stateProb op lam i =>
        classical
        rw [hnd] at hv
        have hi : i < k := hv.2.2.1
        have hipath : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2.2.2
        have hpeq : ∀ u : TruthVal, u ≠ .v0000 →
            {π | (PCTLStarDAG.unfoldPath out (backSlot i u)).Sat M π} =
              {π | u ≤ (PCTLStarDAG.unfoldPath nodes i).rEval M π} := fun u hu => by
          ext π; exact ((ih i hi (by omega)).2 hipath u hu π).symm
        have hsat_prob : ∀ (o : ℕ) (u : TruthVal), o < 4 → u ≠ .v0000 →
            backBlockNode p₀ k o (.stateProb op lam i) = .stateProb op lam (backSlot i u) →
            ((PCTLStarDAG.unfoldState out (4 + 10 * k + o)).Sat M s ↔
              op.eval (M.prob s {π | u ≤ (PCTLStarDAG.unfoldPath nodes i).rEval M π}) (lam : ℝ)) :=
          fun o u ho hu hbo => by
            rw [PCTLStarDAG.unfoldState, hblk o (by omega), hnd, hbo]
            simp only [show backSlot i u < 4 + 10 * k + o by
              cases u <;> simp [backSlot] at hu ⊢ <;> omega,
              ↓reduceDIte, PCTLStarState.Sat, hpeq u hu]
        have h0 := hsat_prob 0 .v1111 (by omega) (by decide) rfl
        have h1 := hsat_prob 1 .v0111 (by omega) (by decide) rfl
        have h2 := hsat_prob 2 .v0011 (by omega) (by decide) rfl
        have h3 := hsat_prob 3 .v0001 (by omega) (by decide) rfl
        simp only [hi, ↓reduceDIte, PCTLStarState.rEval]
        cases t
        · exact False.elim (ht rfl)
        · rw [TruthVal.le_supPred_iff _ (by decide), backSlot, PCTLStarDAG.unfoldState,
            hblk 9 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 8 < 4 + 10 * k + 9 ∧
            4 + 10 * k + 3 < 4 + 10 * k + 9 by omega, and_self, ↓reduceDIte, PCTLStarState.Sat]
          rw [PCTLStarDAG.unfoldState, hblk 8 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 7 < 4 + 10 * k + 8 ∧
            4 + 10 * k + 2 < 4 + 10 * k + 8 by omega, and_self, ↓reduceDIte, PCTLStarState.Sat]
          rw [PCTLStarDAG.unfoldState, hblk 7 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 0 < 4 + 10 * k + 7 ∧
            4 + 10 * k + 1 < 4 + 10 * k + 7 by omega, and_self, ↓reduceDIte, PCTLStarState.Sat,
            h0, h1, h2, h3]
          constructor
          · rintro ⟨b, htb, hpb⟩
            simp only [decide_eq_true_eq] at hpb
            cases b
            · exact absurd htb (by decide)
            · exact Or.inr hpb
            · exact Or.inl (Or.inr hpb)
            · exact Or.inl (Or.inl (Or.inr hpb))
            · exact Or.inl (Or.inl (Or.inl hpb))
          · rintro (((h | h) | h) | h)
            · exact ⟨.v1111, by decide, decide_eq_true h⟩
            · exact ⟨.v0111, by decide, decide_eq_true h⟩
            · exact ⟨.v0011, by decide, decide_eq_true h⟩
            · exact ⟨.v0001, by decide, decide_eq_true h⟩
        · rw [TruthVal.le_supPred_iff _ (by decide), backSlot, PCTLStarDAG.unfoldState,
            hblk 8 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 7 < 4 + 10 * k + 8 ∧
            4 + 10 * k + 2 < 4 + 10 * k + 8 by omega, and_self, ↓reduceDIte, PCTLStarState.Sat]
          rw [PCTLStarDAG.unfoldState, hblk 7 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 0 < 4 + 10 * k + 7 ∧
            4 + 10 * k + 1 < 4 + 10 * k + 7 by omega, and_self, ↓reduceDIte, PCTLStarState.Sat,
            h0, h1, h2]
          constructor
          · rintro ⟨b, htb, hpb⟩
            simp only [decide_eq_true_eq] at hpb
            cases b
            · exact absurd htb (by decide)
            · exact absurd htb (by decide)
            · exact Or.inr hpb
            · exact Or.inl (Or.inr hpb)
            · exact Or.inl (Or.inl hpb)
          · rintro ((h | h) | h)
            · exact ⟨.v1111, by decide, decide_eq_true h⟩
            · exact ⟨.v0111, by decide, decide_eq_true h⟩
            · exact ⟨.v0011, by decide, decide_eq_true h⟩
        · rw [TruthVal.le_supPred_iff _ (by decide), backSlot, PCTLStarDAG.unfoldState,
            hblk 7 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 0 < 4 + 10 * k + 7 ∧
            4 + 10 * k + 1 < 4 + 10 * k + 7 by omega, and_self, ↓reduceDIte, PCTLStarState.Sat,
            h0, h1]
          constructor
          · rintro ⟨b, htb, hpb⟩
            simp only [decide_eq_true_eq] at hpb
            cases b <;> first | exact absurd htb (by decide) | exact Or.inl hpb | exact Or.inr hpb
          · rintro (h | h)
            · exact ⟨.v1111, by decide, decide_eq_true h⟩
            · exact ⟨.v0111, by decide, decide_eq_true h⟩
        · rw [TruthVal.v1111_le_iff, TruthVal.supPred_eq_v1111_iff, decide_eq_true_eq,
            backSlot, PCTLStarDAG.unfoldState, hblk 6 (by omega), hnd]
          simp only [backBlockNode,
            show backSlot i .v1111 < 4 + 10 * k + 6 by simp [backSlot]; omega, ↓reduceDIte,
            PCTLStarState.Sat, hpeq .v1111 (by decide)]
      | pathOfState _ | pathNeg _ | pathAnd _ _ | pathOr _ _ | pathImp _ _
      | pathNext _ | pathEventually _ | pathAlways _ =>
        rw [hnd] at hst; simp at hst
    · intro hpa t ht π
      rw [PCTLStarDAG.unfoldPath, hgetk]
      cases hnd : nodes[k] with
      | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateImp _ _
      | stateProb _ _ _ =>
        rw [hnd] at hpa; simp at hpa
      | pathOfState i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have hist : (nodes[i]'(by omega)).isState = true := by
          rw [← hst_of i (by omega)]; exact hv.2
        have hu : PCTLStarDAG.unfoldPath out (backSlot k t) =
            .state (PCTLStarDAG.unfoldState out (backSlot i t)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 9 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0001 < 4 + 10 * k + 9 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 8 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0011 < 4 + 10 * k + 8 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 7 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0111 < 4 + 10 * k + 7 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 6 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 6 by simp [backSlot]; omega, ↓reduceDIte]
        rw [hu]
        simp only [hi, ↓reduceDIte, PCTLStarPath.rEval, PCTLStarPath.Sat]
        exact (ih i hi (by omega)).1 hist t ht (π 0)
      | pathNeg i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have hipa : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2
        have hu : PCTLStarDAG.unfoldPath out (backSlot k t) =
            .neg (PCTLStarDAG.unfoldPath out (backSlot i .v1111)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [show backSlot k .v0001 = 4 + 10 * k + 9 from rfl, PCTLStarDAG.unfoldPath,
              hblk 9 (by omega), hnd]
            simp only [backBlockNode, show (6 : ℕ) ≤ 9 by omega, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 9 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [show backSlot k .v0011 = 4 + 10 * k + 8 from rfl, PCTLStarDAG.unfoldPath,
              hblk 8 (by omega), hnd]
            simp only [backBlockNode, show (6 : ℕ) ≤ 8 by omega, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 8 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [show backSlot k .v0111 = 4 + 10 * k + 7 from rfl, PCTLStarDAG.unfoldPath,
              hblk 7 (by omega), hnd]
            simp only [backBlockNode, show (6 : ℕ) ≤ 7 by omega, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 7 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [show backSlot k .v1111 = 4 + 10 * k + 6 from rfl, PCTLStarDAG.unfoldPath,
              hblk 6 (by omega), hnd]
            simp only [backBlockNode, le_rfl, ↓reduceIte,
              show backSlot i .v1111 < 4 + 10 * k + 6 by simp [backSlot]; omega, ↓reduceDIte]
        rw [hu]
        simp only [hi, ↓reduceDIte, PCTLStarPath.rEval, PCTLStarPath.Sat,
          ← (ih i hi (by omega)).2 hipa .v1111 (by decide) π]
        exact TruthVal.le_rNeg_iff ht
      | pathAnd i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have hipa : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2.2.1
        have hjpa : (nodes[j]'(by omega)).isState = false := by
          rw [← hst_of j (by omega)]; exact hv.2.2.2
        have hu : PCTLStarDAG.unfoldPath out (backSlot k t) =
            .and (PCTLStarDAG.unfoldPath out (backSlot i t))
              (PCTLStarDAG.unfoldPath out (backSlot j t)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 9 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0001 < 4 + 10 * k + 9 ∧ backSlot j .v0001 < 4 + 10 * k + 9 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 8 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0011 < 4 + 10 * k + 8 ∧ backSlot j .v0011 < 4 + 10 * k + 8 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 7 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0111 < 4 + 10 * k + 7 ∧ backSlot j .v0111 < 4 + 10 * k + 7 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 6 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 6 ∧ backSlot j .v1111 < 4 + 10 * k + 6 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
        rw [hu]
        simp only [hij, and_self, ↓reduceDIte, PCTLStarPath.rEval, PCTLStarPath.Sat,
          TruthVal.le_rAnd_iff,
          (ih i hij.1 (by omega)).2 hipa t ht π, (ih j hij.2 (by omega)).2 hjpa t ht π]
      | pathOr i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have hipa : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2.2.1
        have hjpa : (nodes[j]'(by omega)).isState = false := by
          rw [← hst_of j (by omega)]; exact hv.2.2.2
        have hu : PCTLStarDAG.unfoldPath out (backSlot k t) =
            .or (PCTLStarDAG.unfoldPath out (backSlot i t))
              (PCTLStarDAG.unfoldPath out (backSlot j t)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 9 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0001 < 4 + 10 * k + 9 ∧ backSlot j .v0001 < 4 + 10 * k + 9 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 8 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0011 < 4 + 10 * k + 8 ∧ backSlot j .v0011 < 4 + 10 * k + 8 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 7 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0111 < 4 + 10 * k + 7 ∧ backSlot j .v0111 < 4 + 10 * k + 7 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 6 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 6 ∧ backSlot j .v1111 < 4 + 10 * k + 6 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
        rw [hu]
        simp only [hij, and_self, ↓reduceDIte, PCTLStarPath.rEval, PCTLStarPath.Sat,
          TruthVal.le_rOr_iff,
          (ih i hij.1 (by omega)).2 hipa t ht π, (ih j hij.2 (by omega)).2 hjpa t ht π]
      | pathImp i j =>
        rw [hnd] at hv
        have hij : i < k ∧ j < k := ⟨hv.1, hv.2.1⟩
        have hipa : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2.2.1
        have hjpa : (nodes[j]'(by omega)).isState = false := by
          rw [← hst_of j (by omega)]; exact hv.2.2.2
        have h6 : (PCTLStarDAG.unfoldPath out (4 + 10 * k + 6)).Sat M π ↔
            (PCTLStarDAG.unfoldPath nodes i).rEval M π ≤
              (PCTLStarDAG.unfoldPath nodes j).rEval M π := by
          have hu6 : PCTLStarDAG.unfoldPath out (4 + 10 * k + 6) =
              .and (.and (.imp (PCTLStarDAG.unfoldPath out (backSlot i .v1111))
                          (PCTLStarDAG.unfoldPath out (backSlot j .v1111)))
                        (.imp (PCTLStarDAG.unfoldPath out (backSlot i .v0111))
                          (PCTLStarDAG.unfoldPath out (backSlot j .v0111))))
                   (.and (.imp (PCTLStarDAG.unfoldPath out (backSlot i .v0011))
                          (PCTLStarDAG.unfoldPath out (backSlot j .v0011)))
                        (.imp (PCTLStarDAG.unfoldPath out (backSlot i .v0001))
                          (PCTLStarDAG.unfoldPath out (backSlot j .v0001)))) := by
            rw [PCTLStarDAG.unfoldPath, hblk 6 (by omega), hnd]
            simp only [backBlockNode, show 4 + 10 * k + 4 < 4 + 10 * k + 6 ∧
              4 + 10 * k + 5 < 4 + 10 * k + 6 by omega, and_self, ↓reduceDIte]
            rw [PCTLStarDAG.unfoldPath, hblk 4 (by omega), hnd,
              PCTLStarDAG.unfoldPath, hblk 5 (by omega), hnd]
            simp only [backBlockNode,
              show 4 + 10 * k + 0 < 4 + 10 * k + 4 ∧ 4 + 10 * k + 1 < 4 + 10 * k + 4 by omega,
              show 4 + 10 * k + 2 < 4 + 10 * k + 5 ∧ 4 + 10 * k + 3 < 4 + 10 * k + 5 by omega,
              and_self, ↓reduceDIte]
            rw [PCTLStarDAG.unfoldPath, hblk 0 (by omega), hnd,
              PCTLStarDAG.unfoldPath, hblk 1 (by omega), hnd,
              PCTLStarDAG.unfoldPath, hblk 2 (by omega), hnd,
              PCTLStarDAG.unfoldPath, hblk 3 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 0 ∧ backSlot j .v1111 < 4 + 10 * k + 0 by
                simp [backSlot]; omega,
              show backSlot i .v0111 < 4 + 10 * k + 1 ∧ backSlot j .v0111 < 4 + 10 * k + 1 by
                simp [backSlot]; omega,
              show backSlot i .v0011 < 4 + 10 * k + 2 ∧ backSlot j .v0011 < 4 + 10 * k + 2 by
                simp [backSlot]; omega,
              show backSlot i .v0001 < 4 + 10 * k + 3 ∧ backSlot j .v0001 < 4 + 10 * k + 3 by
                simp [backSlot]; omega, and_self, ↓reduceDIte]
          rw [hu6]
          simp only [PCTLStarPath.Sat,
            ← (ih i hij.1 (by omega)).2 hipa .v1111 (by decide) π,
            ← (ih i hij.1 (by omega)).2 hipa .v0111 (by decide) π,
            ← (ih i hij.1 (by omega)).2 hipa .v0011 (by decide) π,
            ← (ih i hij.1 (by omega)).2 hipa .v0001 (by decide) π,
            ← (ih j hij.2 (by omega)).2 hjpa .v1111 (by decide) π,
            ← (ih j hij.2 (by omega)).2 hjpa .v0111 (by decide) π,
            ← (ih j hij.2 (by omega)).2 hjpa .v0011 (by decide) π,
            ← (ih j hij.2 (by omega)).2 hjpa .v0001 (by decide) π]
          exact (hle_imp_equiv _ _).symm
        simp only [hij, and_self, ↓reduceDIte, PCTLStarPath.rEval]
        cases t
        · exact False.elim (ht rfl)
        · rw [TruthVal.le_rImp_iff_of_ne_bot _ _ (by decide), backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 9 (by omega), hnd]
          simp only [backBlockNode,
            show 4 + 10 * k + 6 < 4 + 10 * k + 9 ∧ backSlot j .v0001 < 4 + 10 * k + 9 by
              simp [backSlot]; omega, and_self, ↓reduceDIte, PCTLStarPath.Sat, h6,
            (ih j hij.2 (by omega)).2 hjpa .v0001 (by decide) π]
        · rw [TruthVal.le_rImp_iff_of_ne_bot _ _ (by decide), backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 8 (by omega), hnd]
          simp only [backBlockNode,
            show 4 + 10 * k + 6 < 4 + 10 * k + 8 ∧ backSlot j .v0011 < 4 + 10 * k + 8 by
              simp [backSlot]; omega, and_self, ↓reduceDIte, PCTLStarPath.Sat, h6,
            (ih j hij.2 (by omega)).2 hjpa .v0011 (by decide) π]
        · rw [TruthVal.le_rImp_iff_of_ne_bot _ _ (by decide), backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 7 (by omega), hnd]
          simp only [backBlockNode,
            show 4 + 10 * k + 6 < 4 + 10 * k + 7 ∧ backSlot j .v0111 < 4 + 10 * k + 7 by
              simp [backSlot]; omega, and_self, ↓reduceDIte, PCTLStarPath.Sat, h6,
            (ih j hij.2 (by omega)).2 hjpa .v0111 (by decide) π]
        · rw [TruthVal.v1111_le_iff, TruthVal.rImp_eq_v1111_iff, backSlot, h6]
      | pathNext i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have hipa : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2
        have hu : PCTLStarDAG.unfoldPath out (backSlot k t) =
            .next (PCTLStarDAG.unfoldPath out (backSlot i t)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 9 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0001 < 4 + 10 * k + 9 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 8 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0011 < 4 + 10 * k + 8 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 7 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0111 < 4 + 10 * k + 7 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 6 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 6 by simp [backSlot]; omega, ↓reduceDIte]
        rw [hu]
        simp only [hi, ↓reduceDIte, PCTLStarPath.rEval, PCTLStarPath.Sat]
        exact (ih i hi (by omega)).2 hipa t ht (DTMC.shiftPath π)
      | pathEventually i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have hipa : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2
        have hu : PCTLStarDAG.unfoldPath out (backSlot k t) =
            .eventually (PCTLStarDAG.unfoldPath out (backSlot i t)) := by
          cases t
          · exact False.elim (ht rfl)
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 9 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0001 < 4 + 10 * k + 9 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 8 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0011 < 4 + 10 * k + 8 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 7 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v0111 < 4 + 10 * k + 7 by simp [backSlot]; omega, ↓reduceDIte]
          · rw [backSlot, PCTLStarDAG.unfoldPath, hblk 6 (by omega), hnd]
            simp only [backBlockNode,
              show backSlot i .v1111 < 4 + 10 * k + 6 by simp [backSlot]; omega, ↓reduceDIte]
        rw [hu]
        simp only [hi, ↓reduceDIte, PCTLStarPath.Sat]
        rw [PCTLStarPath.le_rEval_eventually_iff M π _ ht]
        exact exists_congr fun n => (ih i hi (by omega)).2 hipa t ht (DTMC.suffixPath π n)
      | pathAlways i =>
        rw [hnd] at hv
        have hi : i < k := hv.1
        have hipa : (nodes[i]'(by omega)).isState = false := by
          rw [← hst_of i (by omega)]; exact hv.2
        have hsuf : ∀ m r, DTMC.suffixPath (DTMC.suffixPath π m) r = DTMC.suffixPath π (m + r) :=
          DTMC.suffixPath_suffixPath π
        simp only [hi, ↓reduceDIte]
        cases t
        · exact False.elim (ht rfl)
        · rw [(PCTLStarPath.le_rEval_always_iff M π _).2.2.2, backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 9 (by omega), hnd]
          simp only [backBlockNode,
            show backSlot i .v0001 < 4 + 10 * k + 9 by simp [backSlot]; omega, ↓reduceDIte,
            PCTLStarPath.Sat]
          exact exists_congr fun n => (ih i hi (by omega)).2 hipa .v0001 (by decide) _
        · rw [(PCTLStarPath.le_rEval_always_iff M π _).2.2.1, backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 8 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 1 < 4 + 10 * k + 8 by omega, ↓reduceDIte,
            PCTLStarPath.Sat]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 1 (by omega), hnd]
          simp only [backBlockNode,
            show backSlot i .v0011 < 4 + 10 * k + 1 by simp [backSlot]; omega, ↓reduceDIte,
            PCTLStarPath.Sat]
          constructor
          · intro h m
            obtain ⟨n, hnm, hn⟩ := h m
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
            exact ⟨r, (ih i hi (by omega)).2 hipa .v0011 (by decide) _ |>.mp
              (by simpa [hsuf] using hn)⟩
          · intro h m
            obtain ⟨r, hr⟩ := h m
            exact ⟨m + r, Nat.le_add_right m r,
              (ih i hi (by omega)).2 hipa .v0011 (by decide) _ |>.mpr (by simpa [hsuf] using hr)⟩
        · rw [(PCTLStarPath.le_rEval_always_iff M π _).2.1, backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 7 (by omega), hnd]
          simp only [backBlockNode, show 4 + 10 * k + 0 < 4 + 10 * k + 7 by omega, ↓reduceDIte,
            PCTLStarPath.Sat]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 0 (by omega), hnd]
          simp only [backBlockNode,
            show backSlot i .v0111 < 4 + 10 * k + 0 by simp [backSlot]; omega, ↓reduceDIte,
            PCTLStarPath.Sat]
          constructor
          · rintro ⟨m, hm⟩
            exact ⟨m, fun r => (ih i hi (by omega)).2 hipa .v0111 (by decide) _ |>.mp
              (by simpa [hsuf] using hm (m + r) (Nat.le_add_right m r))⟩
          · rintro ⟨m, hm⟩
            refine ⟨m, fun n hnm => ?_⟩
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
            exact (ih i hi (by omega)).2 hipa .v0111 (by decide) _ |>.mpr
              (by simpa [hsuf] using hm r)
        · rw [(PCTLStarPath.le_rEval_always_iff M π _).1, backSlot]
          conv_rhs => rw [PCTLStarDAG.unfoldPath, hblk 6 (by omega), hnd]
          simp only [backBlockNode,
            show backSlot i .v1111 < 4 + 10 * k + 6 by simp [backSlot]; omega, ↓reduceDIte,
            PCTLStarPath.Sat]
          exact forall_congr' fun n => (ih i hi (by omega)).2 hipa .v1111 (by decide) _

/-- Semantic correctness of the backward DAG translation `rPCTL* → PCTL*(◇,□)`. -/
theorem rpctlStarToPCTLStarDAG_sem {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {numAP : ℕ} (p₀ : ℕ) (D : RPCTLStarDAG) (hD : D.Valid numAP) (t : TruthVal)
    (M : DTMC S ℕ) (s : S) :
    t ≤ D.toFormula.rEval M s ↔ (rpctlStarToPCTLStarDAG p₀ D t).toFormula.Sat M s := by
  cases t with
  | v0000 =>
    have h2 : (rpctlStarToPCTLStarDAG p₀ D .v0000).toFormula =
        .or (.atom p₀) (.neg (.atom p₀)) := by
      simp only [PCTLStarDAG.toFormula_eq_unfoldState, rpctlStarToPCTLStarDAG, backSlot]
      rw [PCTLStarDAG.unfoldState, getD_map_range' _ _ (by omega)]
      simp only [backNodeAt, show (0 : ℕ) < 2 ∧ (1 : ℕ) < 2 by omega, and_self, ↓reduceDIte]
      rw [PCTLStarDAG.unfoldState, getD_map_range' _ _ (by omega),
        PCTLStarDAG.unfoldState, getD_map_range' _ _ (by omega)]
      simp only [backNodeAt, show (0 : ℕ) < 1 by omega, ↓reduceDIte]
      rw [PCTLStarDAG.unfoldState, getD_map_range' _ _ (by omega)]
      rfl
    rw [h2]
    simp [PCTLStarState.Sat, TruthVal.v0000_le, em]
  | v0001 | v0011 | v0111 | v1111 =>
    have hst : (D.nodes[D.root]'hD.1).isState = true := by
      rw [← List.getD_eq_getElem D.nodes (.stateAtom 0) hD.1]; exact hD.2.1
    exact (backDAG_unfold_sem M p₀ D.nodes hD.2.2 D.root hD.1).1 hst _ (by decide) s


end Papers.arxiv_2306_05806
