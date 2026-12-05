module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Arianne Meijer - van de
   Griend, Veli Mäkinen, "From Bit-Parallelism to Quantum String Matching for Labelled Graphs",
   arXiv:2302.02848, https://arxiv.org/abs/2302.02848. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2302_02848.Defs
public import Papers.arxiv_2302_02848.PlainText

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Bit-Parallel Algorithm for Level DAGs (Section 5.3, Appendices A & B)

This module formalizes the quantum bit-parallel state-preparation circuit of Algorithm 2
(`alg:quantumSMLG`, `main.tex:350–458` and Appendix B, `main.tex:548–632`), proves Lemmas 2 and 3
(`lemma:forinvariant-Vi` and `lemma:forinvariant-Ri`, `main.tex:465–510`), and establishes both
non-power-of-two reductions of Appendix A (`appendix:power-of-two`, `main.tex:543–546`):

- **Register layout (`SMLGConfig`)**:
  Qubit and quantum-register basis `J, I, C, M, A, B, V_i, V'_i, R_i, R'_i, E_{i,d}` depending only
  on `(n, inDeg, α, N_sup)` so level DAGs sharing the same underlying topology inhabit the exact
  same Hilbert space.
- **Exact reversible gate implementations**:
  `SourceNodesInit` (`smlgSourceNodesInit`), `OperationOne` (`smlgOperationOne`), `OperationTwo`
  (`smlgOperationTwo`), `OperationThree` (`smlgOperationThree`), `IncreaseI` (`smlgIncreaseI`),
  and `OperationFour` / `IncreaseJ` (`smlgIncreaseJ`).
- **Lemma 2 (`lemma_forinvariant_Vi`, Invariant 1, `main.tex:465–468`)**:
  During level `l` after `OperationTwo` (and before `OperationThree`), every visited node `v_i` in
  level `l` has qubit `V_i = true` in the branch where `J = j < |P|` iff `P[0..j]` matches a path
  ending at `v_i`.
- **Lemma 3 (`lemma_forinvariant_Ri`, Invariant 2, `main.tex:499–502`)**:
  For `2 ≤ |P| ≤ N_sup`, after the outer loop, `∃ j, R_t[j] = true` iff `P` has a match ending at
  some node `v_i` with `i ≤ t` (in particular, at `t = n - 1`, iff `HasGraphMatch G P`).
- **Appendix A reductions (`main.tex:543–546`)**:
  - Padded-QRAM reduction (`smlg_paddedQRAM_correctness`) for arbitrary `|P| ≤ N_sup`.
  - Classical `$`-padding level-DAG reduction (`dollarPadDAG`, `smlg_dollarPadding_reduction`) with
    exact vertex and edge counts.
-/

public section

namespace Papers.arxiv_2302_02848

open Finset

/-! ### Helper Combinators and Level-Indexing Lemmas -/

/-- Compose a list of permutations in execution order (head applied first). -/
def composePermList {β : Type*} : List (Equiv.Perm β) → Equiv.Perm β
  | [] => 1
  | p :: ps => composePermList ps * p

@[simp] theorem composePermList_nil {β : Type*} :
    composePermList ([] : List (Equiv.Perm β)) = 1 := by
  rfl

@[simp] theorem composePermList_cons {β : Type*} (p : Equiv.Perm β) (ps : List (Equiv.Perm β)) :
    composePermList (p :: ps) = composePermList ps * p := by
  rfl

theorem composePermList_append {β : Type*} (ps qs : List (Equiv.Perm β)) :
    composePermList (ps ++ qs) = composePermList qs * composePermList ps := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih, mul_assoc]

/-- Every vertex at level `l ≥ 1` has strictly positive topological index `0 < v.val`. -/
theorem IndexedLevelDAG.val_pos_of_layer_pos {α : Type*} (G : IndexedLevelDAG α)
    {v : Fin G.numVertices} (hv : 0 < G.toLayered.layer v) : 0 < v.val := by
  obtain ⟨u, hu⟩ := G.exists_inNeighbor_of_layer_pos hv
  have hlt := G.adj_lt hu
  omega

/-- Number of vertices in levels `< k` of `G`: `∑_{λ < k} |L_λ|`. -/
def levelPrefixCount {α : Type*} (G : IndexedLevelDAG α) (k : ℕ) : ℕ :=
  ((List.range k).map fun l ↦ (G.levelVertices l).length).sum

@[simp] theorem levelPrefixCount_zero {α : Type*} (G : IndexedLevelDAG α) :
    levelPrefixCount G 0 = 0 := by
  rfl

theorem levelPrefixCount_succ {α : Type*} (G : IndexedLevelDAG α) (k : ℕ) :
    levelPrefixCount G (k + 1) = levelPrefixCount G k + (G.levelVertices k).length := by
  simp [levelPrefixCount, List.range_succ]

theorem levelPrefixCount_numLevels {α : Type*} (G : IndexedLevelDAG α) :
    levelPrefixCount G G.numLevels = G.numVertices :=
  G.sum_levelVertices_length

private theorem list_range_split {k n : ℕ} (hk : k ≤ n) :
    List.range n = List.range k ++ List.range' k (n - k) := by
  rw [List.range_eq_range', List.range_eq_range']
  have h := List.range'_append (s := 0) (m := k) (n := n - k) (step := 1)
  simp only [Nat.one_mul, Nat.zero_add, show k + (n - k) = n by omega] at h
  exact h.symm

theorem levelPrefixCount_le_numVertices {α : Type*} (G : IndexedLevelDAG α) {k : ℕ}
    (hk : k ≤ G.numLevels) : levelPrefixCount G k ≤ G.numVertices := by
  rw [← levelPrefixCount_numLevels G]
  have hsplit := list_range_split hk
  simp only [levelPrefixCount, hsplit, List.map_append, List.sum_append]
  omega

/-- The `x`-th vertex in `G.levelVertices l` has topological index `levelPrefixCount G l + x`. -/
theorem levelVertices_getElem_val {α : Type*} (G : IndexedLevelDAG α) {l : ℕ}
    (hl : l < G.numLevels) {x : ℕ} (hx : x < (G.levelVertices l).length) :
    ((G.levelVertices l)[x]'hx).val = levelPrefixCount G l + x := by
  have hrange : List.range G.numLevels =
      List.range l ++ l :: List.range' (l + 1) (G.numLevels - (l + 1)) := by
    rw [list_range_split (Nat.le_of_lt hl)]
    congr 1
    have hpos : G.numLevels - l = (G.numLevels - (l + 1)) + 1 := by omega
    rw [hpos, List.range'_succ]
  have hflat := G.flatMap_levelVertices_eq_finRange
  rw [hrange, List.flatMap_append, List.flatMap_cons] at hflat
  have hprelen : ((List.range l).flatMap G.levelVertices).length = levelPrefixCount G l := by
    simp [levelPrefixCount, List.length_flatMap]
  have hpos_lt : levelPrefixCount G l + x < G.numVertices := by
    have hlen := congrArg List.length hflat
    simp only [List.length_append, List.length_finRange, hprelen] at hlen
    omega
  have hget := congrArg (fun xs ↦ xs[levelPrefixCount G l + x]?) hflat
  rw [List.getElem?_append_right (by omega), hprelen, Nat.add_sub_cancel_left,
    List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem (by simpa using hpos_lt), List.getElem_finRange] at hget
  have heq := Option.some.inj hget
  exact congrArg Fin.val heq

/-- Vertices in levels `< k` are precisely those with index `< levelPrefixCount G k`. -/
theorem val_lt_levelPrefixCount_iff {α : Type*} (G : IndexedLevelDAG α) {k : ℕ}
    (hk : k ≤ G.numLevels) (v : Fin G.numVertices) :
    v.val < levelPrefixCount G k ↔ G.toLayered.layer v < k := by
  have hrange := list_range_split hk
  have hflat := G.flatMap_levelVertices_eq_finRange
  rw [hrange, List.flatMap_append] at hflat
  have hprelen : ((List.range k).flatMap G.levelVertices).length = levelPrefixCount G k := by
    simp [levelPrefixCount, List.length_flatMap]
  constructor
  · intro hv
    have hget := congrArg (fun xs ↦ xs[v.val]?) hflat
    rw [List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega : v.val < ((List.range k).flatMap G.levelVertices).length),
      List.getElem?_eq_getElem (by simp), List.getElem_finRange] at hget
    have hvmem : v ∈ (List.range k).flatMap G.levelVertices := by
      have heq : ((List.range k).flatMap G.levelVertices)[v.val]'(by omega) = v :=
        Option.some.inj hget
      rw [← heq]
      exact List.getElem_mem _
    obtain ⟨l, hl, hvl⟩ := List.mem_flatMap.mp hvmem
    rw [List.mem_range] at hl
    rw [G.mem_levelVertices_iff] at hvl
    omega
  · intro hlt
    have hvmem : v ∈ (List.range k).flatMap G.levelVertices :=
      List.mem_flatMap.mpr ⟨G.toLayered.layer v, List.mem_range.mpr hlt,
        G.mem_levelVertices_iff.mpr rfl⟩
    obtain ⟨idx, hidx, hget_eq⟩ := List.mem_iff_getElem.mp hvmem
    have hget := congrArg (fun xs ↦ xs[idx]?) hflat
    rw [List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx, hget_eq,
      List.getElem?_eq_getElem (by
        have hlen := congrArg List.length hflat
        simp only [List.length_append, List.length_finRange] at hlen
        simp; omega),
      List.getElem_finRange] at hget
    have heq := congrArg Fin.val (Option.some.inj hget)
    dsimp at heq
    omega

/-! ### Register Layout and Reversible Gates of Algorithm 2 (`main.tex:298–458, 548–632`) -/

/-- Computational-basis configuration of Algorithm 2 (`main.tex:298`):
quantum registers `J, I, C`, auxiliary qubits `M, A, B`, node qubits `V_i, V'_i, R_i, R'_i`, and
edge-OR qubits `E_{i, d}`. Parameterized only by `(n, inDeg, α, N_sup)` so level DAGs with the
same graph topology and different labels share the exact same Hilbert space. -/
@[ext] structure SMLGConfig (n : ℕ) (inDeg : Fin n → ℕ) (α : Type*) (N_sup : ℕ) where
  /-- Pattern-position register `J ∈ [0, N_sup - 1]`. -/
  regJ : Fin N_sup
  /-- Node-index register `I ∈ [0, n]`. -/
  regI : Fin (n + 1)
  /-- Node-label register `C` (`none` = `|0⟩`, `some a` = `|a⟩`). -/
  regC : Option α
  /-- Character-matrix entry qubit `M`. -/
  regM : Bool
  /-- Zero-position indicator qubit `A` (`δ_{0, j}`). -/
  regA : Bool
  /-- Pattern-end indicator qubit `B` (`δ_{m - 1, j}`). -/
  regB : Bool
  /-- Node prefix-match qubits `V_0, ..., V_{n - 1}`. -/
  regV : Fin n → Bool
  /-- Intermediate node qubits `V'_0, ..., V'_{n - 1}`. -/
  regV' : Fin n → Bool
  /-- Cumulative full-match qubits `R_0, ..., R_{n - 1}`. -/
  regR : Fin n → Bool
  /-- Local full-match qubits `R'_0, ..., R'_{n - 1}`. -/
  regR' : Fin n → Bool
  /-- Edge-OR accumulation qubits `E_{i, d}` (`0 ≤ d < D_i`). -/
  regE : (i : Fin n) → Fin (inDeg i) → Bool
  deriving DecidableEq

/-- Equivalence splitting `SMLGConfig` into its pattern-index register `J` and the remaining
registers, used both for `Fintype` and for formalizing decoupled `J`-only diffusion unitaries. -/
def SMLGConfig.splitRegJ (n : ℕ) (inDeg : Fin n → ℕ) (α : Type*) (N_sup : ℕ) :
    SMLGConfig n inDeg α N_sup ≃
      Fin N_sup ×
        (Fin (n + 1) × Option α × Bool × Bool × Bool ×
          (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ×
          ((i : Fin n) → Fin (inDeg i) → Bool)) where
  toFun c := (c.regJ, c.regI, c.regC, c.regM, c.regA, c.regB,
    c.regV, c.regV', c.regR, c.regR', c.regE)
  invFun | (j, i, c, m, a, b, v, v', r, r', e) => ⟨j, i, c, m, a, b, v, v', r, r', e⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem SMLGConfig.splitRegJ_apply {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ}
    (c : SMLGConfig n inDeg α N_sup) :
    SMLGConfig.splitRegJ n inDeg α N_sup c =
      (c.regJ, c.regI, c.regC, c.regM, c.regA, c.regB,
        c.regV, c.regV', c.regR, c.regR', c.regE) := by
  rfl

@[simp] theorem SMLGConfig.splitRegJ_symm_regR {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ}
    (j : Fin N_sup) (i : Fin (n + 1)) (c : Option α) (m a b : Bool)
    (v v' r r' : Fin n → Bool) (e : (k : Fin n) → Fin (inDeg k) → Bool) :
    ((SMLGConfig.splitRegJ n inDeg α N_sup).symm
      (j, i, c, m, a, b, v, v', r, r', e)).regR = r := by
  rfl

instance (n : ℕ) (inDeg : Fin n → ℕ) (α : Type*) [Fintype α] (N_sup : ℕ) :
    Fintype (SMLGConfig n inDeg α N_sup) :=
  Fintype.ofEquiv _ (SMLGConfig.splitRegJ n inDeg α N_sup).symm

/-- Character-matrix QRAM entry `m_{c, j}`: equals `decide (P[j] = c)` for `j < |P|`, and `true`
on the padded substates `|P| ≤ j < N_sup` per Appendix A (`main.tex:543`). -/
def charMatrixEntry {α : Type*} [DecidableEq α] (P : List α) (c : α) (j : ℕ) : Bool :=
  if h : j < P.length then decide (P[j] = c) else true

/-- Generalized Toffoli toggling `A` iff `J = 0` (`main.tex:302, 561, 622, 629`). -/
def smlgToggleA {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} :
    Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c := { c with regA := c.regA ^^ decide (c.regJ.val = 0) }
  invFun c := { c with regA := c.regA ^^ decide (c.regJ.val = 0) }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- Generalized Toffoli toggling `B` iff `0 < m ∧ J = m - 1` (`main.tex:302, 564, 623, 630`). -/
def smlgToggleB {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} (m : ℕ) :
    Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c := { c with regB := c.regB ^^ decide (0 < m ∧ c.regJ.val = m - 1) }
  invFun c := { c with regB := c.regB ^^ decide (0 < m ∧ c.regJ.val = m - 1) }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- Modular increment of register `J` by `1 mod N_sup` (`main.tex:626`). -/
def smlgIncJ {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} (hN : 0 < N_sup) :
    Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c := { c with regJ := finModSuccPerm hN c.regJ }
  invFun c := { c with regJ := (finModSuccPerm hN).symm c.regJ }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- **`IncreaseJ` / `OperationFour`** (`main.tex:453–455, 620–631`): resets `A` and `B`, increments
`J` mod `N_sup`, and reinitializes `A` and `B` (5 Word-QRAM operations). -/
def smlgIncreaseJ {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ}
    (hN : 0 < N_sup) (m : ℕ) : Equiv.Perm (SMLGConfig n inDeg α N_sup) :=
  composePermList [smlgToggleA, smlgToggleB m, smlgIncJ hN, smlgToggleA, smlgToggleB m]

/-- QRAM read/uncompute of node label `ℓ(v_I)` into `C` (`main.tex:410, 569, 581, 603`). -/
def smlgReadLabel {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) {N_sup : ℕ} :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) where
  toFun c :=
    { c with
      regC := if h : c.regI.val < G.numVertices then
        swapNoneSome (G.label ⟨c.regI.val, h⟩) c.regC else c.regC }
  invFun c :=
    { c with
      regC := if h : c.regI.val < G.numVertices then
        swapNoneSome (G.label ⟨c.regI.val, h⟩) c.regC else c.regC }
  left_inv c := by
    apply SMLGConfig.ext <;> try rfl
    dsimp
    split_ifs with h
    · exact swapNoneSome_involutive _ _
    · rfl
  right_inv c := by
    apply SMLGConfig.ext <;> try rfl
    dsimp
    split_ifs with h
    · exact swapNoneSome_involutive _ _
    · rfl

/-- QRAM XOR read/uncompute of `m_{C, J}` into `M` (`main.tex:410, 572, 579, 601`). -/
def smlgReadMatrix {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} [DecidableEq α]
    (P : List α) {N_sup : ℕ} : Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c :=
    { c with regM := c.regM ^^ (c.regC.elim false fun a ↦ charMatrixEntry P a c.regJ.val) }
  invFun c :=
    { c with regM := c.regM ^^ (c.regC.elim false fun a ↦ charMatrixEntry P a c.regJ.val) }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- Toffoli gate `(M, A → V_i)` in `SourceNodesInit` (`main.tex:575`). -/
def smlgToffoliSource {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} (i : Fin n) :
    Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c := { c with regV := Function.update c.regV i (c.regV i ^^ (c.regM && c.regA)) }
  invFun c := { c with regV := Function.update c.regV i (c.regV i ^^ (c.regM && c.regA)) }
  left_inv c := by
    ext k <;> try rfl
    by_cases h : k = i <;> simp [Function.update, h]
  right_inv c := by
    ext k <;> try rfl
    by_cases h : k = i <;> simp [Function.update, h]

/-- Modular increment of node-index register `I` (`main.tex:584, 606`). -/
def smlgIncI {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} :
    Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c := { c with regI := finModSuccPerm (Nat.succ_pos n) c.regI }
  invFun c := { c with regI := (finModSuccPerm (Nat.succ_pos n)).symm c.regI }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- One node step inside `SourceNodesInit` (`main.tex:567–585`, 6 Word-QRAM ops). -/
def smlgSourceNodeStep {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (i : Fin G.numVertices) :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  composePermList
    [smlgReadLabel G, smlgReadMatrix P, smlgToffoliSource i,
      smlgReadMatrix P, smlgReadLabel G, smlgIncI]

/-- **`SourceNodesInit`** (`main.tex:558–586`): initializes `A` and `B`, then initializes `V_i`
for every source node `i ∈ L_0`. -/
def smlgSourceNodesInit {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} : Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  composePermList
    ([smlgToggleA, smlgToggleB P.length] ++ (G.levelVertices 0).map (smlgSourceNodeStep G P))

/-- `CX` copying `V_{in_i(0)}` into `E_{i, 0}` (`main.tex:413`). -/
def smlgCopyFirstEdge {α : Type*} (G : IndexedLevelDAG α) {N_sup : ℕ}
    (i : Fin G.numVertices) (hi : 0 < G.inDeg i) :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) where
  toFun c :=
    let u := (G.inNeighbors i)[0]'(by rw [G.length_inNeighbors]; exact hi)
    { c with
      regE := Function.update c.regE i
        (Function.update (c.regE i) ⟨0, hi⟩ (c.regE i ⟨0, hi⟩ ^^ c.regV u)) }
  invFun c :=
    let u := (G.inNeighbors i)[0]'(by rw [G.length_inNeighbors]; exact hi)
    { c with
      regE := Function.update c.regE i
        (Function.update (c.regE i) ⟨0, hi⟩ (c.regE i ⟨0, hi⟩ ^^ c.regV u)) }
  left_inv c := by
    ext k d <;> try rfl
    by_cases hk : k = i
    · subst hk
      by_cases hd : d = ⟨0, hi⟩ <;> simp [Function.update, hd]
    · simp [Function.update, hk]
  right_inv c := by
    ext k d <;> try rfl
    by_cases hk : k = i
    · subst hk
      by_cases hd : d = ⟨0, hi⟩ <;> simp [Function.update, hd]
    · simp [Function.update, hk]

/-- De Morgan reversible OR gate writing `V_{in_i(d)} ∨ E_{i, d - 1}` into `E_{i, d}`
(`main.tex:419`). -/
def smlgOrNextEdge {α : Type*} (G : IndexedLevelDAG α) {N_sup : ℕ}
    (i : Fin G.numVertices) (d : ℕ) (hd0 : 0 < d) (hdlt : d < G.inDeg i) :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) where
  toFun c :=
    let u := (G.inNeighbors i)[d]'(by rw [G.length_inNeighbors]; exact hdlt)
    { c with
      regE := Function.update c.regE i
        (Function.update (c.regE i) ⟨d, hdlt⟩
          (deMorganOrBit (c.regE i ⟨d - 1, by omega⟩) (c.regV u) (c.regE i ⟨d, hdlt⟩))) }
  invFun c :=
    let u := (G.inNeighbors i)[d]'(by rw [G.length_inNeighbors]; exact hdlt)
    { c with
      regE := Function.update c.regE i
        (Function.update (c.regE i) ⟨d, hdlt⟩
          (deMorganOrBit (c.regE i ⟨d - 1, by omega⟩) (c.regV u) (c.regE i ⟨d, hdlt⟩))) }
  left_inv c := by
    ext k e <;> try rfl
    by_cases hk : k = i
    · subst hk
      have hne : (⟨d - 1, by omega⟩ : Fin (G.inDeg k)) ≠ ⟨d, hdlt⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      by_cases he : e = ⟨d, hdlt⟩
      · subst he
        simp only [Function.update_self, Function.update_of_ne hne]
        exact deMorganOrBit_involutive _ _ _
      · simp [Function.update, he]
    · simp [Function.update, hk]
  right_inv c := by
    ext k e <;> try rfl
    by_cases hk : k = i
    · subst hk
      have hne : (⟨d - 1, by omega⟩ : Fin (G.inDeg k)) ≠ ⟨d, hdlt⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      by_cases he : e = ⟨d, hdlt⟩
      · subst he
        simp only [Function.update_self, Function.update_of_ne hne]
        exact deMorganOrBit_involutive _ _ _
      · simp [Function.update, he]
    · simp [Function.update, hk]

/-- Prefix of the edge-OR loop in `OperationOne` up to edge index `k` (`k < G.inDeg i`). -/
def smlgOrEdgesPrefix {α : Type*} (G : IndexedLevelDAG α) {N_sup : ℕ}
    (i : Fin G.numVertices) : (k : ℕ) → k < G.inDeg i →
      Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup)
  | 0, hk => smlgCopyFirstEdge G i hk
  | k + 1, hk =>
      smlgOrNextEdge G i (k + 1) (Nat.succ_pos k) hk * smlgOrEdgesPrefix G i k (by omega)

/-- Full edge-OR accumulation for all in-neighbors of `v_i` (`main.tex:412–421`). -/
def smlgOrEdgesPerm {α : Type*} (G : IndexedLevelDAG α) {N_sup : ℕ}
    (i : Fin G.numVertices) (hi : 0 < G.inDeg i) :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  smlgOrEdgesPrefix G i (G.inDeg i - 1) (by omega)

/-- De Morgan reversible OR gate writing `E_{i, D_i - 1} ∨ A` into `V'_i` (`main.tex:423`). -/
def smlgOrWithA {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ}
    (i : Fin n) (hi : 0 < inDeg i) : Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c :=
    { c with
      regV' := Function.update c.regV' i
        (deMorganOrBit (c.regE i ⟨inDeg i - 1, by omega⟩) c.regA (c.regV' i)) }
  invFun c :=
    { c with
      regV' := Function.update c.regV' i
        (deMorganOrBit (c.regE i ⟨inDeg i - 1, by omega⟩) c.regA (c.regV' i)) }
  left_inv c := by
    ext k <;> try rfl
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact deMorganOrBit_involutive _ _ _
    · simp [Function.update, hk]
  right_inv c := by
    ext k <;> try rfl
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact deMorganOrBit_involutive _ _ _
    · simp [Function.update, hk]

/-- **`OperationOne`** (`main.tex:407–425`): reads `ℓ(v_i)` and `m_{ℓ(v_i), j}`, ORs all
in-neighbor qubits `V_u` into `E_{i, D_i - 1}`, and ORs with `A` into `V'_i`. -/
def smlgOperationOne {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (i : Fin G.numVertices) (hi : 0 < G.inDeg i) :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  composePermList [smlgReadLabel G, smlgReadMatrix P, smlgOrEdgesPerm G i hi, smlgOrWithA i hi]

/-- **`OperationTwo`** (`main.tex:427–430`): Toffoli gate `(M, V'_i → V_i)`. -/
def smlgOperationTwo {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} (i : Fin n) :
    Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c := { c with regV := Function.update c.regV i (c.regV i ^^ (c.regM && c.regV' i)) }
  invFun c := { c with regV := Function.update c.regV i (c.regV i ^^ (c.regM && c.regV' i)) }
  left_inv c := by
    ext k <;> try rfl
    by_cases hk : k = i <;> simp [Function.update, hk]
  right_inv c := by
    ext k <;> try rfl
    by_cases hk : k = i <;> simp [Function.update, hk]

/-- Toffoli gate `(V_i, B → R'_i)` inside `OperationThree` (`main.tex:435–436`). -/
def smlgToffoliR' {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} (i : Fin n) :
    Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c := { c with regR' := Function.update c.regR' i (c.regR' i ^^ (c.regV i && c.regB)) }
  invFun c := { c with regR' := Function.update c.regR' i (c.regR' i ^^ (c.regV i && c.regB)) }
  left_inv c := by
    ext k <;> try rfl
    by_cases hk : k = i <;> simp [Function.update, hk]
  right_inv c := by
    ext k <;> try rfl
    by_cases hk : k = i <;> simp [Function.update, hk]

/-- De Morgan reversible OR gate `(R'_i, R_{i - 1} → R_i)` inside `OperationThree`
(`main.tex:439`). -/
def smlgOrR {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ}
    (i : Fin n) (hipos : 0 < i.val) : Equiv.Perm (SMLGConfig n inDeg α N_sup) where
  toFun c :=
    { c with
      regR := Function.update c.regR i
        (deMorganOrBit (c.regR' i) (c.regR ⟨i.val - 1, by omega⟩) (c.regR i)) }
  invFun c :=
    { c with
      regR := Function.update c.regR i
        (deMorganOrBit (c.regR' i) (c.regR ⟨i.val - 1, by omega⟩) (c.regR i)) }
  left_inv c := by
    ext k <;> try rfl
    have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, Function.update_of_ne hne]
      exact deMorganOrBit_involutive _ _ _
    · simp [Function.update, hk]
  right_inv c := by
    ext k <;> try rfl
    have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, Function.update_of_ne hne]
      exact deMorganOrBit_involutive _ _ _
    · simp [Function.update, hk]

/-- **`OperationThree`** (`main.tex:432–440`): filters `V_i` by `B` into `R'_i`, then ORs with
`R_{i - 1}` into `R_i`. -/
def smlgOperationThree {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ}
    (i : Fin n) (hipos : 0 < i.val) : Equiv.Perm (SMLGConfig n inDeg α N_sup) :=
  composePermList [smlgToffoliR' i, smlgOrR i hipos]

/-- **`IncreaseI`** (`main.tex:599–607`): uncomputes `M` and `C` and increments `I` (3 ops). -/
def smlgIncreaseI {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ} :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  composePermList [smlgReadMatrix P, smlgReadLabel G, smlgIncI]

/-- First half of a middle-loop iteration (`OperationOne` followed by `OperationTwo`, right before
`OperationThree`, where Lemma 2 / Invariant 1 holds, `main.tex:377–379`). -/
def smlgNodeBeforeOp3 {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (i : Fin G.numVertices) (hi : 0 < G.inDeg i) :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  smlgOperationTwo i * smlgOperationOne G P i hi

/-- Complete middle-loop iteration for vertex `v_i` (`OperationOne`, `OperationTwo`,
`OperationThree`, `IncreaseI`, `main.tex:377–381`). -/
def smlgNodeStep {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (i : Fin G.numVertices) (hi : 0 < G.inDeg i) (hipos : 0 < i.val) :
    Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  smlgIncreaseI G P * smlgOperationThree i hipos * smlgNodeBeforeOp3 G P i hi

/-- Total wrapper around `smlgNodeStep` for list-mapping over `G.levelVertices l`; equals
`smlgNodeStep` on every vertex with `G.toLayered.layer i > 0`. -/
def smlgSafeNodeStep {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (i : Fin G.numVertices) : Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  if h : 0 < G.inDeg i ∧ 0 < i.val then smlgNodeStep G P i h.1 h.2 else 1

/-- One complete outer-loop iteration for level `l ≥ 1` (`main.tex:375–386`): processes every node
in `G.levelVertices l`, then runs `OperationFour` (`IncreaseJ`). -/
def smlgLevelPerm {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (hN : 0 < N_sup) (l : ℕ) : Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  smlgIncreaseJ hN P.length * composePermList ((G.levelVertices l).map (smlgSafeNodeStep G P))

/-- Permutation of Algorithm 2's state preparation through the first `k` levels (`0 ≤ k ≤ L`):
- `k = 0`: identity;
- `k = 1`: `SourceNodesInit` followed by initial `IncreaseJ` (`main.tex:372–373`);
- `k + 1` (`k ≥ 1`): level `k` (`smlgLevelPerm`) after the first `k` levels. -/
def smlgAfterLevelsPerm {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) : ℕ → Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup)
  | 0 => 1
  | 1 => smlgIncreaseJ hN P.length * smlgSourceNodesInit G P
  | k + 2 => smlgLevelPerm G P hN (k + 1) * smlgAfterLevelsPerm G P hN (k + 1)

/-- Full state-preparation permutation of Algorithm 2 (lines `365–386` of `main.tex`). -/
def smlgPrepPerm {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (hN : 0 < N_sup) : Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  smlgAfterLevelsPerm G P hN G.numLevels

/-- Initial branch configuration `|j₀⟩_J |0⟩_I |0⟩_C |0⟩_M ...` after Hadamard on `J`
(`main.tex:365–370`). -/
def smlgInitConfig {n : ℕ} {inDeg : Fin n → ℕ} {α : Type*} {N_sup : ℕ} (j₀ : Fin N_sup) :
    SMLGConfig n inDeg α N_sup where
  regJ := j₀
  regI := 0
  regC := none
  regM := false
  regA := false
  regB := false
  regV := fun _ ↦ false
  regV' := fun _ ↦ false
  regR := fun _ ↦ false
  regR' := fun _ ↦ false
  regE := fun _ _ ↦ false

theorem smlgInitConfig_injective (n : ℕ) (inDeg : Fin n → ℕ) (α : Type*) (N_sup : ℕ) :
    Function.Injective (smlgInitConfig (n := n) (inDeg := inDeg) (α := α) (N_sup := N_sup)) := by
  intro j₁ j₂ h
  exact congrArg SMLGConfig.regJ h

/-- Initial uniform superposition state of Algorithm 2 after Hadamard on register `J`. -/
noncomputable def smlgInitState (n : ℕ) (inDeg : Fin n → ℕ) (α : Type*) [DecidableEq α]
    (N_sup : ℕ) : EuclideanSpace ℂ (SMLGConfig n inDeg α N_sup) :=
  uniformBranchState (smlgInitConfig (n := n) (inDeg := inDeg) (α := α) (N_sup := N_sup))

/-- Classical branch configuration reached from `smlgInitConfig j₀` after `k` levels. -/
def smlgBranchAfterLevels {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (k : ℕ) (j₀ : Fin N_sup) :
    SMLGConfig G.numVertices G.inDeg α N_sup :=
  smlgAfterLevelsPerm G P hN k (smlgInitConfig j₀)

/-- Final branch configuration reached from `smlgInitConfig j₀` after all `L` levels. -/
def smlgFinalBranch {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (j₀ : Fin N_sup) :
    SMLGConfig G.numVertices G.inDeg α N_sup :=
  smlgPrepPerm G P hN (smlgInitConfig j₀)

/-- Unitary state-preparation operator of Algorithm 2 (lines `365–386`). -/
noncomputable def smlgPrepUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ} (hN : 0 < N_sup) :
    EuclideanSpace ℂ (SMLGConfig G.numVertices G.inDeg α N_sup) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  permUnitary (smlgPrepPerm G P hN)

/-- Final prepared quantum state of Algorithm 2 immediately before Grover's search
(`main.tex:388`). -/
noncomputable def smlgPrepState {α : Type*} [Fintype α] [DecidableEq α]
    (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ} (hN : 0 < N_sup) :
    EuclideanSpace ℂ (SMLGConfig G.numVertices G.inDeg α N_sup) :=
  smlgPrepUnitary G P hN (smlgInitState G.numVertices G.inDeg α N_sup)

theorem smlgPrepState_eq_uniformBranchState {α : Type*} [Fintype α] [DecidableEq α]
    (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ} (hN : 0 < N_sup) :
    smlgPrepState G P hN = uniformBranchState (smlgFinalBranch G P hN) :=
  permUnitary_uniformBranchState (smlgPrepPerm G P hN) smlgInitConfig

theorem smlgFinalBranch_injective {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α)
    (P : List α) {N_sup : ℕ} (hN : 0 < N_sup) :
    Function.Injective (smlgFinalBranch G P hN) :=
  (smlgPrepPerm G P hN).injective.comp (smlgInitConfig_injective _ _ _ _)

/-! ### Core State Invariant and Proofs of Lemmas 2 & 3 (`main.tex:465–510`) -/

/-- Value of register `J` during level `l` in the branch initialized at `j₀`:
`(j₀ + l) mod N_sup`. -/
def jAt {N_sup : ℕ} (hN : 0 < N_sup) (j₀ : Fin N_sup) (l : ℕ) : Fin N_sup :=
  ⟨(j₀.val + l) % N_sup, Nat.mod_lt _ hN⟩

@[simp] theorem jAt_zero {N_sup : ℕ} (hN : 0 < N_sup) (j₀ : Fin N_sup) :
    jAt hN j₀ 0 = j₀ := by
  apply Fin.ext
  simp [jAt, Nat.mod_eq_of_lt j₀.isLt]

theorem finModSuccPerm_jAt {N_sup : ℕ} (hN : 0 < N_sup) (j₀ : Fin N_sup) (l : ℕ) :
    finModSuccPerm hN (jAt hN j₀ l) = jAt hN j₀ (l + 1) := by
  apply Fin.ext
  simp [finModSuccPerm_val, jAt, Nat.mod_add_mod, Nat.add_assoc]

/-- Key modular-shift property: if `0 < (jAt hN j₀ (l + 1)).val`, then
`(jAt hN j₀ l).val = (jAt hN j₀ (l + 1)).val - 1`. -/
theorem jAt_prev_of_pos {N_sup : ℕ} (hN : 0 < N_sup) (j₀ : Fin N_sup) (l : ℕ)
    (hpos : 0 < (jAt hN j₀ (l + 1)).val) :
    (jAt hN j₀ l).val + 1 = (jAt hN j₀ (l + 1)).val := by
  have hlt : (jAt hN j₀ l).val < N_sup := (jAt hN j₀ l).isLt
  have hsucc : ((jAt hN j₀ l).val + 1) % N_sup = (jAt hN j₀ (l + 1)).val := by
    simpa [finModSuccPerm_val] using congrArg Fin.val (finModSuccPerm_jAt hN j₀ l)
  by_cases hwrap : (jAt hN j₀ l).val + 1 < N_sup
  · rw [Nat.mod_eq_of_lt hwrap] at hsucc
    exact hsucc
  · have heq : (jAt hN j₀ l).val + 1 = N_sup := by omega
    rw [heq, Nat.mod_self] at hsucc
    omega

/-- Surjectivity of `j₀ ↦ jAt hN j₀ l` on `Fin N_sup`. -/
theorem exists_jAt_eq {N_sup : ℕ} (hN : 0 < N_sup) (l : ℕ) (target : Fin N_sup) :
    ∃ j₀ : Fin N_sup, jAt hN j₀ l = target := by
  refine ⟨⟨(target.val + (N_sup - l % N_sup)) % N_sup, Nat.mod_lt _ hN⟩, ?_⟩
  apply Fin.ext
  simp only [jAt]
  have h1 : ((target.val + (N_sup - l % N_sup)) % N_sup + l) % N_sup =
      (target.val + (N_sup - l % N_sup) + l % N_sup) % N_sup := by
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod (target.val + (N_sup - l % N_sup)) (l % N_sup),
      Nat.mod_mod]
  have h2 : l % N_sup < N_sup := Nat.mod_lt l hN
  rw [h1, show target.val + (N_sup - l % N_sup) + l % N_sup = target.val + N_sup by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt target.isLt]

/-- Inductive state invariant of Algorithm 2 after visiting vertices `0, ..., t - 1` at level `l`
in branch `j₀` (with `C, M` cleanly uncomputed). -/
structure SMLGStateInv {α : Type*} (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ}
    (hN : 0 < N_sup) (j₀ : Fin N_sup) (l t : ℕ)
    (cfg : SMLGConfig G.numVertices G.inDeg α N_sup) : Prop where
  /-- Current pattern-position register `J = (j₀ + l) mod N_sup`. -/
  regJ_eq : cfg.regJ = jAt hN j₀ l
  /-- Current vertex-index register `I = t`. -/
  regI_eq : cfg.regI.val = t
  /-- Character register `C` is reset to `none`. -/
  regC_eq : cfg.regC = none
  /-- Matrix-entry qubit `M` is reset to `false`. -/
  regM_eq : cfg.regM = false
  /-- Zero-position indicator `A = δ_{0, J}`. -/
  regA_eq : cfg.regA = decide (cfg.regJ.val = 0)
  /-- Pattern-end indicator `B = δ_{m - 1, J}` (for `0 < m`). -/
  regB_eq : cfg.regB = decide (0 < P.length ∧ cfg.regJ.val = P.length - 1)
  /-- Every already-processed vertex `v < t` satisfies the prefix-match invariant on `V_v`. -/
  regV_visited : ∀ v : Fin G.numVertices, v.val < t →
    (jAt hN j₀ (G.toLayered.layer v)).val < P.length →
    (cfg.regV v = true ↔
      HasPrefixMatchEndingAt G.toLabeledDigraph P v (jAt hN j₀ (G.toLayered.layer v)).val)
  /-- Every already-processed vertex `v < t` satisfies the cumulative recurrence on `R_v`. -/
  regR_visited : ∀ v : Fin G.numVertices, v.val < t →
    cfg.regR v =
      if G.toLayered.layer v = 0 then false
      else ((cfg.regV v && decide (0 < P.length ∧
        (jAt hN j₀ (G.toLayered.layer v)).val = P.length - 1)) ||
          cfg.regR ⟨v.val - 1, by omega⟩)
  /-- Unvisited vertices `v ≥ t` have all associated qubits still at `false`. -/
  unvisited : ∀ v : Fin G.numVertices, t ≤ v.val →
    cfg.regV v = false ∧ cfg.regV' v = false ∧ cfg.regR v = false ∧ cfg.regR' v = false ∧
      ∀ d : Fin (G.inDeg v), cfg.regE v d = false

/-- Effect of `smlgOrEdgesPrefix`: when all `E_{i, d}` start at `false`, the `k`-th prefix ORs
the first `k + 1` in-neighbor qubits `V_{in_i(0)}, ..., V_{in_i(k)}` without touching any other
register. -/
private theorem smlgOrEdgesPrefix_spec {α : Type*} (G : IndexedLevelDAG α) {N_sup : ℕ}
    (i : Fin G.numVertices) (k : ℕ) (hk : k < G.inDeg i)
    (cfg : SMLGConfig G.numVertices G.inDeg α N_sup)
    (hE0 : ∀ d : Fin (G.inDeg i), cfg.regE i d = false) :
    let cfg' := smlgOrEdgesPrefix G i k hk cfg
    cfg'.regJ = cfg.regJ ∧ cfg'.regI = cfg.regI ∧ cfg'.regC = cfg.regC ∧
      cfg'.regM = cfg.regM ∧ cfg'.regA = cfg.regA ∧ cfg'.regB = cfg.regB ∧
      cfg'.regV = cfg.regV ∧ cfg'.regV' = cfg.regV' ∧ cfg'.regR = cfg.regR ∧
      cfg'.regR' = cfg.regR' ∧
      (∀ w, w ≠ i → cfg'.regE w = cfg.regE w) ∧
      (∀ d : Fin (G.inDeg i), k < d.val → cfg'.regE i d = false) ∧
      (cfg'.regE i ⟨k, hk⟩ = true ↔
        ∃ (d : ℕ) (hd : d ≤ k),
          cfg.regV ((G.inNeighbors i)[d]'(by rw [G.length_inNeighbors]; omega)) = true) := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro w hw; simp [smlgOrEdgesPrefix, smlgCopyFirstEdge, Function.update_of_ne hw]
    · intro d hd
      have hne : d ≠ ⟨0, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [smlgOrEdgesPrefix, smlgCopyFirstEdge, Function.update_of_ne hne, hE0 d]
    · simp only [smlgOrEdgesPrefix, smlgCopyFirstEdge, Equiv.coe_fn_mk, Function.update_self,
        hE0 ⟨0, hk⟩, Bool.false_xor]
      constructor
      · intro h; exact ⟨0, le_rfl, h⟩
      · rintro ⟨d, hd, h⟩
        have hd0 : d = 0 := by omega
        subst hd0
        exact h
  | succ k ih =>
    obtain ⟨hJ, hI, hC, hM, hA, hB, hV, hV', hR, hR', hEother, hEhi, hEk⟩ := ih (by omega)
    set prev := smlgOrEdgesPrefix G i k (by omega) cfg
    have hstep : smlgOrEdgesPrefix G i (k + 1) hk cfg =
        smlgOrNextEdge G i (k + 1) (Nat.succ_pos k) hk prev := rfl
    rw [hstep]
    refine ⟨hJ, hI, hC, hM, hA, hB, hV, hV', hR, hR', ?_, ?_, ?_⟩
    · intro w hw
      simpa [smlgOrNextEdge, Function.update_of_ne hw] using hEother w hw
    · intro d hd
      have hne : d ≠ ⟨k + 1, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simpa [smlgOrNextEdge, Function.update_self, Function.update_of_ne hne] using
        hEhi d (by omega)
    · have hEk1 : prev.regE i ⟨k + 1, hk⟩ = false := hEhi ⟨k + 1, hk⟩ (by dsimp; omega)
      simp only [smlgOrNextEdge, Equiv.coe_fn_mk, Function.update_self, hEk1, deMorganOrBit_false,
        Bool.or_eq_true, Nat.add_sub_cancel, hV]
      rw [hEk]
      constructor
      · rintro (⟨d, hd, hu⟩ | hu)
        · exact ⟨d, by omega, hu⟩
        · exact ⟨k + 1, le_rfl, hu⟩
      · rintro ⟨d, hd, hu⟩
        by_cases hdk : d ≤ k
        · exact Or.inl ⟨d, hdk, hu⟩
        · have hdeq : d = k + 1 := by omega
          subst hdeq
          exact Or.inr hu

/-- Full edge-OR specification: `E_{i, D_i - 1} = true ↔ ∃ u, G.Adj u i ∧ cfg.regV u = true`. -/
private theorem smlgOrEdgesPerm_iff {α : Type*} (G : IndexedLevelDAG α) {N_sup : ℕ}
    (i : Fin G.numVertices) (hi : 0 < G.inDeg i)
    (cfg : SMLGConfig G.numVertices G.inDeg α N_sup)
    (hE0 : ∀ d : Fin (G.inDeg i), cfg.regE i d = false) :
    ((smlgOrEdgesPerm G i hi cfg).regE i ⟨G.inDeg i - 1, by omega⟩ = true ↔
      ∃ u : Fin G.numVertices, G.toLayered.Adj u i ∧ cfg.regV u = true) := by
  have hspec :=
    (smlgOrEdgesPrefix_spec G i (G.inDeg i - 1) (by omega) cfg hE0).2.2.2.2.2.2.2.2.2.2.2.2
  rw [smlgOrEdgesPerm, hspec]
  constructor
  · rintro ⟨d, hd, hu⟩
    refine ⟨(G.inNeighbors i)[d]'(by rw [G.length_inNeighbors]; omega), ?_, hu⟩
    exact G.mem_inNeighbors_iff.mp (List.getElem_mem _)
  · rintro ⟨u, hadj, hu⟩
    have hmem : u ∈ G.inNeighbors i := G.mem_inNeighbors_iff.mpr hadj
    obtain ⟨d, hdlt, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [G.length_inNeighbors] at hdlt
    exact ⟨d, by omega, hu⟩

/-- Effect of `smlgIncreaseJ` (`OperationFour`): advances `l` to `l + 1` in `SMLGStateInv`. -/
theorem smlgIncreaseJ_preserves_inv {α : Type*} (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (j₀ : Fin N_sup) (l t : ℕ)
    {cfg : SMLGConfig G.numVertices G.inDeg α N_sup}
    (hinv : SMLGStateInv G P hN j₀ l t cfg) :
    SMLGStateInv G P hN j₀ (l + 1) t (smlgIncreaseJ hN P.length cfg) := by
  have hA := hinv.regA_eq
  have hB := hinv.regB_eq
  have hJ := hinv.regJ_eq
  have hnext : smlgIncreaseJ hN P.length cfg =
      { cfg with
        regJ := jAt hN j₀ (l + 1)
        regA := decide ((jAt hN j₀ (l + 1)).val = 0)
        regB := decide (0 < P.length ∧ (jAt hN j₀ (l + 1)).val = P.length - 1) } := by
    simp only [smlgIncreaseJ, composePermList, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      smlgToggleA, smlgToggleB, smlgIncJ, Equiv.coe_fn_mk, hA, hB, Bool.xor_self, Bool.false_xor,
      hJ, finModSuccPerm_jAt]
  rw [hnext]
  exact ⟨rfl, hinv.regI_eq, hinv.regC_eq, hinv.regM_eq, rfl, rfl,
    hinv.regV_visited, hinv.regR_visited, hinv.unvisited⟩

/-- Step lemma for `smlgSourceNodeStep` on a source vertex `v` at index `t`. -/
private theorem smlgSourceNodeStep_preserves_inv {α : Type*} [DecidableEq α]
    (G : IndexedLevelDAG α) (P : List α) {N_sup : ℕ} (hN : 0 < N_sup) (hP : 0 < P.length)
    (j₀ : Fin N_sup) (t : ℕ) (v : Fin G.numVertices)
    (hv_val : v.val = t) (hv_layer : G.toLayered.layer v = 0)
    {cfg : SMLGConfig G.numVertices G.inDeg α N_sup}
    (hinv : SMLGStateInv G P hN j₀ 0 t cfg) :
    SMLGStateInv G P hN j₀ 0 (t + 1) (smlgSourceNodeStep G P v cfg) := by
  have hlt : cfg.regI.val < G.numVertices := by rw [hinv.regI_eq, ← hv_val]; exact v.isLt
  have hv_eq : (⟨cfg.regI.val, hlt⟩ : Fin G.numVertices) = v :=
    Fin.ext (hinv.regI_eq.trans hv_val.symm)
  have hV0 := (hinv.unvisited v (by omega)).1
  have hstep : smlgSourceNodeStep G P v cfg =
      { cfg with
        regI := finModSuccPerm (Nat.succ_pos G.numVertices) cfg.regI
        regV := Function.update cfg.regV v
          (charMatrixEntry P (G.label v) cfg.regJ.val && cfg.regA) } := by
    simp only [smlgSourceNodeStep, composePermList, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      smlgReadLabel, smlgReadMatrix, smlgToffoliSource, smlgIncI, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
      hv_eq, hinv.regC_eq, swapNoneSome_none, Option.elim_some, hinv.regM_eq, Bool.false_xor,
      hV0, Bool.xor_self, swapNoneSome_some_self]
  rw [hstep]
  refine ⟨hinv.regJ_eq, ?_, hinv.regC_eq, hinv.regM_eq, hinv.regA_eq, hinv.regB_eq, ?_, ?_, ?_⟩
  · simp only [finModSuccPerm_val, hinv.regI_eq]
    exact Nat.mod_eq_of_lt (by omega)
  · intro w hw hJw
    by_cases hwv : w = v
    · subst hwv
      simp only [Function.update_self, Bool.and_eq_true, hinv.regA_eq, decide_eq_true_eq,
        hinv.regJ_eq, jAt_zero, hv_layer]
      constructor
      · rintro ⟨hm, hj0⟩
        simp only [charMatrixEntry, hj0, hP, ↓reduceDIte, decide_eq_true_eq] at hm
        rw [hj0, hasPrefixMatchEndingAt_zero_iff G.toLabeledDigraph P hP w]
        exact hm.symm
      · intro hmatch
        have hj0 : j₀.val = 0 := by
          by_contra hne
          have hpos : 0 < j₀.val := by omega
          have hlen : (P.take (j₀.val + 1)).length ≥ 2 := by
            rw [List.length_take]
            have : j₀.val < P.length := by simpa [hv_layer] using hJw
            omega
          exact G.not_hasGraphMatchEndingAt_of_layer_zero hlen hv_layer
            ((hasPrefixMatchEndingAt_iff _ _ _ _).mp hmatch)
        refine ⟨?_, hj0⟩
        rw [hj0, hasPrefixMatchEndingAt_zero_iff G.toLabeledDigraph P hP w,
          IndexedLevelDAG.toLabeledDigraph_label] at hmatch
        simp [charMatrixEntry, hj0, hP, hmatch]
    · have hwlt : w.val < t := by
        have : w.val ≠ t := fun h ↦ hwv (Fin.ext (h.trans hv_val.symm))
        omega
      simpa only [Function.update_of_ne hwv] using hinv.regV_visited w hwlt hJw
  · intro w hw
    by_cases hwv : w = v
    · subst hwv
      simp [hv_layer, (hinv.unvisited w (by omega)).2.2.1]
    · have hwlt : w.val < t := by
        have : w.val ≠ t := fun h ↦ hwv (Fin.ext (h.trans hv_val.symm))
        omega
      have hR := hinv.regR_visited w hwlt
      simpa only [Function.update_of_ne hwv] using hR
  · intro w hw
    have hwne : w ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
    have hu := hinv.unvisited w (by omega)
    exact ⟨by simpa only [Function.update_of_ne hwne] using hu.1, hu.2⟩

/-- **Base invariant after `SourceNodesInit`** (`main.tex:558–586`):
after initializing all source nodes in `L_0`, `SMLGStateInv G P hN j₀ 0 |L_0|` holds. -/
theorem smlgSourceNodesInit_inv {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (hP : 0 < P.length) (hL : 0 < G.numLevels) (j₀ : Fin N_sup) :
    SMLGStateInv G P hN j₀ 0 (G.levelVertices 0).length
      (smlgSourceNodesInit G P (smlgInitConfig j₀)) := by
  have hinit : SMLGStateInv G P hN j₀ 0 0
      (composePermList [smlgToggleA, smlgToggleB P.length] (smlgInitConfig j₀)) := by
    refine ⟨by simp [composePermList, smlgToggleA, smlgToggleB, smlgInitConfig],
      rfl, rfl, rfl,
      by simp [composePermList, smlgToggleA, smlgToggleB, smlgInitConfig],
      by simp [composePermList, smlgToggleA, smlgToggleB, smlgInitConfig],
      fun v hv ↦ by omega, fun v hv ↦ by omega,
      fun v _ ↦ ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩⟩
  -- Fold over prefixes of `G.levelVertices 0`.
  have hpref : ∀ (x : ℕ), x ≤ (G.levelVertices 0).length →
      SMLGStateInv G P hN j₀ 0 x
        (composePermList (((G.levelVertices 0).take x).map (smlgSourceNodeStep G P))
          (composePermList [smlgToggleA, smlgToggleB P.length] (smlgInitConfig j₀))) := by
    intro x hx
    induction x with
    | zero => simpa using hinit
    | succ x ih =>
      have htake : (G.levelVertices 0).take (x + 1) =
          (G.levelVertices 0).take x ++ [(G.levelVertices 0)[x]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.map_append, List.map_singleton, composePermList_append,
        Equiv.Perm.mul_apply, composePermList_cons, composePermList_nil, one_mul]
      have hv_val : ((G.levelVertices 0)[x]'(by omega)).val = x := by
        simpa [levelPrefixCount_zero] using levelVertices_getElem_val G hL (x := x) (by omega)
      have hv_layer : G.toLayered.layer ((G.levelVertices 0)[x]'(by omega)) = 0 :=
        G.mem_levelVertices_iff.mp (List.getElem_mem _)
      exact smlgSourceNodeStep_preserves_inv G P hN hP j₀ x _ hv_val hv_layer (ih (by omega))
  have hfull := hpref (G.levelVertices 0).length le_rfl
  rw [List.take_length] at hfull
  simpa only [smlgSourceNodesInit, composePermList_append, Equiv.Perm.mul_apply] using hfull

/-- **Step lemma for `OperationOne` + `OperationTwo` (right before `OperationThree`)**:
evaluates `V_v` to match `HasPrefixMatchEndingAt G P v j'` whenever `j' < |P|` (`main.tex:480–493`)
while leaving all other `V_w` and all `R_w` unchanged. -/
theorem smlgNodeBeforeOp3_spec {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (hP : 0 < P.length)
    (j₀ : Fin N_sup) (l t : ℕ) (hl : 0 < l)
    (v : Fin G.numVertices) (hv_val : v.val = t) (hv_layer : G.toLayered.layer v = l)
    (hi : 0 < G.inDeg v) {cfg : SMLGConfig G.numVertices G.inDeg α N_sup}
    (hinv : SMLGStateInv G P hN j₀ l t cfg) :
    let cfg' := smlgNodeBeforeOp3 G P v hi cfg
    cfg'.regJ = jAt hN j₀ l ∧ cfg'.regI.val = t ∧
      cfg'.regC = some (G.label v) ∧
      cfg'.regM = charMatrixEntry P (G.label v) (jAt hN j₀ l).val ∧
      cfg'.regA = cfg.regA ∧ cfg'.regB = cfg.regB ∧
      cfg'.regR = cfg.regR ∧ cfg'.regR' = cfg.regR' ∧
      (∀ w, w ≠ v → cfg'.regV w = cfg.regV w) ∧
      (∀ w, t < w.val →
        cfg'.regV w = false ∧ cfg'.regV' w = false ∧ cfg'.regR w = false ∧ cfg'.regR' w = false ∧
          ∀ d : Fin (G.inDeg w), cfg'.regE w d = false) ∧
      ((jAt hN j₀ l).val < P.length →
        (cfg'.regV v = true ↔
          HasPrefixMatchEndingAt G.toLabeledDigraph P v (jAt hN j₀ l).val)) := by
  have hlt : cfg.regI.val < G.numVertices := by rw [hinv.regI_eq, ← hv_val]; exact v.isLt
  have hv_eq : (⟨cfg.regI.val, hlt⟩ : Fin G.numVertices) = v :=
    Fin.ext (hinv.regI_eq.trans hv_val.symm)
  have hunvis := hinv.unvisited v (by omega)
  -- Track intermediate state after ReadLabel and ReadMatrix.
  let cfg1 := smlgReadMatrix P (smlgReadLabel G cfg)
  have hcfg1 : cfg1 =
      { cfg with
        regC := some (G.label v)
        regM := charMatrixEntry P (G.label v) (jAt hN j₀ l).val } := by
    simp only [cfg1, smlgReadLabel, smlgReadMatrix, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hv_eq,
      hinv.regC_eq, swapNoneSome_none, Option.elim_some, hinv.regM_eq, Bool.false_xor,
      hinv.regJ_eq]
  -- Apply `smlgOrEdgesPerm` to `cfg1`.
  let cfg2 := smlgOrEdgesPrefix G v (G.inDeg v - 1) (by omega) cfg1
  have hE0_cfg1 : ∀ d : Fin (G.inDeg v), cfg1.regE v d = false := by
    rw [hcfg1]; exact hunvis.2.2.2.2
  have h2spec := smlgOrEdgesPrefix_spec G v (G.inDeg v - 1) (by omega) cfg1 hE0_cfg1
  have h2or : cfg2.regE v ⟨G.inDeg v - 1, by omega⟩ = true ↔
      ∃ u : Fin G.numVertices, G.toLayered.Adj u v ∧ cfg1.regV u = true :=
    smlgOrEdgesPerm_iff G v hi cfg1 hE0_cfg1
  have h2J : cfg2.regJ = jAt hN j₀ l := by rw [h2spec.1, hcfg1, hinv.regJ_eq]
  have h2I : cfg2.regI.val = t := by rw [h2spec.2.1, hcfg1, hinv.regI_eq]
  have h2C : cfg2.regC = some (G.label v) := by rw [h2spec.2.2.1, hcfg1]
  have h2M : cfg2.regM = charMatrixEntry P (G.label v) (jAt hN j₀ l).val := by
    rw [h2spec.2.2.2.1, hcfg1]
  have h2A : cfg2.regA = cfg.regA := by rw [h2spec.2.2.2.2.1, hcfg1]
  have h2B : cfg2.regB = cfg.regB := by rw [h2spec.2.2.2.2.2.1, hcfg1]
  have h2V : cfg2.regV = cfg.regV := by rw [h2spec.2.2.2.2.2.2.1, hcfg1]
  have h2V' : cfg2.regV' = cfg.regV' := by rw [h2spec.2.2.2.2.2.2.2.1, hcfg1]
  have h2R : cfg2.regR = cfg.regR := by rw [h2spec.2.2.2.2.2.2.2.2.1, hcfg1]
  have h2R' : cfg2.regR' = cfg.regR' := by rw [h2spec.2.2.2.2.2.2.2.2.2.1, hcfg1]
  have h2Eother : ∀ w, w ≠ v → cfg2.regE w = cfg.regE w := by
    intro w hw; rw [h2spec.2.2.2.2.2.2.2.2.2.2.1 w hw, hcfg1]
  -- Apply `smlgOrWithA` and `smlgOperationTwo`.
  have hfull : smlgNodeBeforeOp3 G P v hi cfg =
      smlgOperationTwo v (smlgOrWithA v hi cfg2) := by
    simp only [smlgNodeBeforeOp3, smlgOperationOne, smlgOrEdgesPerm, composePermList,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, cfg2, cfg1]
  rw [hfull]
  have hV'0 : cfg2.regV' v = false := by rw [h2V']; exact hunvis.2.1
  have hV0 : cfg2.regV v = false := by rw [h2V]; exact hunvis.1
  refine ⟨h2J, h2I, h2C, h2M, h2A, h2B, h2R, h2R', ?_, ?_, ?_⟩
  · intro w hw
    simp only [smlgOperationTwo, smlgOrWithA, Equiv.coe_fn_mk, Function.update_of_ne hw, h2V]
  · intro w hw
    have hwne : w ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
    have hu := hinv.unvisited w (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [smlgOperationTwo, smlgOrWithA, Equiv.coe_fn_mk, Function.update_of_ne hwne,
        h2V, hu.1]
    · simp only [smlgOperationTwo, smlgOrWithA, Equiv.coe_fn_mk, Function.update_of_ne hwne,
        h2V', hu.2.1]
    · simp only [smlgOperationTwo, smlgOrWithA, Equiv.coe_fn_mk, h2R, hu.2.2.1]
    · simp only [smlgOperationTwo, smlgOrWithA, Equiv.coe_fn_mk, h2R', hu.2.2.2.1]
    · intro d
      simp only [smlgOperationTwo, smlgOrWithA, Equiv.coe_fn_mk, h2Eother w hwne, hu.2.2.2.2 d]
  · intro hjlt
    simp only [smlgOperationTwo, smlgOrWithA, Equiv.coe_fn_mk, Function.update_self, hV0,
      Bool.false_xor, hV'0, deMorganOrBit_false, Bool.and_eq_true, Bool.or_eq_true, h2M, h2A,
      hinv.regA_eq, hinv.regJ_eq, decide_eq_true_eq]
    rw [h2or, hcfg1]
    simp only [charMatrixEntry, hjlt, ↓reduceDIte, decide_eq_true_eq]
    by_cases hj0 : (jAt hN j₀ l).val = 0
    · simp only [hj0, or_true, and_true]
      rw [hasPrefixMatchEndingAt_zero_iff G.toLabeledDigraph P hP v]
      exact eq_comm
    · simp only [hj0, or_false]
      have hl' : l = (l - 1) + 1 := by omega
      have hprev_j : (jAt hN j₀ (l - 1)).val + 1 = (jAt hN j₀ l).val := by
        have hp : 0 < (jAt hN j₀ ((l - 1) + 1)).val := by rw [← hl']; omega
        simpa [← hl'] using jAt_prev_of_pos hN j₀ (l - 1) hp
      have hj_eq : (jAt hN j₀ l).val = (jAt hN j₀ (l - 1)).val + 1 := hprev_j.symm
      generalize (jAt hN j₀ l).val = jv at hjlt hj_eq ⊢
      subst hj_eq
      rw [hasPrefixMatchEndingAt_succ_iff G.toLabeledDigraph P hjlt v, eq_comm]
      refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun hadj ↦ ?_
      have hult : u.val < t := by have := G.adj_lt hadj; omega
      have hulayer : G.toLayered.layer u = l - 1 := by
        have := G.layer_of_adj hadj; omega
      have hinv_u := hinv.regV_visited u hult (by rw [hulayer]; omega)
      rw [hulayer] at hinv_u
      exact hinv_u

/-- Complete middle-loop step (`smlgNodeStep`): advances `SMLGStateInv` from `t` to `t + 1`. -/
theorem smlgNodeStep_preserves_inv {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (hP : 0 < P.length)
    (j₀ : Fin N_sup) (l t : ℕ) (hl : 0 < l)
    (v : Fin G.numVertices) (hv_val : v.val = t) (hv_layer : G.toLayered.layer v = l)
    (hi : 0 < G.inDeg v) (hipos : 0 < v.val)
    {cfg : SMLGConfig G.numVertices G.inDeg α N_sup}
    (hinv : SMLGStateInv G P hN j₀ l t cfg) :
    SMLGStateInv G P hN j₀ l (t + 1) (smlgNodeStep G P v hi hipos cfg) := by
  set mid := smlgNodeBeforeOp3 G P v hi cfg with hmid_def
  obtain ⟨hmidJ, hmidI, hmidC, hmidM, hmidA, hmidB, hmidR, hmidR', hmidV_ne, hmidUnvis, hmidVv⟩ :=
    smlgNodeBeforeOp3_spec G P hN hP j₀ l t hl v hv_val hv_layer hi hinv
  change mid.regJ = jAt hN j₀ l at hmidJ
  change mid.regI.val = t at hmidI
  change mid.regC = some (G.label v) at hmidC
  change mid.regM = charMatrixEntry P (G.label v) (jAt hN j₀ l).val at hmidM
  change mid.regA = cfg.regA at hmidA
  change mid.regB = cfg.regB at hmidB
  change mid.regR = cfg.regR at hmidR
  change mid.regR' = cfg.regR' at hmidR'
  change ∀ w, w ≠ v → mid.regV w = cfg.regV w at hmidV_ne
  change ∀ w, t < w.val → mid.regV w = false ∧ mid.regV' w = false ∧ mid.regR w = false ∧
    mid.regR' w = false ∧ ∀ d : Fin (G.inDeg w), mid.regE w d = false at hmidUnvis
  change (jAt hN j₀ l).val < P.length →
    (mid.regV v = true ↔ HasPrefixMatchEndingAt G.toLabeledDigraph P v (jAt hN j₀ l).val) at hmidVv
  have hlt : mid.regI.val < G.numVertices := by rw [hmidI, ← hv_val]; exact v.isLt
  have hv_eq : (⟨mid.regI.val, hlt⟩ : Fin G.numVertices) = v := Fin.ext (hmidI.trans hv_val.symm)
  have hR'0 : mid.regR' v = false := by rw [hmidR']; exact (hinv.unvisited v (by omega)).2.2.2.1
  have hR0 : mid.regR v = false := by rw [hmidR]; exact (hinv.unvisited v (by omega)).2.2.1
  have hstep_mid : smlgNodeStep G P v hi hipos cfg =
      smlgIncreaseI G P (smlgOperationThree v hipos mid) := by
    simp only [smlgNodeStep, Equiv.Perm.mul_apply, hmid_def]
  have hfull : smlgNodeStep G P v hi hipos cfg =
      { mid with
        regI := finModSuccPerm (Nat.succ_pos G.numVertices) mid.regI
        regC := none
        regM := false
        regR' := Function.update mid.regR' v (mid.regV v && mid.regB)
        regR := Function.update mid.regR v
          ((mid.regV v && mid.regB) || mid.regR ⟨v.val - 1, by omega⟩) } := by
    rw [hstep_mid]
    simp only [smlgIncreaseI, smlgOperationThree, composePermList, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, smlgToffoliR', smlgOrR, smlgReadMatrix, smlgReadLabel, smlgIncI,
      Equiv.coe_fn_mk, hlt, ↓reduceDIte, hv_eq, hR'0, Bool.false_xor, hR0, Function.update_self,
      deMorganOrBit_false, hmidC, Option.elim_some, hmidM, hmidJ, Bool.xor_self,
      swapNoneSome_some_self]
  rw [hfull]
  refine ⟨hmidJ, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [finModSuccPerm_val, hmidI]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [hmidA, hinv.regA_eq, hinv.regJ_eq, hmidJ]
  · rw [hmidB, hinv.regB_eq, hinv.regJ_eq, hmidJ]
  · intro w hw hJw
    by_cases hwv : w = v
    · subst hwv
      rw [hv_layer] at hJw ⊢
      exact hmidVv hJw
    · have hwlt : w.val < t := by
        have : w.val ≠ t := fun h ↦ hwv (Fin.ext (h.trans hv_val.symm))
        omega
      rw [hmidV_ne w hwv]
      exact hinv.regV_visited w hwlt hJw
  · intro w hw
    by_cases hwv : w = v
    · subst hwv
      have hne_prev : (⟨w.val - 1, by omega⟩ : Fin G.numVertices) ≠ w := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [Function.update_self, Function.update_of_ne hne_prev, hv_layer, hl.ne',
        ↓reduceIte, hmidB, hinv.regB_eq, hinv.regJ_eq]
    · have hwlt : w.val < t := by
        have : w.val ≠ t := fun h ↦ hwv (Fin.ext (h.trans hv_val.symm))
        omega
      have hne_prev : (⟨w.val - 1, by omega⟩ : Fin G.numVertices) ≠ v := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [Function.update_of_ne hwv, Function.update_of_ne hne_prev, hmidR, hmidV_ne w hwv]
      exact hinv.regR_visited w hwlt
  · intro w hw
    have hwne : w ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
    have hu := hmidUnvis w (by omega)
    exact ⟨hu.1, hu.2.1, by simpa only [Function.update_of_ne hwne] using hu.2.2.1,
      by simpa only [Function.update_of_ne hwne] using hu.2.2.2.1, hu.2.2.2.2⟩

/-- Invariant after running the first `x` nodes of level `l` (`1 ≤ l < L`). -/
theorem smlgLevelPrefix_inv {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (hP : 0 < P.length)
    (j₀ : Fin N_sup) (l : ℕ) (hl0 : 0 < l) (hl : l < G.numLevels)
    {cfg : SMLGConfig G.numVertices G.inDeg α N_sup}
    (hinv : SMLGStateInv G P hN j₀ l (levelPrefixCount G l) cfg)
    (x : ℕ) (hx : x ≤ (G.levelVertices l).length) :
    SMLGStateInv G P hN j₀ l (levelPrefixCount G l + x)
      (composePermList (((G.levelVertices l).take x).map (smlgSafeNodeStep G P)) cfg) := by
  induction x with
  | zero => simpa using hinv
  | succ x ih =>
    have htake : (G.levelVertices l).take (x + 1) =
        (G.levelVertices l).take x ++ [(G.levelVertices l)[x]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.map_append, List.map_singleton, composePermList_append,
      Equiv.Perm.mul_apply, composePermList_cons, composePermList_nil, one_mul]
    set v := (G.levelVertices l)[x]'(by omega)
    have hv_val : v.val = levelPrefixCount G l + x := levelVertices_getElem_val G hl (by omega)
    have hv_layer : G.toLayered.layer v = l := G.mem_levelVertices_iff.mp (List.getElem_mem _)
    have hdeg : 0 < G.inDeg v := G.inDeg_pos_of_layer_pos (by omega)
    have hpos : 0 < v.val := G.val_pos_of_layer_pos (by omega)
    have hsafe : smlgSafeNodeStep (N_sup := N_sup) G P v = smlgNodeStep G P v hdeg hpos := by
      simp [smlgSafeNodeStep, hdeg, hpos]
    rw [hsafe, ← Nat.add_assoc]
    exact smlgNodeStep_preserves_inv G P hN hP j₀ l (levelPrefixCount G l + x) hl0 v
      hv_val hv_layer hdeg hpos (ih (by omega))

/-- **Outer-loop invariant**: for every `1 ≤ k ≤ G.numLevels`, after `smlgAfterLevelsPerm G P hN k`,
`SMLGStateInv G P hN j₀ k (levelPrefixCount G k)` holds. -/
theorem smlgAfterLevels_inv {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (hP : 0 < P.length)
    (j₀ : Fin N_sup) (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ G.numLevels) :
    SMLGStateInv G P hN j₀ k (levelPrefixCount G k) (smlgBranchAfterLevels G P hN k j₀) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hsrc := smlgSourceNodesInit_inv G P hN hP (by omega) j₀
      have hinc := smlgIncreaseJ_preserves_inv G P hN j₀ 0 (G.levelVertices 0).length hsrc
      simpa only [smlgBranchAfterLevels, smlgAfterLevelsPerm, Equiv.Perm.mul_apply,
        levelPrefixCount_succ, levelPrefixCount_zero, zero_add] using hinc
    | succ k =>
      have hprev := ih (by omega) (by omega)
      have hnodes := smlgLevelPrefix_inv G P hN hP j₀ (k + 1) (Nat.succ_pos k) (by omega)
        hprev (G.levelVertices (k + 1)).length le_rfl
      rw [List.take_length, ← levelPrefixCount_succ] at hnodes
      have hinc := smlgIncreaseJ_preserves_inv G P hN j₀ (k + 1) (levelPrefixCount G (k + 2)) hnodes
      simpa only [smlgBranchAfterLevels, smlgAfterLevelsPerm, smlgLevelPerm,
        Equiv.Perm.mul_apply] using hinc

/-- **Lemma 2 (`lemma:forinvariant-Vi`, *Invariant 1*, `main.tex:465–468`)**:
during the `l`-th execution of the outer `for` loop (`1 ≤ l < L`) and the `x`-th execution of the
middle `for` loop (`x < |L_l|`), right after `OperationTwo` and before `OperationThree`, for every
visited vertex `v_i` at level `l` with `i ≤ t` (where `t = levelPrefixCount G l + x`) and every
branch where register `J` holds `j < |P|`, qubit `V_i = true` iff there exists a path in `G` ending
at `v_i` matching `P[0..j]`. -/
theorem lemma_forinvariant_Vi {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (hP : 0 < P.length)
    (l : ℕ) (hl0 : 0 < l) (hl : l < G.numLevels)
    (x : ℕ) (hx : x < (G.levelVertices l).length) (j₀ : Fin N_sup) :
    let vCur := (G.levelVertices l)[x]'hx
    let hi : 0 < G.inDeg vCur :=
      G.inDeg_pos_of_layer_pos (by rw [G.mem_levelVertices_iff.mp (List.getElem_mem _)]; exact hl0)
    let cfgBefore :=
      composePermList (((G.levelVertices l).take x).map (smlgSafeNodeStep G P))
        (smlgBranchAfterLevels G P hN l j₀)
    let cfgAfterOp2 := smlgNodeBeforeOp3 G P vCur hi cfgBefore
    cfgAfterOp2.regJ = jAt hN j₀ l ∧
      ∀ v : Fin G.numVertices, G.toLayered.layer v = l → v.val ≤ levelPrefixCount G l + x →
        cfgAfterOp2.regJ.val < P.length →
        (cfgAfterOp2.regV v = true ↔
          HasPrefixMatchEndingAt G.toLabeledDigraph P v cfgAfterOp2.regJ.val) := by
  intro vCur hi cfgBefore cfgAfterOp2
  have houter := smlgAfterLevels_inv G P hN hP j₀ l (by omega) (by omega)
  have hpref := smlgLevelPrefix_inv G P hN hP j₀ l hl0 hl houter x (by omega)
  have hv_val : vCur.val = levelPrefixCount G l + x := levelVertices_getElem_val G hl hx
  have hv_layer : G.toLayered.layer vCur = l := G.mem_levelVertices_iff.mp (List.getElem_mem _)
  have hspec := smlgNodeBeforeOp3_spec G P hN hP j₀ l (levelPrefixCount G l + x) hl0 vCur
    hv_val hv_layer hi hpref
  refine ⟨hspec.1, fun v hv_l hv_le hJlt ↦ ?_⟩
  rw [hspec.1] at hJlt ⊢
  by_cases hvv : v = vCur
  · subst hvv
    exact hspec.2.2.2.2.2.2.2.2.2.2 hJlt
  · have hvlt : v.val < levelPrefixCount G l + x := by
      have : v.val ≠ levelPrefixCount G l + x := fun h ↦ hvv (Fin.ext (h.trans hv_val.symm))
      omega
    rw [hspec.2.2.2.2.2.2.2.2.1 v hvv]
    have hinv_v := hpref.regV_visited v hvlt (by rw [hv_l]; exact hJlt)
    rw [hv_l] at hinv_v
    exact hinv_v

/-- **Lemma 3 (`lemma:forinvariant-Ri`, *Invariant 2*, both directions, `main.tex:499–502`)**:
for any pattern `P` with `2 ≤ |P| ≤ N_sup` and any `1 ≤ k ≤ G.numLevels`, after completing levels
`0, ..., k - 1`, for every visited node index `t < levelPrefixCount G k`:
`∃ j₀ : Fin N_sup, R_t[j₀] = true` if and only if there exists a match for `P` in `G` ending at
some vertex `v_i` with `i ≤ t`. -/
theorem lemma_forinvariant_Ri {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    {N_sup : ℕ} (hN : 0 < N_sup) (hP : 2 ≤ P.length) (hPN : P.length ≤ N_sup)
    (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ G.numLevels)
    (t : ℕ) (ht : t < levelPrefixCount G k) :
    (∃ j₀ : Fin N_sup,
      (smlgBranchAfterLevels G P hN k j₀).regR ⟨t, lt_of_lt_of_le ht
        (levelPrefixCount_le_numVertices G hkL)⟩ = true) ↔
      ∃ i : Fin G.numVertices, i.val ≤ t ∧ HasGraphMatchEndingAt G.toLabeledDigraph P i := by
  have hPpos : 0 < P.length := by omega
  have hinv : ∀ j₀ : Fin N_sup, SMLGStateInv G P hN j₀ k (levelPrefixCount G k)
      (smlgBranchAfterLevels G P hN k j₀) := fun j₀ ↦
    smlgAfterLevels_inv G P hN hPpos j₀ k hk1 hkL
  induction t with
  | zero =>
    have htn : 0 < G.numVertices := lt_of_lt_of_le ht (levelPrefixCount_le_numVertices G hkL)
    have hlayer0 : G.toLayered.layer ⟨0, htn⟩ = 0 := by
      by_contra hne
      have hpos := G.val_pos_of_layer_pos (v := ⟨0, htn⟩) (by omega)
      dsimp at hpos
      omega
    constructor
    · rintro ⟨j₀, hj₀⟩
      rw [(hinv j₀).regR_visited ⟨0, htn⟩ ht] at hj₀
      simp [hlayer0] at hj₀
    · rintro ⟨i, hi0, hmatch⟩
      have hi_eq : i = ⟨0, htn⟩ := Fin.ext (by dsimp; omega)
      subst hi_eq
      exact absurd hmatch (G.not_hasGraphMatchEndingAt_of_layer_zero hP hlayer0)
  | succ t ih =>
    have ht' : t + 1 < G.numVertices := lt_of_lt_of_le ht (levelPrefixCount_le_numVertices G hkL)
    by_cases hlayer0 : G.toLayered.layer ⟨t + 1, ht'⟩ = 0
    · constructor
      · rintro ⟨j₀, hj₀⟩
        rw [(hinv j₀).regR_visited ⟨t + 1, ht'⟩ ht] at hj₀
        simp [hlayer0] at hj₀
      · rintro ⟨i, hile, hmatch⟩
        have hli : G.toLayered.layer i = 0 := by
          have hmono := G.layer_mono (u := i) (v := ⟨t + 1, ht'⟩) hile
          omega
        exact absurd hmatch (G.not_hasGraphMatchEndingAt_of_layer_zero hP hli)
    · have hl_at : ∀ j₀ : Fin N_sup,
          (smlgBranchAfterLevels G P hN k j₀).regR ⟨t + 1, ht'⟩ = true ↔
            ((jAt hN j₀ (G.toLayered.layer ⟨t + 1, ht'⟩)).val = P.length - 1 ∧
              HasGraphMatchEndingAt G.toLabeledDigraph P ⟨t + 1, ht'⟩) ∨
            (smlgBranchAfterLevels G P hN k j₀).regR ⟨t, by omega⟩ = true := by
        intro j₀
        rw [(hinv j₀).regR_visited ⟨t + 1, ht'⟩ ht]
        simp only [hlayer0, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          hPpos, true_and, Nat.add_sub_cancel]
        refine or_congr_left ?_
        constructor
        · rintro ⟨hV, hJ⟩
          refine ⟨hJ, ?_⟩
          have hpref := ((hinv j₀).regV_visited ⟨t + 1, ht'⟩ ht (by omega)).mp hV
          rw [hJ, hasPrefixMatchEndingAt_last_iff G.toLabeledDigraph P hPpos] at hpref
          exact hpref
        · rintro ⟨hJ, hmatch⟩
          refine ⟨?_, hJ⟩
          rw [(hinv j₀).regV_visited ⟨t + 1, ht'⟩ ht (by omega), hJ,
            hasPrefixMatchEndingAt_last_iff G.toLabeledDigraph P hPpos]
          exact hmatch
      constructor
      · rintro ⟨j₀, hj₀⟩
        rcases (hl_at j₀).mp hj₀ with ⟨_, hcur⟩ | hprev
        · exact ⟨⟨t + 1, ht'⟩, le_rfl, hcur⟩
        · obtain ⟨i, hile, hi_match⟩ := (ih (by omega)).mp ⟨j₀, hprev⟩
          exact ⟨i, by omega, hi_match⟩
      · rintro ⟨i, hile, hi_match⟩
        by_cases hieq : i.val = t + 1
        · have hi_fin : i = ⟨t + 1, ht'⟩ := Fin.ext hieq
          subst hi_fin
          obtain ⟨j₀, hj₀⟩ :=
            exists_jAt_eq hN (G.toLayered.layer ⟨t + 1, ht'⟩) ⟨P.length - 1, by omega⟩
          refine ⟨j₀, (hl_at j₀).mpr (Or.inl ⟨?_, hi_match⟩)⟩
          rw [hj₀]
        · obtain ⟨j₀, hj₀⟩ := (ih (by omega)).mpr ⟨i, by omega, hi_match⟩
          exact ⟨j₀, (hl_at j₀).mpr (Or.inr hj₀)⟩

/-- **Final flag equivalence for Algorithm 2** (`k = G.numLevels`, `t = n - 1`, `main.tex:518`):
for any nonempty level DAG `G` and `P` with `2 ≤ |P| ≤ N_sup`, the final register `R_{n - 1}`
has at least one `|1⟩` branch iff `HasGraphMatch G P`. -/
theorem smlg_final_flag_iff_hasMatch {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α)
    (P : List α) {N_sup : ℕ} (hN : 0 < N_sup) (hV : 0 < G.numVertices)
    (hP : 2 ≤ P.length) (hPN : P.length ≤ N_sup) :
    (∃ j₀ : Fin N_sup, (smlgFinalBranch G P hN j₀).regR ⟨G.numVertices - 1, by omega⟩ = true) ↔
      HasGraphMatch G.toLabeledDigraph P := by
  have hL : 1 ≤ G.numLevels := by
    have := G.layer_lt ⟨0, hV⟩
    omega
  have hinv := lemma_forinvariant_Ri G P hN hP hPN G.numLevels hL le_rfl
    (G.numVertices - 1) (by rw [levelPrefixCount_numLevels]; omega)
  rw [show smlgFinalBranch G P hN = smlgBranchAfterLevels G P hN G.numLevels from rfl, hinv,
    hasGraphMatch_iff]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, by omega, hi⟩

/-! ### Appendix A: Power-of-Two Reductions for Level DAGs (`main.tex:543–546`) -/

/-- **Appendix A padded-QRAM reduction (`main.tex:543`)**: for any `P` with `2 ≤ |P|`, choosing
the unique power of two `2^x` with `|P| ≤ 2^x < 2 |P|` and padding QRAM matrix entries with `true`
for `j ≥ |P|` preserves exact match detection in `R_{n - 1}`. -/
theorem smlg_paddedQRAM_correctness {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α)
    (P : List α) (hV : 0 < G.numVertices) (hP : 2 ≤ P.length)
    (x : ℕ) (hx : P.length ≤ 2 ^ x) :
    (∃ j₀ : Fin (2 ^ x),
      (smlgFinalBranch G P (by positivity : 0 < 2 ^ x) j₀).regR
        ⟨G.numVertices - 1, by omega⟩ = true) ↔
      HasGraphMatch G.toLabeledDigraph P :=
  smlg_final_flag_iff_hasMatch G P (by positivity) hV hP hx

/-! ### Branch-Agreement Lemma Under Relabeling of Source Nodes -/

/-- Relabeling an `IndexedLevelDAG` while keeping its vertex count, levels, and edges
definitionally unchanged. -/
abbrev IndexedLevelDAG.withLabel {α : Type*} (G : IndexedLevelDAG α)
    (lbl' : Fin G.numVertices → α) : IndexedLevelDAG α :=
  { G with label := lbl' }

/-- If two level DAGs share the same topology and agree on all non-source vertex labels
(`layer v ≠ 0`), then every branch `j₀ ≠ 0` of Algorithm 2 produces the exact same final
computational-basis configuration. -/
theorem smlgFinalBranch_withLabel_eq_of_ne_zero {α : Type*} [DecidableEq α]
    (G : IndexedLevelDAG α) (lbl' : Fin G.numVertices → α) (P : List α) {N_sup : ℕ}
    (hN : 0 < N_sup) (hV : 0 < G.numVertices) (hP : 0 < P.length)
    (hlbl : ∀ v : Fin G.numVertices, G.toLayered.layer v ≠ 0 → lbl' v = G.label v)
    (j₀ : Fin N_sup) (hj₀ : j₀.val ≠ 0) :
    smlgFinalBranch (G.withLabel lbl') P hN j₀ = smlgFinalBranch G P hN j₀ := by
  have hL : 1 ≤ G.numLevels := by have := G.layer_lt ⟨0, hV⟩; omega
  have hsrc_step : ∀ (t : ℕ) (v : Fin G.numVertices)
      (hv_val : v.val = t) (cfg : SMLGConfig G.numVertices G.inDeg α N_sup),
      SMLGStateInv G P hN j₀ 0 t cfg →
      smlgSourceNodeStep (G.withLabel lbl') P v cfg = smlgSourceNodeStep G P v cfg := by
    intro t v hv_val cfg hinv
    have hlt : cfg.regI.val < G.numVertices := by rw [hinv.regI_eq, ← hv_val]; exact v.isLt
    have hv_eq : (⟨cfg.regI.val, hlt⟩ : Fin G.numVertices) = v :=
      Fin.ext (hinv.regI_eq.trans hv_val.symm)
    have hV0 := (hinv.unvisited v (by omega)).1
    have hA0 : cfg.regA = false := by
      rw [hinv.regA_eq, hinv.regJ_eq, jAt_zero]
      simp [hj₀]
    simp only [smlgSourceNodeStep, composePermList, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      smlgReadLabel, smlgReadMatrix, smlgToffoliSource, smlgIncI, Equiv.coe_fn_mk, hlt, ↓reduceDIte,
      hv_eq, hinv.regC_eq, swapNoneSome_none, Option.elim_some, hinv.regM_eq, Bool.false_xor,
      hA0, Bool.and_false, hV0, Bool.xor_self, swapNoneSome_some_self]
  have hsrc : smlgSourceNodesInit (G.withLabel lbl') P (smlgInitConfig j₀) =
      smlgSourceNodesInit G P (smlgInitConfig j₀) := by
    have hinit : SMLGStateInv G P hN j₀ 0 0
        (composePermList [smlgToggleA, smlgToggleB P.length] (smlgInitConfig j₀)) := by
      refine ⟨by simp [composePermList, smlgToggleA, smlgToggleB, smlgInitConfig],
        rfl, rfl, rfl,
        by simp [composePermList, smlgToggleA, smlgToggleB, smlgInitConfig],
        by simp [composePermList, smlgToggleA, smlgToggleB, smlgInitConfig],
        fun v hv ↦ by omega, fun v hv ↦ by omega,
        fun v _ ↦ ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩⟩
    have hpref : ∀ x ≤ (G.levelVertices 0).length,
        SMLGStateInv G P hN j₀ 0 x
          (composePermList (((G.levelVertices 0).take x).map (smlgSourceNodeStep G P))
            (composePermList [smlgToggleA, smlgToggleB P.length] (smlgInitConfig j₀))) ∧
        composePermList (((G.levelVertices 0).take x).map (smlgSourceNodeStep (G.withLabel lbl') P))
          (composePermList [smlgToggleA, smlgToggleB P.length] (smlgInitConfig j₀)) =
        composePermList (((G.levelVertices 0).take x).map (smlgSourceNodeStep G P))
          (composePermList [smlgToggleA, smlgToggleB P.length] (smlgInitConfig j₀)) := by
      intro x hx
      induction x with
      | zero => exact ⟨by simpa using hinit, rfl⟩
      | succ x ih =>
        obtain ⟨hinv_x, heq_x⟩ := ih (by omega)
        have htake : (G.levelVertices 0).take (x + 1) =
            (G.levelVertices 0).take x ++ [(G.levelVertices 0)[x]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsnoc : ∀ (f : Fin G.numVertices →
            Equiv.Perm (SMLGConfig G.numVertices G.inDeg α N_sup))
            (xs : List (Fin G.numVertices)) (y : Fin G.numVertices) cfg,
            composePermList ((xs ++ [y]).map f) cfg = f y (composePermList (xs.map f) cfg) := by
          intro f xs y cfg
          rw [List.map_append, List.map_singleton, composePermList_append, Equiv.Perm.mul_apply,
            composePermList_cons, composePermList_nil, one_mul]
        rw [htake, hsnoc, hsnoc]
        set v := (G.levelVertices 0)[x]'(by omega)
        have hv_val : v.val = x := by
          simpa [levelPrefixCount_zero] using
            levelVertices_getElem_val G (l := 0) (by omega) (x := x) (by omega)
        have hv_layer : G.toLayered.layer v = 0 := G.mem_levelVertices_iff.mp (List.getElem_mem _)
        refine ⟨smlgSourceNodeStep_preserves_inv G P hN hP j₀ x v hv_val hv_layer hinv_x, ?_⟩
        rw [heq_x]
        exact hsrc_step x v hv_val _ hinv_x
    have hfull := (hpref (G.levelVertices 0).length le_rfl).2
    rw [List.take_length] at hfull
    simpa only [smlgSourceNodesInit, composePermList_append, Equiv.Perm.mul_apply] using hfull
  have hnode : ∀ (l t : ℕ) (hl0 : 0 < l) (v : Fin G.numVertices)
      (hv_val : v.val = t) (hv_layer : G.toLayered.layer v = l)
      (hi : 0 < G.inDeg v) (hipos : 0 < v.val)
      (cfg : SMLGConfig G.numVertices G.inDeg α N_sup),
      SMLGStateInv G P hN j₀ l t cfg →
      smlgNodeStep (G.withLabel lbl') P v hi hipos cfg = smlgNodeStep G P v hi hipos cfg := by
    intro l t hl0 v hv_val hv_layer hi hipos cfg hinv
    have hlbl_v : lbl' v = G.label v := hlbl v (by omega)
    have hread : ∀ c : SMLGConfig G.numVertices G.inDeg α N_sup, c.regI.val = t →
        smlgReadLabel (G.withLabel lbl') c = smlgReadLabel G c := by
      intro c hcI
      have hlt : c.regI.val < G.numVertices := by rw [hcI, ← hv_val]; exact v.isLt
      have hv_eq : (⟨c.regI.val, hlt⟩ : Fin G.numVertices) = v :=
        Fin.ext (hcI.trans hv_val.symm)
      apply SMLGConfig.ext <;> try rfl
      simp only [smlgReadLabel, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hv_eq, hlbl_v]
    have hor : smlgOrEdgesPerm (N_sup := N_sup) (G.withLabel lbl') v hi =
        smlgOrEdgesPerm G v hi := by
      have hor_pref : ∀ (k : ℕ) (hk : k < G.inDeg v),
          smlgOrEdgesPrefix (N_sup := N_sup) (G.withLabel lbl') v k hk =
            smlgOrEdgesPrefix G v k hk := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          change smlgOrNextEdge (G.withLabel lbl') v (k + 1) (Nat.succ_pos k) hk *
              smlgOrEdgesPrefix (G.withLabel lbl') v k (by change k < G.inDeg v; omega) =
            smlgOrNextEdge G v (k + 1) (Nat.succ_pos k) hk * smlgOrEdgesPrefix G v k (by omega)
          rw [ihk (by omega)]
          rfl
      exact hor_pref (G.inDeg v - 1) (by omega)
    have hbefore : smlgNodeBeforeOp3 (G.withLabel lbl') P v hi cfg =
        smlgNodeBeforeOp3 G P v hi cfg := by
      simp only [smlgNodeBeforeOp3, smlgOperationOne, composePermList, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply]
      rw [hread cfg hinv.regI_eq, hor]
    have hmidI : (smlgNodeBeforeOp3 G P v hi cfg).regI.val = t :=
      (smlgNodeBeforeOp3_spec G P hN hP j₀ l t hl0 v hv_val hv_layer hi hinv).2.1
    simp only [smlgNodeStep, smlgIncreaseI, composePermList, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, hbefore]
    have hmidI' : (smlgReadMatrix P (smlgOperationThree v hipos
        (smlgNodeBeforeOp3 G P v hi cfg))).regI.val = t := by
      simpa [smlgReadMatrix, smlgOperationThree, composePermList, smlgToffoliR',
        smlgOrR] using hmidI
    rw [hread _ hmidI']
  have hlevels : ∀ k, 1 ≤ k → k ≤ G.numLevels →
      smlgBranchAfterLevels (G.withLabel lbl') P hN k j₀ = smlgBranchAfterLevels G P hN k j₀ := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp only [smlgBranchAfterLevels, smlgAfterLevelsPerm, Equiv.Perm.mul_apply, hsrc]
      | succ k =>
        have hprev_eq := ih (by omega) (by omega)
        have hprev_inv := smlgAfterLevels_inv G P hN hP j₀ (k + 1) (by omega) (by omega)
        have hpref : ∀ x ≤ (G.levelVertices (k + 1)).length,
            composePermList
              (((G.levelVertices (k + 1)).take x).map (smlgSafeNodeStep (G.withLabel lbl') P))
              (smlgBranchAfterLevels G P hN (k + 1) j₀) =
            composePermList (((G.levelVertices (k + 1)).take x).map (smlgSafeNodeStep G P))
              (smlgBranchAfterLevels G P hN (k + 1) j₀) := by
          intro x hx
          induction x with
          | zero => rfl
          | succ x ihx =>
            have htake : (G.levelVertices (k + 1)).take (x + 1) =
                (G.levelVertices (k + 1)).take x ++ [(G.levelVertices (k + 1))[x]'(by omega)] :=
              List.take_succ_eq_append_getElem (by omega)
            rw [htake, List.map_append, List.map_singleton, composePermList_append,
              Equiv.Perm.mul_apply, composePermList_cons, composePermList_nil, one_mul,
              List.map_append, List.map_singleton, composePermList_append,
              Equiv.Perm.mul_apply, composePermList_cons, composePermList_nil, one_mul,
              ihx (by omega)]
            set v := (G.levelVertices (k + 1))[x]'(by omega)
            have hv_val : v.val = levelPrefixCount G (k + 1) + x :=
              levelVertices_getElem_val G (by omega) (by omega)
            have hv_layer : G.toLayered.layer v = k + 1 :=
              G.mem_levelVertices_iff.mp (List.getElem_mem _)
            have hdeg : 0 < G.inDeg v := G.inDeg_pos_of_layer_pos (by omega)
            have hpos : 0 < v.val := G.val_pos_of_layer_pos (by omega)
            have hs1 : smlgSafeNodeStep (N_sup := N_sup) (G.withLabel lbl') P v =
                smlgNodeStep (G.withLabel lbl') P v hdeg hpos := by
              simp [smlgSafeNodeStep, hdeg, hpos]
            have hs2 : smlgSafeNodeStep (N_sup := N_sup) G P v =
                smlgNodeStep G P v hdeg hpos := by
              simp [smlgSafeNodeStep, hdeg, hpos]
            rw [hs1, hs2]
            have hinv_x := smlgLevelPrefix_inv G P hN hP j₀ (k + 1) (Nat.succ_pos k) (by omega)
              hprev_inv x (by omega)
            exact hnode (k + 1) (levelPrefixCount G (k + 1) + x) (Nat.succ_pos k) v
              hv_val hv_layer hdeg hpos _ hinv_x
        have hfull := hpref (G.levelVertices (k + 1)).length le_rfl
        rw [List.take_length] at hfull
        simp only [smlgBranchAfterLevels, smlgAfterLevelsPerm, smlgLevelPerm,
          Equiv.Perm.mul_apply]
        change smlgIncreaseJ hN P.length
          (composePermList ((G.levelVertices (k + 1)).map (smlgSafeNodeStep (G.withLabel lbl') P))
            (smlgBranchAfterLevels (G.withLabel lbl') P hN (k + 1) j₀)) =
          smlgIncreaseJ hN P.length
          (composePermList ((G.levelVertices (k + 1)).map (smlgSafeNodeStep G P))
            (smlgBranchAfterLevels G P hN (k + 1) j₀))
        rw [hprev_eq, hfull]
  exact hlevels G.numLevels hL le_rfl

end Papers.arxiv_2302_02848

end
