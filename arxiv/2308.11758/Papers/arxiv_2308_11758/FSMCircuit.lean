module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Quantum Circuits for Fixed Substring Matching Problems",
   arXiv:2308.11758, https://arxiv.org/abs/2308.11758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11758.LogicOperators
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary Quantum FSM Circuit, Exact Semantics, and Complexity (§4.7, Fig. 7)

This module assembles the complete quantum circuit of Section 4.7 (Fig. 7) of Cantone, Faro,
Pavone, and Viola, *Quantum Circuits for Fixed Substring Matching Problems* (`arXiv:2308.11758`),
for binary strings (`Σ = {0, 1}`), supporting all three Fixed Substring Matching problems
(`FPM`, `FFM`, and `SFSC`, Observation 2) by varying only the depth-1 initialization of `|D^{-1}⟩`.

## Main definitions

* `Papers.arxiv_2308_11758.FSMMode`, `modeInit`: problem selector (`fpm`, `ffm j`, `sfsc`).
* `Papers.arxiv_2308_11758.fsmInitState`: computational-basis input encoding `|x⟩|y⟩|d⟩|0⋯0⟩`
  with MSB-first `|d⟩`.
* `Papers.arxiv_2308_11758.fsmCircuit`: complete layered quantum circuit over
  `{NOT, CNOT, Toffoli}` (`Cslib.Quantum.GateCode`) implementing `REV`, `M`, `EXT_1 … EXT_{B-1}`,
  the `B`-step `∧` / `cROT` / `C` loop, and final `∨` disjunction.

## Main results

* `Papers.arxiv_2308_11758.fsmCircuit_isClassicalLayered`: well-formedness and per-layer
  wire-disjointness on `fsmTotalQubits n B` qubits.
* `Papers.arxiv_2308_11758.fsmCircuit_eval_ket`: exact unitary action on computational basis
  states, storing `fsmAlg x y d B (modeInit n mode)` on `rWire n B` with all ancillas restored.
* `Papers.arxiv_2308_11758.fsmCircuit_measureProb_fpm`, `fsmCircuit_measureProb_ffm`,
  `fsmCircuit_measureProb_sfsc`: exact measurement probability `1` (if true) or `0` (if false)
  for FPM, FFM, and SFSC on `Cslib.Quantum.Circuit.run`.
* `Papers.arxiv_2308_11758.fsmCircuit_depth_isBigO_log_sq`, `fsmCircuit_depth_isBigO_log_cube`:
  parallel circuit depth (and intrinsic ASAP DAG depth) is `O((log n)²)` and therefore
  `O((log n)³)` (§1, §4.7).
* `Papers.arxiv_2308_11758.fsmTotalQubits_isBigO`: total qubit count is `O(n log n)`.
-/

public section

namespace Papers.arxiv_2308_11758

open Cslib.Quantum Cslib.Quantum.GateCode

section LayoutAndMode

/-- Problem mode selecting the depth-1 initialization of register `|D^{-1}⟩` (Observation 2). -/
inductive FSMMode where
  /-- Fixed Prefix Matching (`D^{-1} = 1 0^n`). -/
  | fpm
  /-- Fixed Factor Matching at starting position `j` (`D^{-1} = 0^j 1 0^{n-j}`). -/
  | ffm (j : ℕ)
  /-- Shared Fixed Substring Checking (`D^{-1} = 1^{n+1}`). -/
  | sfsc
  deriving DecidableEq, Repr

/-- Combinatorial initial vector `D^{-1}` corresponding to each `FSMMode` (Observation 2). -/
@[expose] def modeInit (n : ℕ) : FSMMode → Fin (n + 1) → Bool
  | .fpm => initFPM n
  | .ffm j => initFFM n j
  | .sfsc => initSFSC n

@[simp] theorem modeInit_fpm (n : ℕ) : modeInit n .fpm = initFPM n := rfl
@[simp] theorem modeInit_ffm (n j : ℕ) : modeInit n (.ffm j) = initFFM n j := rfl
@[simp] theorem modeInit_sfsc (n : ℕ) : modeInit n .sfsc = initSFSC n := rfl

/-- Wire offset of binary input string `x` (`n` qubits). -/
abbrev fsmXOff : ℕ := 0

/-- Wire offset of binary input string `y` (`n` qubits). -/
abbrev fsmYOff (n : ℕ) : ℕ := n

/-- Wire offset of MSB-first (reversed in-place to LSB-first) length register `|d⟩` (`B` qubits). -/
abbrev fsmDOff (n : ℕ) : ℕ := 2 * n

/-- Wire offset of the `i`-th match vector `|λ^i⟩` (`0 ≤ i < B`, `n` qubits each). -/
abbrev fsmLamOff (n B i : ℕ) : ℕ := 2 * n + B + i * n

/-- Wire offset of the `k`-th dynamic register `|D^{k-1}⟩` (`0 ≤ k ≤ B`, `n + 1` qubits each). -/
abbrev fsmDVecOff (n B k : ℕ) : ℕ := 2 * n + B + B * n + k * (n + 1)

/-- Wire index of the single output qubit `|r⟩`. -/
abbrev fsmRWire (n B : ℕ) : ℕ := 2 * n + B + B * n + (B + 1) * (n + 1)

/-- Wire offset of the first clean ancilla bank (`n + 1` qubits, restored after every operator). -/
abbrev fsmAnc1Off (n B : ℕ) : ℕ := fsmRWire n B + 1

/-- Wire offset of the second clean ancilla bank (`n + 1` qubits, restored after every operator). -/
abbrev fsmAnc2Off (n B : ℕ) : ℕ := fsmAnc1Off n B + (n + 1)

/-- Total qubit count of the binary FSM quantum circuit (`O(n log n)` for `B = ⌊log₂ n⌋ + 1`). -/
abbrev fsmTotalQubits (n B : ℕ) : ℕ := fsmAnc2Off n B + (n + 1)

/-- Wire-layout specification for the binary FSM quantum circuit registers (§4.7). -/
theorem fsm_layout_spec (n B : ℕ) :
    fsmXOff = 0 ∧ fsmYOff n = n ∧ fsmDOff n = 2 * n ∧
    (∀ i, fsmLamOff n B i = 2 * n + B + i * n) ∧
    (∀ i, fsmDVecOff n B i = 2 * n + B + B * n + i * (n + 1)) ∧
    fsmRWire n B = 2 * n + B + B * n + (B + 1) * (n + 1) ∧
    fsmAnc1Off n B = fsmRWire n B + 1 ∧
    fsmAnc2Off n B = fsmAnc1Off n B + (n + 1) ∧
    fsmTotalQubits n B = fsmAnc2Off n B + (n + 1) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Output qubit index as an element of `Fin (fsmTotalQubits n B)`. -/
def fsmRFin (n B : ℕ) : Fin (fsmTotalQubits n B) :=
  ⟨fsmRWire n B, by dsimp only [fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega⟩

/-- Underlying natural-number wire index of `fsmRFin n B`. -/
theorem fsmRFin_val (n B : ℕ) : (fsmRFin n B).1 = fsmRWire n B := by rfl

/-- Computational basis input state `|x⟩|y⟩|d⟩|0⋯0⟩` on `fsmTotalQubits n B` qubits, with `|d⟩`
encoded MSB-first (`d.testBit (B - 1 - i)` at offset `fsmDOff n + i`, §4.3 & §4.7). -/
def fsmInitState (n B : ℕ) (x y : Fin n → Bool) (d : ℕ) : Fin (fsmTotalQubits n B) → Bool :=
  fun q =>
    if h1 : q.1 < n then x ⟨q.1, h1⟩
    else if h2 : q.1 < 2 * n then y ⟨q.1 - n, by omega⟩
    else if q.1 < 2 * n + B then d.testBit (B - 1 - (q.1 - 2 * n))
    else false

/-- Reading any wire `q` from `fsmInitState`. -/
theorem readBit_fsmInitState (n B : ℕ) (x y : Fin n → Bool) (d q : ℕ) :
    readBit (fsmInitState n B x y d) q =
      if h1 : q < n then x ⟨q, h1⟩
      else if h2 : q < 2 * n then y ⟨q - n, by omega⟩
      else if q < 2 * n + B then d.testBit (B - 1 - (q - 2 * n))
      else false := by
  by_cases hlt : q < fsmTotalQubits n B
  · rw [readBit_of_lt _ hlt, fsmInitState]
  · rw [readBit_of_le _ (not_lt.mp hlt)]
    dsimp only [fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire] at hlt
    have h1 : ¬ q < n := by omega
    have h2 : ¬ q < 2 * n := by omega
    have h3 : ¬ q < 2 * n + B := by omega
    simp [h1, h2, h3]

/-- Helper inequality `(i + 1) * m ≤ k * m` from `i < k`. -/
private theorem add_one_mul_le_of_lt {i k m : ℕ} (h : i < k) : i * m + m ≤ k * m := by
  have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

private theorem fsmLamOff_inj {n B i₁ i₂ q : ℕ}
    (h1 : inBlock (fsmLamOff n B i₁) n q) (h2 : inBlock (fsmLamOff n B i₂) n q) :
    i₁ = i₂ := by
  dsimp only [fsmLamOff] at h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := add_one_mul_le_of_lt (i := i₁) (k := i₂) (m := n) hlt; omega
  · have := add_one_mul_le_of_lt (i := i₂) (k := i₁) (m := n) hgt; omega

private theorem fsmDVecOff_inj {n B j₁ j₂ q : ℕ}
    (h1 : inBlock (fsmDVecOff n B j₁) (n + 1) q) (h2 : inBlock (fsmDVecOff n B j₂) (n + 1) q) :
    j₁ = j₂ := by
  dsimp only [fsmDVecOff] at h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := add_one_mul_le_of_lt (i := j₁) (k := j₂) (m := n + 1) hlt; omega
  · have := add_one_mul_le_of_lt (i := j₂) (k := j₁) (m := n + 1) hgt; omega

private theorem matchVec_congr_idx {n : ℕ} (x y : Fin n → Bool) {i₁ i₂ : ℕ}
    {j₁ j₂ : Fin n} (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) :
    matchVec x y i₁ j₁ = matchVec x y i₂ j₂ := by
  subst hi; exact congrArg (matchVec x y i₁) (Fin.ext hj)

private theorem fsmIter_congr_idx {n : ℕ} (x y : Fin n → Bool) (d : ℕ)
    (init : Fin (n + 1) → Bool) {k₁ k₂ : ℕ} {r₁ r₂ : Fin (n + 1)}
    (hk : k₁ = k₂) (hr : r₁.1 = r₂.1) :
    fsmIter x y d init k₁ r₁ = fsmIter x y d init k₂ r₂ := by
  subst hk; exact congrArg (fsmIter x y d init k₁) (Fin.ext hr)

end LayoutAndMode

section BinaryCircuitDefinition

/-- Depth-`≤ 1` circuit initializing `|D^{-1}⟩` at `[d0Off, d0Off + n + 1)` from `|0^{n+1}⟩`
according to `mode` (Observation 2). -/
def initDCircuit (d0Off n : ℕ) : FSMMode → LayeredCircuit
  | .fpm => [[(false, d0Off, [])]]
  | .ffm j => if j ≤ n then [[(false, d0Off + j, [])]] else []
  | .sfsc => [(List.range (n + 1)).map fun k => (false, d0Off + k, [])]

/-- Depth bound for `initDCircuit`: at most `1`. -/
theorem initDCircuit_depth_le (d0Off n : ℕ) (mode : FSMMode) :
    layeredDepth (initDCircuit d0Off n mode) ≤ 1 := by
  cases mode with
  | fpm => simp [initDCircuit]
  | ffm j =>
    dsimp only [initDCircuit]
    split_ifs <;> simp
  | sfsc => simp [initDCircuit]

/-- Every gate in `initDCircuit d0Off n mode` acts exclusively inside `[d0Off, d0Off + n + 1)`. -/
theorem initDCircuit_qubits_subset (d0Off n : ℕ) (mode : FSMMode) :
    ∀ g ∈ (initDCircuit d0Off n mode).flatten, ∀ q ∈ gateQubits g, inBlock d0Off (n + 1) q := by
  intro g hg q hq
  cases mode with
  | fpm =>
    simp only [initDCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at hg
    subst hg
    simp only [gateQubits_mk, List.mem_singleton] at hq
    omega
  | ffm j =>
    dsimp only [initDCircuit] at hg
    split_ifs at hg with hjn
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at hg
      subst hg
      simp only [gateQubits_mk, List.mem_singleton] at hq
      omega
    · simp at hg
  | sfsc =>
    simp only [initDCircuit, List.flatten_cons, List.flatten_nil, List.append_nil] at hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hk
    simp only [gateQubits_mk, List.mem_singleton] at hq
    omega

/-- `initDCircuit` is a valid classical layered circuit on `N` qubits. -/
theorem initDCircuit_isClassicalLayered {N d0Off n : ℕ} (hN : d0Off + (n + 1) ≤ N)
    (mode : FSMMode) : IsClassicalLayered N (initDCircuit d0Off n mode) := by
  cases mode with
  | fpm =>
    refine IsClassicalLayered.cons ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
      (IsClassicalLayered.nil N)
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [WellFormed, show d0Off < N by omega]⟩
  | ffm j =>
    dsimp only [initDCircuit]
    split_ifs with hjn
    · refine IsClassicalLayered.cons ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
        (IsClassicalLayered.nil N)
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨rfl, by simp [WellFormed, show d0Off + j < N by omega]⟩
    · exact IsClassicalLayered.nil N
  | sfsc =>
    refine IsClassicalLayered.cons ⟨fun g hg => ?_,
      pairwise_map_gatesDisjoint List.nodup_range fun i _ j _ hne q h1 h2 => ?_⟩
      (IsClassicalLayered.nil N)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hk
      exact ⟨rfl, by simp [WellFormed, show d0Off + k < N by omega]⟩
    · simp only [gateQubits_mk, List.mem_singleton] at h1 h2; omega

/-- Semantics of `initDCircuit`: XORs `modeInit n mode` into `[d0Off, d0Off + n + 1)` and leaves
all other wires unchanged. -/
theorem readBit_classicalRun_initDCircuit {N d0Off n : ℕ} (hN : d0Off + (n + 1) ≤ N)
    (mode : FSMMode) (s : Fin N → Bool) (q : ℕ) :
    readBit (classicalRun (initDCircuit d0Off n mode).flatten s) q =
      if h : inBlock d0Off (n + 1) q then
        (readBit s q ^^ modeInit n mode ⟨q - d0Off, by omega⟩)
      else readBit s q := by
  cases mode with
  | fpm =>
    simp only [initDCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_nil, Bool.and_true, modeInit, initFPM_apply]
    by_cases hq : inBlock d0Off (n + 1) q
    · rw [dite_eq_left hq]
      by_cases h0 : q = d0Off
      · subst h0; simp [show q < N by omega]
      · have hne : q - d0Off ≠ 0 := by omega
        simp [h0, hne]
    · rw [dite_eq_right hq]
      have hne : q ≠ d0Off := by omega
      simp [hne]
  | ffm j =>
    dsimp only [initDCircuit]
    by_cases hjn : j ≤ n
    · simp only [hjn, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
        classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
        List.all_nil, Bool.and_true, modeInit, initFFM_apply]
      by_cases hq : inBlock d0Off (n + 1) q
      · rw [dite_eq_left hq]
        by_cases hj : q = d0Off + j
        · subst hj; simp [show d0Off + j < N by omega]
        · have hne : q - d0Off ≠ j := by omega
          simp [hj, hne]
      · rw [dite_eq_right hq]
        have hne : q ≠ d0Off + j := by omega
        simp [hne]
    · simp only [hjn, ↓reduceIte, List.flatten_nil, classicalRun_nil, modeInit, initFFM_apply]
      by_cases hq : inBlock d0Off (n + 1) q
      · rw [dite_eq_left hq]
        have hne : q - d0Off ≠ j := by omega
        simp [hne]
      · rw [dite_eq_right hq]
  | sfsc =>
    have hL := (initDCircuit_isClassicalLayered hN .sfsc) _ (List.mem_cons_self ..)
    simp only [initDCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      modeInit, initSFSC_apply, Bool.xor_true]
    by_cases hq : inBlock d0Off (n + 1) q
    · rw [dite_eq_left hq]
      have hg : ((false, q, []) : GateCode) ∈
          (List.range (n + 1)).map fun k => ((false, d0Off + k, []) : GateCode) :=
        List.mem_map.mpr ⟨q - d0Off, List.mem_range.mpr (by omega), by
          simp [show d0Off + (q - d0Off) = q by omega]⟩
      simpa using readBit_classicalRun_layer_of_mem hL s hg
    · rw [dite_eq_right hq]
      refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) s
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hk
      dsimp only [target_mk] at heq
      exact hq ⟨by omega, by omega⟩

/-- Initialization stage (§4.7, Fig. 7): reverses `|d⟩` into `|d̄⟩` in parallel with initializing
`|D^{-1}⟩`, in depth `≤ 3`. -/
@[expose] def fsmInitStage (n B : ℕ) (mode : FSMMode) : LayeredCircuit :=
  parLayers (revCircuit (fsmDOff n) B) (initDCircuit (fsmDVecOff n B 0) n mode)

/-- Extension chain `EXT_1 ; EXT_2 ; … ; EXT_k` computing `λ^1, …, λ^k` sequentially from `λ^0`. -/
@[expose] def fsmLambdaExtLoop (n B : ℕ) : ℕ → LayeredCircuit
  | 0 => []
  | k + 1 => fsmLambdaExtLoop n B k ++
      extCircuit (fsmLamOff n B k) (fsmLamOff n B (k + 1)) n (2 ^ k)

@[simp] theorem fsmLambdaExtLoop_zero (n B : ℕ) : fsmLambdaExtLoop n B 0 = [] := rfl

theorem fsmLambdaExtLoop_succ (n B k : ℕ) :
    fsmLambdaExtLoop n B (k + 1) =
      fsmLambdaExtLoop n B k ++ extCircuit (fsmLamOff n B k) (fsmLamOff n B (k + 1)) n (2 ^ k) :=
  rfl

/-- Match-and-extension stage (§4.2, §4.7): computes `λ^0` via `M` and `λ^1, …, λ^{B-1}` via
`EXT_1 … EXT_{B-1}` in depth `≤ 2 * B + 2`. -/
@[expose] def fsmLambdaStage (n B : ℕ) : LayeredCircuit :=
  if B = 0 then []
  else matchCircuit fsmXOff (fsmYOff n) (fsmLamOff n B 0) n ++ fsmLambdaExtLoop n B (B - 1)

/-- Single iteration `i` of the dynamic `D` update (§4.7, Fig. 7):
controlled conjunction `∧`, controlled circular shift `cROT_{2^i}`, and reversal-controlled
copy `C`. -/
@[expose] def fsmDStepCircuit (n B i : ℕ) : LayeredCircuit :=
  ctrlAndCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmLamOff n B i) (fsmDVecOff n B (i + 1))
    (fsmAnc1Off n B) (fsmAnc2Off n B) n ++
  ctrlRotCircuit (fsmDOff n + i) (fsmDVecOff n B (i + 1)) (n + 1) (2 ^ i) (fsmAnc1Off n B) ++
  crcCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmDVecOff n B (i + 1)) (fsmAnc1Off n B) (n + 1)

/-- Gate-list decomposition of a single dynamic update step `fsmDStepCircuit n B i`. -/
theorem fsmDStepCircuit_flatten (n B i : ℕ) :
    (fsmDStepCircuit n B i).flatten =
      (ctrlAndCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmLamOff n B i) (fsmDVecOff n B (i + 1))
        (fsmAnc1Off n B) (fsmAnc2Off n B) n).flatten ++
      (ctrlRotCircuit (fsmDOff n + i) (fsmDVecOff n B (i + 1)) (n + 1) (2 ^ i)
        (fsmAnc1Off n B)).flatten ++
      (crcCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmDVecOff n B (i + 1)) (fsmAnc1Off n B)
        (n + 1)).flatten := by
  simp [fsmDStepCircuit]

/-- `k`-step dynamic loop computing `D^0, …, D^{k-1}` sequentially. -/
@[expose] def fsmDLoop (n B : ℕ) : ℕ → LayeredCircuit
  | 0 => []
  | k + 1 => fsmDLoop n B k ++ fsmDStepCircuit n B k

@[simp] theorem fsmDLoop_zero (n B : ℕ) : fsmDLoop n B 0 = [] := rfl

theorem fsmDLoop_succ (n B k : ℕ) :
    fsmDLoop n B (k + 1) = fsmDLoop n B k ++ fsmDStepCircuit n B k := rfl

/-- **Complete binary quantum FSM circuit (§4.7, Fig. 7)** on `fsmTotalQubits n B` qubits:
`Init (REV ∥ initD) ; Lambda (M ; EXT_1 … EXT_{B-1}) ; D-Loop (∧ ; cROT ; C) ; Disjunction (∨)`. -/
@[expose] def fsmCircuit (n B : ℕ) (mode : FSMMode) : LayeredCircuit :=
  fsmInitStage n B mode ++
  fsmLambdaStage n B ++
  fsmDLoop n B B ++
  disjCircuit (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)

/-- Gate-list decomposition of `fsmCircuit` into initialization, binary match `M`, and core tail. -/
theorem fsmCircuit_flatten_of_pos (n B : ℕ) (mode : FSMMode) (hB : 0 < B) :
    (fsmCircuit n B mode).flatten =
      (fsmInitStage n B mode).flatten ++
      (matchCircuit fsmXOff (fsmYOff n) (fsmLamOff n B 0) n).flatten ++
      ((fsmLambdaExtLoop n B (B - 1)).flatten ++ (fsmDLoop n B B).flatten ++
        (disjCircuit (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)).flatten) := by
  have hBne : B ≠ 0 := Nat.ne_of_gt hB
  simp [fsmCircuit, fsmLambdaStage, hBne, List.flatten_append, List.append_assoc]

/-- Depth bound for `fsmInitStage`: `≤ 3`. -/
theorem fsmInitStage_depth_le (n B : ℕ) (mode : FSMMode) :
    layeredDepth (fsmInitStage n B mode) ≤ 3 := by
  simp only [fsmInitStage, layeredDepth_parLayers]
  have h1 := revCircuit_depth_le (fsmDOff n) B
  have h2 := initDCircuit_depth_le (fsmDVecOff n B 0) n mode
  omega

/-- Exact depth of `fsmLambdaExtLoop n B k`: `2 * k`. -/
@[simp] theorem fsmLambdaExtLoop_depth (n B k : ℕ) :
    layeredDepth (fsmLambdaExtLoop n B k) = 2 * k := by
  induction k with
  | zero => simp [fsmLambdaExtLoop]
  | succ k ih =>
    simp only [fsmLambdaExtLoop, layeredDepth_append, extCircuit_depth, ih]
    omega

/-- Depth bound for `fsmLambdaStage`: `≤ 2 * B + 2`. -/
theorem fsmLambdaStage_depth_le (n B : ℕ) :
    layeredDepth (fsmLambdaStage n B) ≤ 2 * B + 2 := by
  unfold fsmLambdaStage
  split_ifs
  · simp
  · simp only [layeredDepth_append, matchCircuit_depth, fsmLambdaExtLoop_depth]
    omega

/-- Depth bound for a single `fsmDStepCircuit`: `≤ 6 * Nat.clog 2 (n + 2) + 12` (`O(log n)`). -/
theorem fsmDStepCircuit_depth_le (n B i : ℕ) :
    layeredDepth (fsmDStepCircuit n B i) ≤ 6 * Nat.clog 2 (n + 2) + 12 := by
  simp only [fsmDStepCircuit, layeredDepth_append]
  have h1 := ctrlAndCircuit_depth_le (fsmDOff n + i) (fsmDVecOff n B i) (fsmLamOff n B i)
    (fsmDVecOff n B (i + 1)) (fsmAnc1Off n B) (fsmAnc2Off n B) n
  have h2 := ctrlRotCircuit_depth_le (fsmDOff n + i) (fsmDVecOff n B (i + 1))
    (n + 1) (2 ^ i) (fsmAnc1Off n B)
  have h3 := crcCircuit_depth_le (fsmDOff n + i) (fsmDVecOff n B i)
    (fsmDVecOff n B (i + 1)) (fsmAnc1Off n B) (n + 1)
  have hm1 : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  have hm2 : Nat.clog 2 ((n + 1) / 2 + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  have hm3 : Nat.clog 2 (n + 1 + 1) = Nat.clog 2 (n + 2) := rfl
  omega

/-- Depth bound for `fsmDLoop n B k`: `≤ k * (6 * Nat.clog 2 (n + 2) + 12)`. -/
theorem fsmDLoop_depth_le (n B k : ℕ) :
    layeredDepth (fsmDLoop n B k) ≤ k * (6 * Nat.clog 2 (n + 2) + 12) := by
  induction k with
  | zero => simp [fsmDLoop]
  | succ k ih =>
    simp only [fsmDLoop, layeredDepth_append]
    have hstep := fsmDStepCircuit_depth_le n B k
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Concrete depth bound for the complete binary FSM quantum circuit `fsmCircuit`. -/
theorem fsmCircuit_depth_le (n B : ℕ) (mode : FSMMode) :
    layeredDepth (fsmCircuit n B mode) ≤
      B * (6 * Nat.clog 2 (n + 2) + 14) + 2 * Nat.clog 2 (n + 1) + 8 := by
  simp only [fsmCircuit, layeredDepth_append]
  have h1 := fsmInitStage_depth_le n B mode
  have h2 := fsmLambdaStage_depth_le n B
  have h3 := fsmDLoop_depth_le n B B
  have h4 := disjCircuit_depth_le (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)
  have hmul : B * (6 * Nat.clog 2 (n + 2) + 14) = B * (6 * Nat.clog 2 (n + 2) + 12) + 2 * B := by
    ring
  omega

/-- `fsmInitStage` is a valid classical layered circuit on `fsmTotalQubits n B` qubits. -/
theorem fsmInitStage_isClassicalLayered (n B : ℕ) (mode : FSMMode) :
    IsClassicalLayered (fsmTotalQubits n B) (fsmInitStage n B mode) := by
  refine isClassicalLayered_parLayers
    (revCircuit_isClassicalLayered (by
      dsimp only [fsmDOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega))
    (initDCircuit_isClassicalLayered (by
      have := add_one_mul_le_of_lt (i := 0) (k := B + 1) (m := n + 1) (by omega)
      dsimp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega) mode) ?_
  intro g₁ hg₁ g₂ hg₂ q hq₁ hq₂
  have h1 := revCircuit_qubits_subset (fsmDOff n) B g₁ hg₁ q hq₁
  have h2 := initDCircuit_qubits_subset (fsmDVecOff n B 0) n mode g₂ hg₂ q hq₂
  dsimp only [fsmDOff, fsmDVecOff] at h1 h2
  omega

/-- `fsmLambdaExtLoop n B k` is a valid classical layered circuit when `k < B`. -/
theorem fsmLambdaExtLoop_isClassicalLayered (n B : ℕ) :
    ∀ k < B, IsClassicalLayered (fsmTotalQubits n B) (fsmLambdaExtLoop n B k)
  | 0, _ => IsClassicalLayered.nil _
  | k + 1, hk => by
    refine (fsmLambdaExtLoop_isClassicalLayered n B k (by omega)).append ?_
    have hm1 := add_one_mul_le_of_lt (i := k) (k := B) (m := n) (by omega)
    have hm2 := add_one_mul_le_of_lt (i := k + 1) (k := B) (m := n) hk
    refine extCircuit_isClassicalLayered (Nat.two_pow_pos k)
      (by dsimp only [fsmLamOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by dsimp only [fsmLamOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega) ?_
    exact Or.inl (by dsimp only [fsmLamOff]; rw [Nat.add_mul, Nat.one_mul]; omega)

/-- `fsmLambdaStage` is a valid classical layered circuit on `fsmTotalQubits n B` qubits. -/
theorem fsmLambdaStage_isClassicalLayered (n B : ℕ) :
    IsClassicalLayered (fsmTotalQubits n B) (fsmLambdaStage n B) := by
  unfold fsmLambdaStage
  split_ifs with hB
  · exact IsClassicalLayered.nil _
  · have h0 : n ≤ B * n := by
      have := add_one_mul_le_of_lt (i := 0) (k := B) (m := n) (by omega)
      simpa using this
    have hmc := matchCircuit_isClassicalLayered (N := fsmTotalQubits n B)
      (xOff := fsmXOff) (yOff := fsmYOff n) (outOff := fsmLamOff n B 0) (n := n)
      (by dsimp only [fsmXOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by dsimp only [fsmYOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by dsimp only [fsmLamOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (Or.inl (by dsimp only [fsmXOff, fsmYOff]; omega))
      (Or.inl (by dsimp only [fsmXOff, fsmLamOff]; omega))
      (Or.inl (by dsimp only [fsmYOff, fsmLamOff]; omega))
    exact hmc.append (fsmLambdaExtLoop_isClassicalLayered n B (B - 1) (by omega))

/-- `fsmDStepCircuit n B i` is a valid classical layered circuit when `i < B`. -/
theorem fsmDStepCircuit_isClassicalLayered {n B i : ℕ} (hi : i < B) :
    IsClassicalLayered (fsmTotalQubits n B) (fsmDStepCircuit n B i) := by
  have hli := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hi
  have hdi := add_one_mul_le_of_lt (i := i) (k := B + 1) (m := n + 1) (by omega)
  have hdi1 := add_one_mul_le_of_lt (i := i + 1) (k := B + 1) (m := n + 1) (by omega)
  have hsepD : fsmDVecOff n B i + (n + 1) ≤ fsmDVecOff n B (i + 1) := by
    dsimp only [fsmDVecOff]; rw [Nat.add_mul, Nat.one_mul]; omega
  dsimp only [fsmDStepCircuit]
  have hand : IsClassicalLayered (fsmTotalQubits n B)
      (ctrlAndCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmLamOff n B i)
        (fsmDVecOff n B (i + 1)) (fsmAnc1Off n B) (fsmAnc2Off n B) n) := by
    dsimp only [fsmDOff, fsmLamOff, fsmDVecOff, fsmRWire, fsmAnc1Off, fsmAnc2Off,
      fsmTotalQubits] at hsepD ⊢
    exact ctrlAndCircuit_isClassicalLayered (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  have hrot : IsClassicalLayered (fsmTotalQubits n B)
      (ctrlRotCircuit (fsmDOff n + i) (fsmDVecOff n B (i + 1)) (n + 1) (2 ^ i)
        (fsmAnc1Off n B)) := by
    dsimp only [fsmDOff, fsmDVecOff, fsmRWire, fsmAnc1Off, fsmAnc2Off, fsmTotalQubits]
    exact ctrlRotCircuit_isClassicalLayered (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))
  have hcrc : IsClassicalLayered (fsmTotalQubits n B)
      (crcCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmDVecOff n B (i + 1))
        (fsmAnc1Off n B) (n + 1)) := by
    dsimp only [fsmDOff, fsmDVecOff, fsmRWire, fsmAnc1Off, fsmAnc2Off, fsmTotalQubits] at hsepD ⊢
    exact crcCircuit_isClassicalLayered (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
  exact (hand.append hrot).append hcrc

/-- `fsmDLoop n B k` is a valid classical layered circuit when `k ≤ B`. -/
theorem fsmDLoop_isClassicalLayered (n B : ℕ) :
    ∀ k ≤ B, IsClassicalLayered (fsmTotalQubits n B) (fsmDLoop n B k)
  | 0, _ => IsClassicalLayered.nil _
  | k + 1, hk =>
    (fsmDLoop_isClassicalLayered n B k (by omega)).append
      (fsmDStepCircuit_isClassicalLayered (by omega))

/-- **Validity of `fsmCircuit`**: every layer is well-formed, wire-disjoint, and classical on
`fsmTotalQubits n B` qubits. -/
theorem fsmCircuit_isClassicalLayered (n B : ℕ) (mode : FSMMode) :
    IsClassicalLayered (fsmTotalQubits n B) (fsmCircuit n B mode) := by
  have hdB : fsmDVecOff n B B + (n + 1) ≤ fsmRWire n B := by
    have := add_one_mul_le_of_lt (i := B) (k := B + 1) (m := n + 1) (by omega)
    dsimp only [fsmDVecOff, fsmRWire]; omega
  have hdisj : IsClassicalLayered (fsmTotalQubits n B)
      (disjCircuit (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)) := by
    dsimp only [fsmDVecOff, fsmRWire, fsmAnc1Off, fsmAnc2Off, fsmTotalQubits] at hdB ⊢
    exact disjCircuit_isClassicalLayered (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))
  exact (((fsmInitStage_isClassicalLayered n B mode).append
    (fsmLambdaStage_isClassicalLayered n B)).append
    (fsmDLoop_isClassicalLayered n B B le_rfl)).append hdisj

end BinaryCircuitDefinition

section BinarySemantics

/-- Exact state after `fsmInitStage`: reverses `|d⟩` to LSB-first `d.testBit i`, initializes
`D^{-1}` to `modeInit n mode`, and leaves all other wires unchanged. -/
theorem readBit_classicalRun_fsmInitStage (n B : ℕ) (mode : FSMMode)
    (x y : Fin n → Bool) (d q : ℕ) :
    readBit (classicalRun (fsmInitStage n B mode).flatten (fsmInitState n B x y d)) q =
      if h1 : q < n then x ⟨q, h1⟩
      else if h2 : q < 2 * n then y ⟨q - n, by omega⟩
      else if q < 2 * n + B then d.testBit (q - 2 * n)
      else if hD : inBlock (fsmDVecOff n B 0) (n + 1) q then
        modeInit n mode ⟨q - fsmDVecOff n B 0, by omega⟩
      else false := by
  have hdisj : ∀ g₁ ∈ (revCircuit (fsmDOff n) B).flatten,
      ∀ g₂ ∈ (initDCircuit (fsmDVecOff n B 0) n mode).flatten, GatesDisjoint g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ p hp₁ hp₂
    have h1 := revCircuit_qubits_subset (fsmDOff n) B g₁ hg₁ p hp₁
    have h2 := initDCircuit_qubits_subset (fsmDVecOff n B 0) n mode g₂ hg₂ p hp₂
    dsimp only [fsmDOff, fsmDVecOff] at h1 h2; omega
  have hd0N : fsmDVecOff n B 0 + (n + 1) ≤ fsmTotalQubits n B := by
    have := add_one_mul_le_of_lt (i := 0) (k := B + 1) (m := n + 1) (by omega)
    dsimp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega
  rw [fsmInitStage, classicalRun_parLayers hdisj,
    readBit_classicalRun_initDCircuit hd0N mode,
    readBit_classicalRun_revCircuit (by
      dsimp only [fsmDOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)]
  by_cases h1 : q < n
  · have hnd : ¬ inBlock (fsmDVecOff n B 0) (n + 1) q := by dsimp only [fsmDVecOff]; omega
    have hnr : ¬ inBlock (fsmDOff n) B q := by dsimp only [fsmDOff]; omega
    rw [dite_eq_right hnd, ite_eq_right hnr, readBit_fsmInitState, dite_eq_left h1, dite_eq_left h1]
  · by_cases h2 : q < 2 * n
    · have hnd : ¬ inBlock (fsmDVecOff n B 0) (n + 1) q := by dsimp only [fsmDVecOff]; omega
      have hnr : ¬ inBlock (fsmDOff n) B q := by dsimp only [fsmDOff]; omega
      rw [dite_eq_right hnd, ite_eq_right hnr, readBit_fsmInitState,
        dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · by_cases h3 : q < 2 * n + B
      · have hnd : ¬ inBlock (fsmDVecOff n B 0) (n + 1) q := by dsimp only [fsmDVecOff]; omega
        have hr : inBlock (fsmDOff n) B q := ⟨by dsimp only [fsmDOff]; omega,
          by dsimp only [fsmDOff]; omega⟩
        rw [dite_eq_right hnd, ite_eq_left hr, readBit_fsmInitState,
          dite_eq_right h1, dite_eq_right h2, ite_eq_left h3]
        have h1' : ¬ fsmDOff n + (B - 1 - (q - fsmDOff n)) < n := by dsimp only [fsmDOff]; omega
        have h2' : ¬ fsmDOff n + (B - 1 - (q - fsmDOff n)) < 2 * n := by dsimp only [fsmDOff]; omega
        have h3' : fsmDOff n + (B - 1 - (q - fsmDOff n)) < 2 * n + B := by
          dsimp only [fsmDOff]; omega
        rw [dite_eq_right h1', dite_eq_right h2', ite_eq_left h3']
        congr 1; dsimp only [fsmDOff]; omega
      · by_cases hD : inBlock (fsmDVecOff n B 0) (n + 1) q
        · have hnr : ¬ inBlock (fsmDOff n) B q := by dsimp only [fsmDOff]; omega
          rw [dite_eq_left hD, ite_eq_right hnr, readBit_fsmInitState,
            dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
            dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, dite_eq_left hD, Bool.false_xor]
        · have hnr : ¬ inBlock (fsmDOff n) B q := by dsimp only [fsmDOff]; omega
          rw [dite_eq_right hD, ite_eq_right hnr, readBit_fsmInitState,
            dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
            dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, dite_eq_right hD]

/-- Exact state after `fsmLambdaExtLoop n B k` (`k < B`) starting from a state whose `x`, `y`,
and `λ^0` are populated and whose `λ^1, …, λ^{B-1}` start at `false`. -/
private theorem readBit_classicalRun_fsmLambdaExtLoop {n B : ℕ} (x y : Fin n → Bool)
    (s₀ : Fin (fsmTotalQubits n B) → Bool)
    (hlam0 : ∀ j : Fin n, readBit s₀ (fsmLamOff n B 0 + j.1) = matchVec x y 0 j)
    (hlamRest : ∀ i, 1 ≤ i → i < B → ∀ j < n, readBit s₀ (fsmLamOff n B i + j) = false) :
    ∀ k < B, ∀ q : ℕ,
      readBit (classicalRun (fsmLambdaExtLoop n B k).flatten s₀) q =
        if h : ∃ i ≤ k, inBlock (fsmLamOff n B i) n q then
          matchVec x y (Classical.choose h) ⟨q - fsmLamOff n B (Classical.choose h), by
            have := (Classical.choose_spec h).2; omega⟩
        else readBit s₀ q := by
  intro k
  induction k with
  | zero =>
    intro h0 q
    simp only [fsmLambdaExtLoop, List.flatten_nil, classicalRun_nil]
    by_cases h : ∃ i ≤ 0, inBlock (fsmLamOff n B i) n q
    · rw [dite_eq_left h]
      have hi : Classical.choose h = 0 := Nat.le_zero.mp (Classical.choose_spec h).1
      have hq : inBlock (fsmLamOff n B 0) n q := hi ▸ (Classical.choose_spec h).2
      have hval := hlam0 ⟨q - fsmLamOff n B 0, by omega⟩
      rw [show fsmLamOff n B 0 + (q - fsmLamOff n B 0) = q by omega] at hval
      rw [hval]
      exact matchVec_congr_idx x y hi.symm (by dsimp only; rw [hi])
    · rw [dite_eq_right h]
  | succ k ih =>
    intro hkB q
    have hkprev : k < B := by omega
    have hm1 := add_one_mul_le_of_lt (i := k) (k := B) (m := n) hkprev
    have hm2 := add_one_mul_le_of_lt (i := k + 1) (k := B) (m := n) hkB
    have hio : BlocksDisjoint (fsmLamOff n B k) n (fsmLamOff n B (k + 1)) n :=
      Or.inl (by dsimp only [fsmLamOff]; rw [Nat.add_mul, Nat.one_mul]; omega)
    simp only [fsmLambdaExtLoop, List.flatten_append, classicalRun_append]
    rw [readBit_classicalRun_extCircuit (Nat.two_pow_pos k)
      (by dsimp only [fsmLamOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by dsimp only [fsmLamOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega) hio]
    by_cases hq1 : inBlock (fsmLamOff n B (k + 1)) n q
    · have hex : ∃ i ≤ k + 1, inBlock (fsmLamOff n B i) n q := ⟨k + 1, le_rfl, hq1⟩
      have hchoose : Classical.choose hex = k + 1 :=
        fsmLamOff_inj (Classical.choose_spec hex).2 hq1
      have hnotPrev : ¬ ∃ i ≤ k, inBlock (fsmLamOff n B i) n q := by
        rintro ⟨i, hik, hiq⟩
        have := fsmLamOff_inj hiq hq1; omega
      rw [ite_eq_left hq1, dite_eq_left hex, ih hkprev q, dite_eq_right hnotPrev]
      have hz := hlamRest (k + 1) (by omega) hkB (q - fsmLamOff n B (k + 1)) (by omega)
      rw [show fsmLamOff n B (k + 1) + (q - fsmLamOff n B (k + 1)) = q by omega] at hz
      rw [hz, Bool.false_xor]
      let j := q - fsmLamOff n B (k + 1)
      have hjn : j < n := by omega
      have htarget : matchVec x y (Classical.choose hex)
          ⟨q - fsmLamOff n B (Classical.choose hex), by
            have := (Classical.choose_spec hex).2; omega⟩ =
          matchVec x y (k + 1) ⟨j, hjn⟩ :=
        matchVec_congr_idx x y hchoose (by simp [hchoose, j])
      rw [htarget, matchVec_succ]
      by_cases hstep : j + 2 ^ k < n
      · rw [ite_eq_left hstep, dite_eq_left hstep]
        have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hex1 : ∃ i ≤ k, inBlock (fsmLamOff n B i) n (fsmLamOff n B k + j) :=
          ⟨k, le_rfl, ⟨by omega, by omega⟩⟩
        have hex2 : ∃ i ≤ k, inBlock (fsmLamOff n B i) n (fsmLamOff n B k + j + 2 ^ k) :=
          ⟨k, le_rfl, ⟨by omega, by omega⟩⟩
        have hc1 : Classical.choose hex1 = k :=
          fsmLamOff_inj (Classical.choose_spec hex1).2 ⟨by omega, by omega⟩
        have hc2 : Classical.choose hex2 = k :=
          fsmLamOff_inj (Classical.choose_spec hex2).2 ⟨by omega, by omega⟩
        rw [ih hkprev (fsmLamOff n B k + j), dite_eq_left hex1,
          ih hkprev (fsmLamOff n B k + j + 2 ^ k), dite_eq_left hex2]
        congr 1
        · exact matchVec_congr_idx x y hc1 (by simp [hc1])
        · exact matchVec_congr_idx x y hc2 (by dsimp only; rw [hc2]; omega)
      · rw [ite_eq_right hstep, dite_eq_right hstep, Bool.and_false]
    · rw [ite_eq_right hq1, ih hkprev q]
      by_cases hexPrev : ∃ i ≤ k, inBlock (fsmLamOff n B i) n q
      · have hex : ∃ i ≤ k + 1, inBlock (fsmLamOff n B i) n q := by
          obtain ⟨i, hik, hiq⟩ := hexPrev; exact ⟨i, by omega, hiq⟩
        have heqc : Classical.choose hexPrev = Classical.choose hex :=
          fsmLamOff_inj (Classical.choose_spec hexPrev).2 (Classical.choose_spec hex).2
        rw [dite_eq_left hexPrev, dite_eq_left hex]
        exact matchVec_congr_idx x y heqc (by simp [heqc])
      · have hnot : ¬ ∃ i ≤ k + 1, inBlock (fsmLamOff n B i) n q := by
          rintro ⟨i, hik, hiq⟩
          rcases Nat.eq_or_lt_of_le hik with rfl | hlt
          · exact hq1 hiq
          · exact hexPrev ⟨i, by omega, hiq⟩
        rw [dite_eq_right hexPrev, dite_eq_right hnot]

/-- Exact state after `fsmInitStage ++ fsmLambdaStage`: every `λ^i` (`i < B`) stores
`matchVec x y i`, `|d̄⟩` stores `d.testBit i`, `D^{-1}` stores `modeInit n mode`, and all other
working/output/ancilla registers remain `false`. -/
theorem readBit_classicalRun_fsmInitAndLambda {n B : ℕ} (hB : 0 < B) (mode : FSMMode)
    (x y : Fin n → Bool) (d q : ℕ) :
    readBit (classicalRun (fsmInitStage n B mode ++ fsmLambdaStage n B).flatten
      (fsmInitState n B x y d)) q =
      if h1 : q < n then x ⟨q, h1⟩
      else if h2 : q < 2 * n then y ⟨q - n, by omega⟩
      else if q < 2 * n + B then d.testBit (q - 2 * n)
      else if hL : ∃ i < B, inBlock (fsmLamOff n B i) n q then
        matchVec x y (Classical.choose hL) ⟨q - fsmLamOff n B (Classical.choose hL), by
          have := (Classical.choose_spec hL).2; omega⟩
      else if hD : inBlock (fsmDVecOff n B 0) (n + 1) q then
        modeInit n mode ⟨q - fsmDVecOff n B 0, by omega⟩
      else false := by
  have hBne : B ≠ 0 := by omega
  have h0 : n ≤ B * n := by
    have := add_one_mul_le_of_lt (i := 0) (k := B) (m := n) hB; simpa using this
  let sInit := classicalRun (fsmInitStage n B mode).flatten (fsmInitState n B x y d)
  let sM := classicalRun (matchCircuit fsmXOff (fsmYOff n) (fsmLamOff n B 0) n).flatten sInit
  have hsM : ∀ p, readBit sM p =
      if h0p : inBlock (fsmLamOff n B 0) n p then
        matchVec x y 0 ⟨p - fsmLamOff n B 0, by omega⟩
      else readBit sInit p := by
    intro p
    rw [readBit_classicalRun_matchCircuit
      (by dsimp only [fsmXOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by dsimp only [fsmYOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by dsimp only [fsmLamOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (Or.inl (by dsimp only [fsmXOff, fsmYOff]; omega))
      (Or.inl (by dsimp only [fsmXOff, fsmLamOff]; omega))
      (Or.inl (by dsimp only [fsmYOff, fsmLamOff]; omega))]
    by_cases hp : inBlock (fsmLamOff n B 0) n p
    · rw [ite_eq_left hp, dite_eq_left hp]
      have hnp1 : ¬ p < n := by dsimp only [fsmLamOff] at hp; omega
      have hnp2 : ¬ p < 2 * n := by dsimp only [fsmLamOff] at hp; omega
      have hnp3 : ¬ p < 2 * n + B := by dsimp only [fsmLamOff] at hp; omega
      have hnpD : ¬ inBlock (fsmDVecOff n B 0) (n + 1) p := by
        dsimp only [fsmLamOff, fsmDVecOff] at hp ⊢; omega
      have hxlt : p - fsmLamOff n B 0 < n := by omega
      rw [readBit_classicalRun_fsmInitStage, dite_eq_right hnp1, dite_eq_right hnp2,
        ite_eq_right hnp3, dite_eq_right hnpD, Bool.false_xor]
      rw [readBit_classicalRun_fsmInitStage,
        dite_eq_left (by dsimp only [fsmXOff]; omega),
        readBit_classicalRun_fsmInitStage,
        dite_eq_right (by dsimp only [fsmYOff]; omega),
        dite_eq_left (by dsimp only [fsmYOff]; omega)]
      simp only [matchVec_zero, fsmXOff, fsmYOff, Nat.zero_add, Nat.add_sub_cancel_left]
    · rw [ite_eq_right hp, dite_eq_right hp]
  have hlam0 : ∀ j : Fin n, readBit sM (fsmLamOff n B 0 + j.1) = matchVec x y 0 j := by
    intro j
    rw [hsM, dite_eq_left ⟨by omega, by omega⟩]
    simp
  have hlamRest : ∀ i, 1 ≤ i → i < B → ∀ j < n, readBit sM (fsmLamOff n B i + j) = false := by
    intro i hi1 hiB j hjn
    have hmul : n ≤ i * n := by
      have := add_one_mul_le_of_lt (i := 0) (k := i) (m := n) (by omega); simpa using this
    have hmulB := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hiB
    have hn0 : ¬ inBlock (fsmLamOff n B 0) n (fsmLamOff n B i + j) := by
      dsimp only [fsmLamOff]; omega
    rw [hsM, dite_eq_right hn0, readBit_classicalRun_fsmInitStage,
      dite_eq_right (by dsimp only [fsmLamOff]; omega),
      dite_eq_right (by dsimp only [fsmLamOff]; omega),
      ite_eq_right (by dsimp only [fsmLamOff]; omega),
      dite_eq_right (by dsimp only [fsmLamOff, fsmDVecOff]; omega)]
  simp only [List.flatten_append, classicalRun_append, fsmLambdaStage, hBne, ↓reduceIte]
  change readBit (classicalRun (fsmLambdaExtLoop n B (B - 1)).flatten sM) q = _
  rw [readBit_classicalRun_fsmLambdaExtLoop x y sM hlam0 hlamRest (B - 1) (by omega) q]
  by_cases hL : ∃ i < B, inBlock (fsmLamOff n B i) n q
  · have hL' : ∃ i ≤ B - 1, inBlock (fsmLamOff n B i) n q := by
      obtain ⟨i, hiB, hiq⟩ := hL; exact ⟨i, by omega, hiq⟩
    have hi_le := (Classical.choose_spec hL).1
    have hq_in := (Classical.choose_spec hL).2
    have hq1 : ¬ q < n := by dsimp only [fsmLamOff] at hq_in; omega
    have hq2 : ¬ q < 2 * n := by dsimp only [fsmLamOff] at hq_in; omega
    have hq3 : ¬ q < 2 * n + B := by dsimp only [fsmLamOff] at hq_in; omega
    have heqc : Classical.choose hL' = Classical.choose hL :=
      fsmLamOff_inj (Classical.choose_spec hL').2 (Classical.choose_spec hL).2
    rw [dite_eq_left hL', dite_eq_right hq1, dite_eq_right hq2, ite_eq_right hq3, dite_eq_left hL]
    exact matchVec_congr_idx x y heqc (by simp [heqc])
  · have hnotL' : ¬ ∃ i ≤ B - 1, inBlock (fsmLamOff n B i) n q := by
      rintro ⟨i, hi, hiq⟩; exact hL ⟨i, by omega, hiq⟩
    have hn0 : ¬ inBlock (fsmLamOff n B 0) n q := fun h => hL ⟨0, hB, h⟩
    rw [dite_eq_right hnotL', hsM, dite_eq_right hn0, readBit_classicalRun_fsmInitStage]
    by_cases h1 : q < n
    · rw [dite_eq_left h1, dite_eq_left h1]
    · by_cases h2 : q < 2 * n
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
      · by_cases h3 : q < 2 * n + B
        · rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left h3,
            dite_eq_right h1, dite_eq_right h2, ite_eq_left h3]
        · rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
            dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, dite_eq_right hL]

/-- Single-step invariant of `fsmDStepCircuit n B i`: populates `D^i` with `fsmStep x y d i D^{i-1}`
and leaves every other register (including `x`, `y`, `d̄`, all `λ^j`, `D^{-1}..D^{i-1}`, `r`, and
both ancilla banks) completely unchanged. -/
private theorem readBit_classicalRun_fsmDStepCircuit {n B i : ℕ} (hi : i < B)
    (x y : Fin n → Bool) (d : ℕ) (Dprev : Fin (n + 1) → Bool)
    (s : Fin (fsmTotalQubits n B) → Bool)
    (hd : readBit s (fsmDOff n + i) = d.testBit i)
    (hlam : ∀ t : Fin n, readBit s (fsmLamOff n B i + t.1) = matchVec x y i t)
    (hDprev : ∀ t : Fin (n + 1), readBit s (fsmDVecOff n B i + t.1) = Dprev t)
    (hDnextZ : ∀ t < n + 1, readBit s (fsmDVecOff n B (i + 1) + t) = false)
    (hAnc1Z : ∀ t < n + 1, readBit s (fsmAnc1Off n B + t) = false)
    (hAnc2Z : ∀ t < n + 1, readBit s (fsmAnc2Off n B + t) = false) (q : ℕ) :
    readBit (classicalRun (fsmDStepCircuit n B i).flatten s) q =
      if h : inBlock (fsmDVecOff n B (i + 1)) (n + 1) q then
        fsmStep x y d i Dprev ⟨q - fsmDVecOff n B (i + 1), by omega⟩
      else readBit s q := by
  have hli := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hi
  have hdi := add_one_mul_le_of_lt (i := i) (k := B + 1) (m := n + 1) (by omega)
  have hdi1 := add_one_mul_le_of_lt (i := i + 1) (k := B + 1) (m := n + 1) (by omega)
  have hsepD : fsmDVecOff n B i + (n + 1) ≤ fsmDVecOff n B (i + 1) := by
    dsimp only [fsmDVecOff]; rw [Nat.add_mul, Nat.one_mul]; omega
  let c1 := ctrlAndCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmLamOff n B i)
    (fsmDVecOff n B (i + 1)) (fsmAnc1Off n B) (fsmAnc2Off n B) n
  let c2 := ctrlRotCircuit (fsmDOff n + i) (fsmDVecOff n B (i + 1)) (n + 1) (2 ^ i)
    (fsmAnc1Off n B)
  let c3 := crcCircuit (fsmDOff n + i) (fsmDVecOff n B i) (fsmDVecOff n B (i + 1))
    (fsmAnc1Off n B) (n + 1)
  let s₁ := classicalRun c1.flatten s
  have hs₁ : ∀ p, readBit s₁ p =
      if h : inBlock (fsmDVecOff n B (i + 1)) (n + 1) p then
        (d.testBit i && Dprev ⟨p - fsmDVecOff n B (i + 1), by omega⟩ &&
          matchVecPad x y i ⟨p - fsmDVecOff n B (i + 1), by omega⟩)
      else readBit s p := by
    intro p
    have hrun1 : readBit s₁ p =
        if inBlock (fsmDVecOff n B (i + 1)) n p then
          (readBit s p ^^ (readBit s (fsmDOff n + i) &&
            readBit s (fsmDVecOff n B i + (p - fsmDVecOff n B (i + 1))) &&
            readBit s (fsmLamOff n B i + (p - fsmDVecOff n B (i + 1)))))
        else readBit s p := by
      refine readBit_classicalRun_ctrlAndCircuit
        (by simp only [fsmDOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
        (by simp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
        (by simp only [fsmLamOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
        (by simp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
        (by simp only [fsmAnc1Off, fsmTotalQubits, fsmAnc2Off]; omega)
        (by simp only [fsmAnc2Off, fsmTotalQubits]; omega)
        (by simp only [fsmDOff, fsmDVecOff]; omega)
        (by simp only [fsmDOff, fsmAnc1Off, fsmRWire]; omega)
        (Or.inr (by simp only [fsmLamOff, fsmDVecOff]; omega))
        (Or.inl (by simp only [fsmDVecOff, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega))
        (Or.inl (by simp only [fsmLamOff, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega))
        (Or.inl (by simp only [fsmAnc1Off, fsmAnc2Off]; omega))
        (Or.inr (by simp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega))
        (Or.inr (by simp only [fsmDVecOff, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega))
        (Or.inl (by simp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega))
        (Or.inl (by simp only [fsmLamOff, fsmAnc1Off, fsmRWire]; omega))
        (Or.inl (by omega))
        (Or.inl (by simp only [fsmLamOff, fsmDVecOff]; omega))
        s (fun t ht => hAnc1Z t (by omega)) (fun t ht => hAnc2Z t (by omega)) p
    rw [hrun1]
    by_cases hp : inBlock (fsmDVecOff n B (i + 1)) (n + 1) p
    · rw [dite_eq_left hp]
      have hz := hDnextZ (p - fsmDVecOff n B (i + 1)) (by omega)
      rw [show fsmDVecOff n B (i + 1) + (p - fsmDVecOff n B (i + 1)) = p by omega] at hz
      by_cases hpn : inBlock (fsmDVecOff n B (i + 1)) n p
      · rw [ite_eq_left hpn, hz, Bool.false_xor, hd]
        have hlt : p - fsmDVecOff n B (i + 1) < n := by omega
        rw [hDprev ⟨p - fsmDVecOff n B (i + 1), by omega⟩,
          hlam ⟨p - fsmDVecOff n B (i + 1), hlt⟩, matchVecPad_of_lt x y i hlt]
      · rw [ite_eq_right hpn, hz]
        have heq : (⟨p - fsmDVecOff n B (i + 1), by omega⟩ : Fin (n + 1)) =
            ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, matchVecPad_last, Bool.and_false]
    · have hpn : ¬ inBlock (fsmDVecOff n B (i + 1)) n p := by omega
      rw [ite_eq_right hpn, dite_eq_right hp]
  let s₂ := classicalRun c2.flatten s₁
  have hs₂ : ∀ p, readBit s₂ p =
      if h : inBlock (fsmDVecOff n B (i + 1)) (n + 1) p then
        if d.testBit i then
          cyclicShift (fun k => Dprev k && matchVecPad x y i k) (2 ^ i)
            ⟨p - fsmDVecOff n B (i + 1), by omega⟩
        else false
      else readBit s p := by
    intro p
    have hanc1' : ∀ t < (n + 1) / 2, readBit s₁ (fsmAnc1Off n B + t) = false := fun t ht => by
      rw [hs₁, dite_eq_right (by
        dsimp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega)]
      exact hAnc1Z t (by omega)
    have hrun2 : readBit s₂ p =
        if inBlock (fsmDVecOff n B (i + 1)) (n + 1) p then
          if readBit s₁ (fsmDOff n + i) then
            readBit s₁ (fsmDVecOff n B (i + 1) +
              (p - fsmDVecOff n B (i + 1) + (n + 1) - 2 ^ i % (n + 1)) % (n + 1))
          else readBit s₁ p
        else readBit s₁ p := by
      refine readBit_classicalRun_ctrlRotCircuit
        (by simp only [fsmDOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
        (by simp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
        (by simp only [fsmDOff, fsmDVecOff]; omega)
        (by simp only [fsmDOff, fsmAnc1Off, fsmRWire]; omega)
        (Or.inl (by simp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega))
        (by simp only [fsmAnc1Off, fsmTotalQubits, fsmAnc2Off]; omega)
        s₁ hanc1' p
    rw [hrun2]
    by_cases hp : inBlock (fsmDVecOff n B (i + 1)) (n + 1) p
    · rw [ite_eq_left hp, dite_eq_left hp, hs₁ (fsmDOff n + i),
        dite_eq_right (by dsimp only [fsmDOff, fsmDVecOff]; omega), hd]
      cases hdb : d.testBit i
      · simp only [Bool.false_eq_true, ↓reduceIte, hs₁ p, dite_eq_left hp, hdb, Bool.false_and]
      · simp only [↓reduceIte]
        have hidx : (p - fsmDVecOff n B (i + 1) + (n + 1) - 2 ^ i % (n + 1)) % (n + 1) < n + 1 :=
          Nat.mod_lt _ (Nat.zero_lt_succ n)
        rw [hs₁, dite_eq_left ⟨by omega, by omega⟩, cyclicShift_apply, hdb]
        simp only [Bool.true_and, Nat.add_sub_cancel_left]
    · rw [ite_eq_right hp, dite_eq_right hp, hs₁, dite_eq_right hp]
  simp only [fsmDStepCircuit, List.flatten_append, classicalRun_append]
  change readBit (classicalRun c3.flatten s₂) q = _
  have hanc2' : ∀ t < n + 1, readBit s₂ (fsmAnc1Off n B + t) = false := fun t ht => by
    rw [hs₂, dite_eq_right (by dsimp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega)]
    exact hAnc1Z t ht
  have hrun3 : readBit (classicalRun c3.flatten s₂) q =
      if inBlock (fsmDVecOff n B (i + 1)) (n + 1) q then
        (readBit s₂ q ^^ (!readBit s₂ (fsmDOff n + i) &&
          readBit s₂ (fsmDVecOff n B i + (q - fsmDVecOff n B (i + 1)))))
      else readBit s₂ q := by
    refine readBit_classicalRun_crcCircuit
      (by simp only [fsmDOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by simp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by simp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)
      (by simp only [fsmAnc1Off, fsmTotalQubits, fsmAnc2Off]; omega)
      (by simp only [fsmDOff, fsmDVecOff]; omega)
      (by simp only [fsmDOff, fsmDVecOff]; omega)
      (by simp only [fsmDOff, fsmAnc1Off, fsmRWire]; omega)
      (Or.inr (by simp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega))
      (Or.inr (by simp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega))
      (Or.inl (by omega))
      s₂ hanc2' q
  rw [hrun3]
  by_cases hq : inBlock (fsmDVecOff n B (i + 1)) (n + 1) q
  · rw [ite_eq_left hq, dite_eq_left hq, hs₂ q, dite_eq_left hq,
      hs₂ (fsmDOff n + i), dite_eq_right (by dsimp only [fsmDOff, fsmDVecOff]; omega), hd,
      hs₂ (fsmDVecOff n B i + (q - fsmDVecOff n B (i + 1))), dite_eq_right (by omega),
      hDprev ⟨q - fsmDVecOff n B (i + 1), by omega⟩]
    cases hdb : d.testBit i
    · rw [fsmStep_of_testBit_false x y hdb]; simp
    · rw [fsmStep_of_testBit_true x y hdb]; simp
  · rw [ite_eq_right hq, dite_eq_right hq, hs₂ q, dite_eq_right hq]

/-- Loop invariant for `fsmDLoop n B k` (`k ≤ B`): populates `D^0, …, D^{k-1}` with
`fsmIter x y d (modeInit n mode) j` (`j ≤ k`) and leaves every other register unchanged. -/
private theorem readBit_classicalRun_fsmDLoop {n B : ℕ} (hB : 0 < B) (mode : FSMMode)
    (x y : Fin n → Bool) (d : ℕ) :
    let sStart := classicalRun (fsmInitStage n B mode ++ fsmLambdaStage n B).flatten
      (fsmInitState n B x y d)
    ∀ k ≤ B, ∀ q : ℕ,
      readBit (classicalRun (fsmDLoop n B k).flatten sStart) q =
        if h : ∃ j ≤ k, inBlock (fsmDVecOff n B j) (n + 1) q then
          fsmIter x y d (modeInit n mode) (Classical.choose h)
            ⟨q - fsmDVecOff n B (Classical.choose h), by
              have := (Classical.choose_spec h).2; omega⟩
        else readBit sStart q := by
  intro sStart k
  induction k with
  | zero =>
    intro _ q
    simp only [fsmDLoop, List.flatten_nil, classicalRun_nil]
    by_cases h : ∃ j ≤ 0, inBlock (fsmDVecOff n B j) (n + 1) q
    · rw [dite_eq_left h]
      have hj : Classical.choose h = 0 := Nat.le_zero.mp (Classical.choose_spec h).1
      have hq : inBlock (fsmDVecOff n B 0) (n + 1) q := hj ▸ (Classical.choose_spec h).2
      have hnotL : ¬ ∃ i < B, inBlock (fsmLamOff n B i) n q := by
        rintro ⟨i, hiB, hiq⟩
        have := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hiB
        dsimp only [fsmLamOff, fsmDVecOff] at hq hiq; omega
      rw [readBit_classicalRun_fsmInitAndLambda hB,
        dite_eq_right (by dsimp only [fsmDVecOff] at hq; omega),
        dite_eq_right (by dsimp only [fsmDVecOff] at hq; omega),
        ite_eq_right (by dsimp only [fsmDVecOff] at hq; omega),
        dite_eq_right hnotL, dite_eq_left hq]
      simp only [hj, fsmIter_zero]
    · rw [dite_eq_right h]
  | succ k ih =>
    intro hkB q
    have hklt : k < B := by omega
    simp only [fsmDLoop, List.flatten_append, classicalRun_append]
    let sK := classicalRun (fsmDLoop n B k).flatten sStart
    have hnotD : ∀ p, (∀ j ≤ k, ¬ inBlock (fsmDVecOff n B j) (n + 1) p) →
        readBit sK p = readBit sStart p := fun p hp => by
      rw [ih (by omega) p, dite_eq_right (by rintro ⟨j, hjk, hjq⟩; exact hp j hjk hjq)]
    have hd : readBit sK (fsmDOff n + k) = d.testBit k := by
      rw [hnotD _ (fun j _ => by dsimp only [fsmDOff, fsmDVecOff]; omega),
        readBit_classicalRun_fsmInitAndLambda hB,
        dite_eq_right (by dsimp only [fsmDOff]; omega),
        dite_eq_right (by dsimp only [fsmDOff]; omega),
        ite_eq_left (by dsimp only [fsmDOff]; omega)]
      simp [fsmDOff]
    have hlam : ∀ t : Fin n, readBit sK (fsmLamOff n B k + t.1) = matchVec x y k t := by
      intro t
      have hmk := add_one_mul_le_of_lt (i := k) (k := B) (m := n) hklt
      rw [hnotD _ (fun j _ => by dsimp only [fsmLamOff, fsmDVecOff]; omega),
        readBit_classicalRun_fsmInitAndLambda hB,
        dite_eq_right (by dsimp only [fsmLamOff]; omega),
        dite_eq_right (by dsimp only [fsmLamOff]; omega),
        ite_eq_right (by dsimp only [fsmLamOff]; omega)]
      have hexL : ∃ i < B, inBlock (fsmLamOff n B i) n (fsmLamOff n B k + t.1) :=
        ⟨k, hklt, ⟨by omega, by omega⟩⟩
      rw [dite_eq_left hexL]
      have hc : Classical.choose hexL = k :=
        fsmLamOff_inj (Classical.choose_spec hexL).2 ⟨by omega, by omega⟩
      exact matchVec_congr_idx x y hc (by simp [hc])
    have hDprev : ∀ t : Fin (n + 1),
        readBit sK (fsmDVecOff n B k + t.1) = fsmIter x y d (modeInit n mode) k t := by
      intro t
      have hexD : ∃ j ≤ k, inBlock (fsmDVecOff n B j) (n + 1) (fsmDVecOff n B k + t.1) :=
        ⟨k, le_rfl, ⟨by omega, by omega⟩⟩
      rw [ih (by omega), dite_eq_left hexD]
      have hc : Classical.choose hexD = k :=
        fsmDVecOff_inj (Classical.choose_spec hexD).2 ⟨by omega, by omega⟩
      exact fsmIter_congr_idx x y d (modeInit n mode) hc (by simp [hc])
    have hDnextZ : ∀ t < n + 1, readBit sK (fsmDVecOff n B (k + 1) + t) = false := by
      intro t ht
      rw [hnotD _ (fun j hj => by
        have := add_one_mul_le_of_lt (i := j) (k := k + 1) (m := n + 1) (by omega)
        dsimp only [fsmDVecOff]; omega)]
      have hnotL : ¬ ∃ i < B, inBlock (fsmLamOff n B i) n (fsmDVecOff n B (k + 1) + t) := by
        rintro ⟨i, hiB, hiq⟩
        have := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hiB
        dsimp only [fsmLamOff, fsmDVecOff] at hiq; omega
      have hnot0 : ¬ inBlock (fsmDVecOff n B 0) (n + 1) (fsmDVecOff n B (k + 1) + t) := by
        have := add_one_mul_le_of_lt (i := 0) (k := k + 1) (m := n + 1) (by omega)
        dsimp only [fsmDVecOff]; omega
      rw [readBit_classicalRun_fsmInitAndLambda hB,
        dite_eq_right (by dsimp only [fsmDVecOff]; omega),
        dite_eq_right (by dsimp only [fsmDVecOff]; omega),
        ite_eq_right (by dsimp only [fsmDVecOff]; omega),
        dite_eq_right hnotL, dite_eq_right hnot0]
    have hAnc1Z : ∀ t < n + 1, readBit sK (fsmAnc1Off n B + t) = false := by
      intro t ht
      rw [hnotD _ (fun j hj => by
        have := add_one_mul_le_of_lt (i := j) (k := B + 1) (m := n + 1) (by omega)
        dsimp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega)]
      have hnotL : ¬ ∃ i < B, inBlock (fsmLamOff n B i) n (fsmAnc1Off n B + t) := by
        rintro ⟨i, hiB, hiq⟩
        have := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hiB
        dsimp only [fsmLamOff, fsmAnc1Off, fsmRWire] at hiq; omega
      have hnot0 : ¬ inBlock (fsmDVecOff n B 0) (n + 1) (fsmAnc1Off n B + t) := by
        have := add_one_mul_le_of_lt (i := 0) (k := B + 1) (m := n + 1) (by omega)
        dsimp only [fsmDVecOff, fsmAnc1Off, fsmRWire]; omega
      rw [readBit_classicalRun_fsmInitAndLambda hB,
        dite_eq_right (by dsimp only [fsmAnc1Off, fsmRWire]; omega),
        dite_eq_right (by dsimp only [fsmAnc1Off, fsmRWire]; omega),
        ite_eq_right (by dsimp only [fsmAnc1Off, fsmRWire]; omega),
        dite_eq_right hnotL, dite_eq_right hnot0]
    have hAnc2Z : ∀ t < n + 1, readBit sK (fsmAnc2Off n B + t) = false := by
      intro t ht
      rw [hnotD _ (fun j hj => by
        have := add_one_mul_le_of_lt (i := j) (k := B + 1) (m := n + 1) (by omega)
        dsimp only [fsmDVecOff, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega)]
      have hnotL : ¬ ∃ i < B, inBlock (fsmLamOff n B i) n (fsmAnc2Off n B + t) := by
        rintro ⟨i, hiB, hiq⟩
        have := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hiB
        dsimp only [fsmLamOff, fsmAnc2Off, fsmAnc1Off, fsmRWire] at hiq; omega
      have hnot0 : ¬ inBlock (fsmDVecOff n B 0) (n + 1) (fsmAnc2Off n B + t) := by
        have := add_one_mul_le_of_lt (i := 0) (k := B + 1) (m := n + 1) (by omega)
        dsimp only [fsmDVecOff, fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega
      rw [readBit_classicalRun_fsmInitAndLambda hB,
        dite_eq_right (by dsimp only [fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega),
        dite_eq_right (by dsimp only [fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega),
        ite_eq_right (by dsimp only [fsmAnc2Off, fsmAnc1Off, fsmRWire]; omega),
        dite_eq_right hnotL, dite_eq_right hnot0]
    change readBit (classicalRun (fsmDStepCircuit n B k).flatten sK) q = _
    rw [readBit_classicalRun_fsmDStepCircuit hklt x y d (fsmIter x y d (modeInit n mode) k)
      sK hd hlam hDprev hDnextZ hAnc1Z hAnc2Z q]
    by_cases hq1 : inBlock (fsmDVecOff n B (k + 1)) (n + 1) q
    · have hex : ∃ j ≤ k + 1, inBlock (fsmDVecOff n B j) (n + 1) q := ⟨k + 1, le_rfl, hq1⟩
      have hc : Classical.choose hex = k + 1 := fsmDVecOff_inj (Classical.choose_spec hex).2 hq1
      rw [dite_eq_left hq1, dite_eq_left hex]
      have hrew : fsmIter x y d (modeInit n mode) (Classical.choose hex)
          ⟨q - fsmDVecOff n B (Classical.choose hex), by
            have := (Classical.choose_spec hex).2; omega⟩ =
          fsmIter x y d (modeInit n mode) (k + 1) ⟨q - fsmDVecOff n B (k + 1), by omega⟩ :=
        fsmIter_congr_idx x y d (modeInit n mode) hc (by simp [hc])
      rw [hrew, fsmIter_succ]
    · rw [dite_eq_right hq1, ih (by omega) q]
      by_cases hexP : ∃ j ≤ k, inBlock (fsmDVecOff n B j) (n + 1) q
      · have hex : ∃ j ≤ k + 1, inBlock (fsmDVecOff n B j) (n + 1) q := by
          obtain ⟨j, hjk, hjq⟩ := hexP; exact ⟨j, by omega, hjq⟩
        have hc : Classical.choose hexP = Classical.choose hex :=
          fsmDVecOff_inj (Classical.choose_spec hexP).2 (Classical.choose_spec hex).2
        rw [dite_eq_left hexP, dite_eq_left hex]
        exact fsmIter_congr_idx x y d (modeInit n mode) hc (by simp [hc])
      · have hnot : ¬ ∃ j ≤ k + 1, inBlock (fsmDVecOff n B j) (n + 1) q := by
          rintro ⟨j, hjk, hjq⟩
          rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
          · exact hq1 hjq
          · exact hexP ⟨j, by omega, hjq⟩
        rw [dite_eq_right hexP, dite_eq_right hnot]

/-- **Output wire semantics of `fsmCircuit` (§4.7)**: the output qubit `fsmRWire n B` holds
`fsmAlg x y d B (modeInit n mode)`, and both ancilla banks are restored to `false`. -/
theorem readBit_classicalRun_fsmCircuit_output {n B : ℕ} (hB : 0 < B) (mode : FSMMode)
    (x y : Fin n → Bool) (d : ℕ) :
    readBit (classicalRun (fsmCircuit n B mode).flatten (fsmInitState n B x y d)) (fsmRWire n B) =
      fsmAlg x y d B (modeInit n mode) ∧
    (∀ t < n + 1,
      readBit (classicalRun (fsmCircuit n B mode).flatten (fsmInitState n B x y d))
        (fsmAnc1Off n B + t) = false) ∧
    (∀ t < n + 1,
      readBit (classicalRun (fsmCircuit n B mode).flatten (fsmInitState n B x y d))
        (fsmAnc2Off n B + t) = false) := by
  let sStart := classicalRun (fsmInitStage n B mode ++ fsmLambdaStage n B).flatten
    (fsmInitState n B x y d)
  let sLoop := classicalRun (fsmDLoop n B B).flatten sStart
  have hloop := readBit_classicalRun_fsmDLoop hB mode x y d B le_rfl
  have hdBN : fsmDVecOff n B B + (n + 1) ≤ fsmRWire n B := by
    have := add_one_mul_le_of_lt (i := B) (k := B + 1) (m := n + 1) (by omega)
    dsimp only [fsmDVecOff, fsmRWire]; omega
  have hnotD_above : ∀ p, fsmRWire n B ≤ p → ∀ j ≤ B, ¬ inBlock (fsmDVecOff n B j) (n + 1) p := by
    intro p hp j hj
    have := add_one_mul_le_of_lt (i := j) (k := B + 1) (m := n + 1) (by omega)
    dsimp only [fsmDVecOff, fsmRWire] at hp ⊢; omega
  have hzero_above : ∀ p, fsmRWire n B ≤ p → readBit sLoop p = false := by
    intro p hp
    have hnd : ¬ ∃ j ≤ B, inBlock (fsmDVecOff n B j) (n + 1) p := by
      rintro ⟨j, hj, hjp⟩; exact hnotD_above p hp j hj hjp
    have hnl : ¬ ∃ i < B, inBlock (fsmLamOff n B i) n p := by
      rintro ⟨i, hi, hip⟩
      have := add_one_mul_le_of_lt (i := i) (k := B) (m := n) hi
      dsimp only [fsmLamOff, fsmRWire] at hp hip; omega
    have hn0 : ¬ inBlock (fsmDVecOff n B 0) (n + 1) p := hnotD_above p hp 0 (Nat.zero_le B)
    rw [show sLoop = classicalRun (fsmDLoop n B B).flatten sStart from rfl, hloop p,
      dite_eq_right hnd, readBit_classicalRun_fsmInitAndLambda hB,
      dite_eq_right (by dsimp only [fsmRWire] at hp; omega),
      dite_eq_right (by dsimp only [fsmRWire] at hp; omega),
      ite_eq_right (by dsimp only [fsmRWire] at hp; omega),
      dite_eq_right hnl, dite_eq_right hn0]
  have hanc1Z : ∀ t < n + 1, readBit sLoop (fsmAnc1Off n B + t) = false :=
    fun t _ => hzero_above _ (by dsimp only [fsmAnc1Off]; omega)
  have hflat : (fsmCircuit n B mode).flatten =
      (fsmInitStage n B mode ++ fsmLambdaStage n B).flatten ++
      (fsmDLoop n B B).flatten ++
      (disjCircuit (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)).flatten := by
    simp [fsmCircuit, List.flatten_append, List.append_assoc]
  have hdisjStep : ∀ p,
      readBit (classicalRun (fsmCircuit n B mode).flatten (fsmInitState n B x y d)) p =
        if p = fsmRWire n B then
          (readBit sLoop (fsmRWire n B) ^^
            (List.range (n + 1)).any fun t => readBit sLoop (fsmDVecOff n B B + t))
        else readBit sLoop p := by
    intro p
    rw [hflat, classicalRun_append, classicalRun_append]
    refine readBit_classicalRun_disjCircuit
      (by simp only [fsmDVecOff, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire] at hdBN ⊢; omega)
      (by simp only [fsmRWire, fsmTotalQubits, fsmAnc2Off, fsmAnc1Off]; omega)
      (by simp only [fsmAnc1Off, fsmTotalQubits, fsmAnc2Off]; omega)
      (by omega)
      (by simp only [fsmAnc1Off]; omega)
      (Or.inl (by simp only [fsmAnc1Off]; omega)) sLoop hanc1Z p
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hdisjStep, ite_eq_left rfl, hzero_above _ le_rfl, Bool.false_xor]
    rw [Bool.eq_iff_iff, List.any_eq_true, fsmAlg_eq_true_iff]
    constructor
    · rintro ⟨t, ht, hbit⟩
      have ht' := List.mem_range.mp ht
      have hex : ∃ j ≤ B, inBlock (fsmDVecOff n B j) (n + 1) (fsmDVecOff n B B + t) :=
        ⟨B, le_rfl, ⟨by omega, by omega⟩⟩
      rw [show sLoop = classicalRun (fsmDLoop n B B).flatten sStart from rfl, hloop,
        dite_eq_left hex] at hbit
      have hc : Classical.choose hex = B :=
        fsmDVecOff_inj (Classical.choose_spec hex).2 ⟨by omega, by omega⟩
      refine ⟨⟨t, ht'⟩, ?_⟩
      rw [← hbit]
      exact fsmIter_congr_idx x y d (modeInit n mode) hc.symm (by simp [hc])
    · rintro ⟨t, hbit⟩
      refine ⟨t.1, List.mem_range.mpr t.2, ?_⟩
      have hex : ∃ j ≤ B, inBlock (fsmDVecOff n B j) (n + 1) (fsmDVecOff n B B + t.1) :=
        ⟨B, le_rfl, ⟨by omega, by omega⟩⟩
      rw [show sLoop = classicalRun (fsmDLoop n B B).flatten sStart from rfl, hloop,
        dite_eq_left hex]
      have hc : Classical.choose hex = B :=
        fsmDVecOff_inj (Classical.choose_spec hex).2 ⟨by omega, by omega⟩
      rw [← hbit]
      exact fsmIter_congr_idx x y d (modeInit n mode) hc (by simp [hc])
  · rw [hdisjStep, ite_eq_right (by dsimp only [fsmAnc1Off]; omega)]
    exact hzero_above _ (by dsimp only [fsmAnc1Off]; omega)
  · rw [hdisjStep, ite_eq_right (by dsimp only [fsmAnc2Off, fsmAnc1Off]; omega)]
    exact hzero_above _ (by dsimp only [fsmAnc2Off, fsmAnc1Off]; omega)

/-- **Unitary action of the binary quantum FSM circuit (§4.7)**:
`Circuit.run (toQuantumCircuit _ (fsmCircuit n B mode)) (fsmInitState n B x y d)` produces a
computational basis state `|z⟩` whose output qubit `fsmRFin n B` equals
`fsmAlg x y d B (modeInit n mode)`. -/
theorem fsmCircuit_run_ket {n B : ℕ} (hB : 0 < B) (mode : FSMMode) (x y : Fin n → Bool) (d : ℕ) :
    let z := classicalRun (fsmCircuit n B mode).flatten (fsmInitState n B x y d)
    Circuit.run (toQuantumCircuit (fsmTotalQubits n B) (fsmCircuit n B mode))
      (fsmInitState n B x y d) = ket z ∧
    z (fsmRFin n B) = fsmAlg x y d B (modeInit n mode) := by
  refine ⟨eval_toQuantumCircuit_ket (fsmCircuit_isClassicalLayered n B mode) _, ?_⟩
  have h := (readBit_classicalRun_fsmCircuit_output hB mode x y d).1
  rw [← fsmRFin_val n B, readBit_of_lt _ (fsmRFin n B).2] at h
  exact h

/-- **Exact measurement probability for binary Fixed Prefix Matching (FPM, §1, §4.7, Obs. 2)**:
measuring the output qubit `fsmRFin n B` yields `1` with probability `1` if `FPM x y d` holds and
probability `0` otherwise. -/
theorem fsmCircuit_measureProb_fpm {n B d : ℕ} (hB : 0 < B) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (x y : Fin n → Bool) [Decidable (FPM x y d)] :
    measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits n B) (fsmCircuit n B .fpm))
        (fsmInitState n B x y d))
      (Finset.univ.filter fun z => z (fsmRFin n B) = true) =
      if FPM x y d then 1 else 0 := by
  obtain ⟨hrun, hout⟩ := fsmCircuit_run_ket hB .fpm x y d
  rw [hrun, measureProb_ket]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, modeInit, fsmAlg_fpm x y hdn hdB]

/-- **Exact measurement probability for binary Fixed Factor Matching (FFM, §1, §4.7, Obs. 2)**:
measuring the output qubit `fsmRFin n B` yields `1` with probability `1` if `FFM x y j d` holds
and probability `0` otherwise. -/
theorem fsmCircuit_measureProb_ffm {n B j d : ℕ} (hB : 0 < B) (hjn : j ≤ n) (hdn : d ≤ n)
    (hdB : d < 2 ^ B) (x y : Fin n → Bool) [Decidable (FFM x y j d)] :
    measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits n B) (fsmCircuit n B (.ffm j)))
        (fsmInitState n B x y d))
      (Finset.univ.filter fun z => z (fsmRFin n B) = true) =
      if FFM x y j d then 1 else 0 := by
  obtain ⟨hrun, hout⟩ := fsmCircuit_run_ket hB (.ffm j) x y d
  rw [hrun, measureProb_ket]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, modeInit,
    fsmAlg_ffm x y hjn hdn hdB]

/-- **Exact measurement probability for binary Shared Fixed Substring Checking
(SFSC, §1, §4.7, Obs. 2)**: measuring the output qubit `fsmRFin n B` yields `1` with probability
`1` if `SFSC x y d` holds and probability `0` otherwise. -/
theorem fsmCircuit_measureProb_sfsc {n B d : ℕ} (hB : 0 < B) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (x y : Fin n → Bool) [Decidable (SFSC x y d)] :
    measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits n B) (fsmCircuit n B .sfsc))
        (fsmInitState n B x y d))
      (Finset.univ.filter fun z => z (fsmRFin n B) = true) =
      if SFSC x y d then 1 else 0 := by
  obtain ⟨hrun, hout⟩ := fsmCircuit_run_ket hB .sfsc x y d
  rw [hrun, measureProb_ket]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, modeInit, fsmAlg_sfsc x y hdn hdB]

/-- **High-probability corollary (§2.1)**: in particular, when a length-`d` shared substring exists,
the circuit succeeds with probability `1 ≥ 9 / 10`. -/
theorem fsmCircuit_measureProb_sfsc_ge {n B d : ℕ} (hB : 0 < B) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (x y : Fin n → Bool) (h : SFSC x y d) :
    (9 : ℝ) / 10 ≤ measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits n B) (fsmCircuit n B .sfsc))
        (fsmInitState n B x y d))
      (Finset.univ.filter fun z => z (fsmRFin n B) = true) := by
  have : Decidable (SFSC x y d) := isTrue h
  rw [fsmCircuit_measureProb_sfsc hB hdn hdB x y, ite_eq_left h]
  norm_num

end BinarySemantics

section AsymptoticComplexity

/-- Canonical bit width `B(n) = ⌊log₂ n⌋ + 1` accommodating every `d ≤ n`. -/
abbrev fsmBitWidth (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Every `d ≤ n` satisfies `d < 2 ^ fsmBitWidth n`. -/
theorem lt_two_pow_fsmBitWidth {n d : ℕ} (hdn : d ≤ n) : d < 2 ^ fsmBitWidth n :=
  lt_of_le_of_lt hdn (Nat.lt_pow_succ_log_self (by decide) n)

/-- Auxiliary bound: `Nat.clog 2 (n + 2) ≤ Nat.log 2 n + 3` for all `n`. -/
theorem clog_add_two_le_log_add_three (n : ℕ) : Nat.clog 2 (n + 2) ≤ Nat.log 2 n + 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hpow : 2 ^ (Nat.log 2 n + 3) = 4 * 2 ^ (Nat.log 2 n + 1) := by
      rw [show Nat.log 2 n + 3 = (Nat.log 2 n + 1) + 2 by omega, pow_add]; ring
    omega

/-- Auxiliary real-logarithm upper bound: `(Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2` for
`n ≥ 1`. -/
theorem natLog_le_realLog_div {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1 := Real.log_le_log (by positivity) hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  exact h1

/-- Auxiliary lower bound: `1 ≤ Real.log n` for `n ≥ 3`. -/
theorem one_le_realLog_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : Real.exp 1 ≤ (n : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1

/-- **Sharper binary circuit depth bound**: the parallel depth of
`fsmCircuit n (fsmBitWidth n) mode` is `O((log n)²)` as `n → ∞`. -/
theorem fsmCircuit_depth_isBigO_log_sq (mode : FSMMode) :
    (fun n : ℕ => (layeredDepth (fsmCircuit n (fsmBitWidth n) mode) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 1 / Real.log 2
  have hc : 0 < c := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * c ^ 2 + 44 * c + 46, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_realLog_of_three_le hn
  have hL : (Nat.log 2 n : ℝ) ≤ c * Real.log (n : ℝ) := by
    simpa [c, div_eq_inv_mul] using natLog_le_realLog_div (by omega : 1 ≤ n)
  have hcl : Nat.clog 2 (n + 2) ≤ Nat.log 2 n + 3 := clog_add_two_le_log_add_three n
  have hcl1 : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 3 :=
    le_trans (Nat.clog_mono_right 2 (by omega)) hcl
  have hd_nat : layeredDepth (fsmCircuit n (fsmBitWidth n) mode) ≤
      6 * (Nat.log 2 n) ^ 2 + 44 * Nat.log 2 n + 46 := by
    have hd := fsmCircuit_depth_le n (fsmBitWidth n) mode
    dsimp only [fsmBitWidth] at hd ⊢
    have hmul : (Nat.log 2 n + 1) * (6 * Nat.clog 2 (n + 2) + 14) ≤
        (Nat.log 2 n + 1) * (6 * (Nat.log 2 n + 3) + 14) :=
      Nat.mul_le_mul_left _ (by omega)
    have hexp : (Nat.log 2 n + 1) * (6 * (Nat.log 2 n + 3) + 14) =
        6 * (Nat.log 2 n) ^ 2 + 38 * Nat.log 2 n + 32 := by ring
    omega
  have hd_real : (layeredDepth (fsmCircuit n (fsmBitWidth n) mode) : ℝ) ≤
      6 * (Nat.log 2 n : ℝ) ^ 2 + 44 * (Nat.log 2 n : ℝ) + 46 := by
    exact_mod_cast hd_nat
  have hsq : (Nat.log 2 n : ℝ) ^ 2 ≤ c ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    calc (Nat.log 2 n : ℝ) ^ 2 ≤ (c * Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
      _ = c ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
  have hlog_le_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    calc Real.log (n : ℝ) = Real.log (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.log (n : ℝ) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (Real.log (n : ℝ)) ^ 2 := (sq _).symm
  have hlin : (Nat.log 2 n : ℝ) ≤ c * (Real.log (n : ℝ)) ^ 2 :=
    le_trans hL (mul_le_mul_of_nonneg_left hlog_le_sq (le_of_lt hc))
  have hconst : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := le_trans h1 hlog_le_sq
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  calc (layeredDepth (fsmCircuit n (fsmBitWidth n) mode) : ℝ)
      ≤ 6 * (Nat.log 2 n : ℝ) ^ 2 + 44 * (Nat.log 2 n : ℝ) + 46 := hd_real
    _ ≤ 6 * (c ^ 2 * (Real.log (n : ℝ)) ^ 2) + 44 * (c * (Real.log (n : ℝ)) ^ 2) +
          46 * (Real.log (n : ℝ)) ^ 2 := by linarith
    _ = (6 * c ^ 2 + 44 * c + 46) * (Real.log (n : ℝ)) ^ 2 := by ring

/-- **Headline binary circuit depth bound (§1, §4.7)**: the parallel depth of
`fsmCircuit n (fsmBitWidth n) mode` is `O((log n)³)` (and in fact `O((log n)²)`). -/
theorem fsmCircuit_depth_isBigO_log_cube (mode : FSMMode) :
    (fun n : ℕ => (layeredDepth (fsmCircuit n (fsmBitWidth n) mode) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 3) := by
  refine (fsmCircuit_depth_isBigO_log_sq mode).trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_realLog_of_three_le hn
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = 1 * (Real.log (n : ℝ)) ^ 3 := by ring

/-- **Intrinsic ASAP DAG depth bound (§1, §4.7)**: the dependency-graph depth of the flattened
binary FSM circuit is `O((log n)³)` (and `O((log n)²)`). -/
theorem fsmCircuit_asapDepth_isBigO_log_cube (mode : FSMMode) :
    (fun n : ℕ => (asapDepth (fsmCircuit n (fsmBitWidth n) mode).flatten : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 3) := by
  refine Asymptotics.IsBigO.trans ?_ (fsmCircuit_depth_isBigO_log_cube mode)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hvalid : IsValidLayered (fsmTotalQubits n (fsmBitWidth n))
      (fsmCircuit n (fsmBitWidth n) mode) := fun L hL =>
    let ⟨hcls, hpw⟩ := fsmCircuit_isClassicalLayered n (fsmBitWidth n) mode L hL
    ⟨fun g hg => (hcls g hg).2, hpw⟩
  exact_mod_cast asapDepth_flatten_le_depth hvalid

/-- **Qubit complexity (§4.7)**: the total qubit count `fsmTotalQubits n (fsmBitWidth n)` is
`O(n log n)`. -/
theorem fsmTotalQubits_isBigO :
    (fun n : ℕ => (fsmTotalQubits n (fsmBitWidth n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 1 / Real.log 2
  have hc : 0 < c := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * c + 12, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_realLog_of_three_le hn
  have hL : (Nat.log 2 n : ℝ) ≤ c * Real.log (n : ℝ) := by
    simpa [c, div_eq_inv_mul] using natLog_le_realLog_div (by omega : 1 ≤ n)
  have htot : fsmTotalQubits n (fsmBitWidth n) =
      2 * n * Nat.log 2 n + 7 * n + 2 * Nat.log 2 n + 6 := by
    simp only [fsmTotalQubits, fsmAnc2Off, fsmAnc1Off, fsmRWire, fsmBitWidth]
    ring
  have htot_real : (fsmTotalQubits n (fsmBitWidth n) : ℝ) =
      2 * (n : ℝ) * (Nat.log 2 n : ℝ) + 7 * (n : ℝ) + 2 * (Nat.log 2 n : ℝ) + 6 := by
    exact_mod_cast htot
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_le_n : (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    have : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
    have : Nat.log 2 n ≤ n := le_trans (le_of_lt this) (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast this
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1n : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left h1 hn_pos
  have h2nL : (n : ℝ) * (Nat.log 2 n : ℝ) ≤ c * ((n : ℝ) * Real.log (n : ℝ)) := by
    calc (n : ℝ) * (Nat.log 2 n : ℝ) ≤ (n : ℝ) * (c * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL hn_pos
      _ = c * ((n : ℝ) * Real.log (n : ℝ)) := by ring
  have h6 : (6 : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), htot_real]
  calc 2 * (n : ℝ) * (Nat.log 2 n : ℝ) + 7 * (n : ℝ) + 2 * (Nat.log 2 n : ℝ) + 6
      ≤ 2 * (c * ((n : ℝ) * Real.log (n : ℝ))) + 7 * ((n : ℝ) * Real.log (n : ℝ)) +
          2 * ((n : ℝ) * Real.log (n : ℝ)) + 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
        linarith
    _ ≤ (2 * c + 12) * ((n : ℝ) * Real.log (n : ℝ)) := by
        have : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hn_pos (by linarith)
        linarith

end AsymptoticComplexity

section BinaryWitnesses

/-- Concrete intended-domain first binary string (`n = 8`) for `binary_fsm_quantum_witness`. -/
@[expose] def binWitnessX (i : Fin 8) : Bool :=
  match i.1 with
  | 0 | 2 | 3 | 5 => true
  | _ => false

/-- Concrete intended-domain second binary string (`n = 8`) for `binary_fsm_quantum_witness`. -/
@[expose] def binWitnessY (i : Fin 8) : Bool :=
  match i.1 with
  | 3 | 5 | 6 => true
  | _ => false

/-- Unconditional intended-domain joint witness for `fsmCircuit_measureProb_{fpm,ffm,sfsc}` on a
non-trivial `n = 8, d = 3` binary pair: FPM is `0`, FFM at `j = 3` is `1`, FFM at `j = 1` is `0`,
and SFSC is `1`. -/
theorem binary_fsm_quantum_witness :
    measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits 8 4) (fsmCircuit 8 4 .fpm))
        (fsmInitState 8 4 binWitnessX binWitnessY 3))
      (Finset.univ.filter fun z => z (fsmRFin 8 4) = true) = 0 ∧
    measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits 8 4) (fsmCircuit 8 4 (.ffm 3)))
        (fsmInitState 8 4 binWitnessX binWitnessY 3))
      (Finset.univ.filter fun z => z (fsmRFin 8 4) = true) = 1 ∧
    measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits 8 4) (fsmCircuit 8 4 (.ffm 1)))
        (fsmInitState 8 4 binWitnessX binWitnessY 3))
      (Finset.univ.filter fun z => z (fsmRFin 8 4) = true) = 0 ∧
    measureProb
      (Circuit.run (toQuantumCircuit (fsmTotalQubits 8 4) (fsmCircuit 8 4 .sfsc))
        (fsmInitState 8 4 binWitnessX binWitnessY 3))
      (Finset.univ.filter fun z => z (fsmRFin 8 4) = true) = 1 := by
  have hfpm : ¬ FPM binWitnessX binWitnessY 3 := by
    intro ⟨_, hm⟩
    have h0 := hm 0 (by omega)
    exact Bool.noConfusion h0
  have hffm3 : FFM binWitnessX binWitnessY 3 3 := by
    refine ⟨by omega, fun t ht => ?_⟩
    match t with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  have hffm1 : ¬ FFM binWitnessX binWitnessY 1 3 := by
    intro ⟨_, hm⟩
    have h1 := hm 1 (by omega)
    exact Bool.noConfusion h1
  have hsfsc : SFSC binWitnessX binWitnessY 3 := ⟨3, hffm3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (@fsmCircuit_measureProb_fpm 8 4 3
      (by omega) (by omega) (by decide) binWitnessX binWitnessY (isFalse hfpm)).trans
        (ite_eq_right hfpm)
  · exact (@fsmCircuit_measureProb_ffm 8 4 3 3
      (by omega) (by omega) (by omega) (by decide) binWitnessX binWitnessY (isTrue hffm3)).trans
        (ite_eq_left hffm3)
  · exact (@fsmCircuit_measureProb_ffm 8 4 1 3
      (by omega) (by omega) (by omega) (by decide) binWitnessX binWitnessY (isFalse hffm1)).trans
        (ite_eq_right hffm1)
  · exact (@fsmCircuit_measureProb_sfsc 8 4 3
      (by omega) (by omega) (by decide) binWitnessX binWitnessY (isTrue hsfsc)).trans
        (ite_eq_left hsfsc)

end BinaryWitnesses

end Papers.arxiv_2308_11758
