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

public import Papers.arxiv_2308_11758.FSMCircuit
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Bitwise

/-!
# General-Alphabet Quantum FSM Circuit and Complexity (Observations 1 & 3, §4.7)

This module extends the binary quantum FSM circuit (`FSMCircuit.lean`) to arbitrary alphabets
`α` (Observations 1 and 3 of Cantone, Faro, Pavone, and Viola, *Quantum Circuits for Fixed
Substring Matching Problems*, `arXiv:2308.11758`).

By replacing only the initial binary match operator `M` (`matchCircuit`) with the `w`-bit
general-alphabet match operator `M_w` (`matchGeneralCircuit`, depth `≤ 2 * Nat.clog 2 w + 9`),
the remaining stages (`EXT_1 … EXT_{B-1}`, the `B`-step dynamic loop, and final disjunction `∨`)
run verbatim on the same core wire slice `[2n, fsmTotalQubits n B)`. Combining this with
effective-alphabet compression to `w = max 1 (Nat.clog 2 (2 * n))` bits per character solves
FPM, FFM, and SFSC over any `[DecidableEq α]` alphabet in depth `O((log n)²)` (hence
`O((log n)⁴)`, matching Observations 1 & 3) and `O(n log n)` qubits.

## Main definitions

* `Papers.arxiv_2308_11758.fsmGeneralCircuit`, `fsmGeneralInitState`: `w`-bit general-alphabet
  quantum FSM circuit and input encoding.
* `Papers.arxiv_2308_11758.genCompressedWidth`, `finBitEnc`, `fsmCompressedCircuit`,
  `fsmCompressedInitState`: alphabet-compressed quantum FSM circuit for arbitrary `[DecidableEq α]`.

## Main results

* `Papers.arxiv_2308_11758.fsmGeneralCircuit_isClassicalLayered`: validity on
  `genTotalQubits n B w` qubits.
* `Papers.arxiv_2308_11758.fsmGeneralCircuit_measureProb_fpm`,
  `fsmGeneralCircuit_measureProb_ffm`, `fsmGeneralCircuit_measureProb_sfsc`: exact measurement
  probability `1` / `0` for any injective `w`-bit alphabet encoding `enc : α → Fin w → Bool`.
* `Papers.arxiv_2308_11758.fsmCompressed_measureProb_fpm`,
  `fsmCompressed_measureProb_ffm`, `fsmCompressed_measureProb_sfsc`: exact measurement probability
  `1` / `0` for any `[DecidableEq α]` alphabet via effective-alphabet compression.
* `Papers.arxiv_2308_11758.fsmCompressed_depth_isBigO_log_sq`,
  `fsmCompressed_depth_isBigO_log_pow_four`, `fsmCompressed_asapDepth_isBigO_log_pow_four`:
  parallel circuit depth and ASAP DAG depth are `O((log n)²)` and therefore `O((log n)⁴)`
  (Observations 1 & 3).
* `Papers.arxiv_2308_11758.fsmCompressed_totalQubits_isBigO`: total qubit count is `O(n log n)`.
* `Papers.arxiv_2308_11758.example3_general_fsm_quantum_witness`: concrete quantum measurement
  witness on the Example 3 / Fig. 2 DNA strings (`n = 16, d = 5`).
-/

public section

namespace Papers.arxiv_2308_11758

open Cslib.Quantum Cslib.Quantum.GateCode

universe u

section EmbeddingAndReduction

/-- Widening the ambient register preserves `IsClassicalLayered`. -/
theorem IsClassicalLayered.mono {M N : ℕ} {C : LayeredCircuit} (hMN : M ≤ N)
    (h : IsClassicalLayered M C) : IsClassicalLayered N C := by
  intro L hL
  obtain ⟨hcls, hpw⟩ := h L hL
  refine ⟨fun g hg => ?_, hpw⟩
  obtain ⟨hflag, hwf⟩ := hcls g hg
  refine ⟨hflag, ?_⟩
  rcases g with ⟨fl, tgt, cs⟩
  dsimp only at hflag
  subst hflag
  simp only [WellFormed] at hwf ⊢
  exact ⟨hwf.1, hwf.2.1, fun i hi => lt_of_lt_of_le (hwf.2.2 i hi) hMN⟩

/-- Running a classical gate sequence whose wires all satisfy `P` (with `P q → q < M ≤ N`)
produces identical bits on `P` whether executed on an `M`-qubit state or an `N`-qubit state
that initially agree on `P`. -/
theorem readBit_classicalRun_embed {M N : ℕ} (hMN : M ≤ N) (gs : List GateCode)
    (P : ℕ → Prop) (hPM : ∀ q, P q → q < M)
    (hgs : ∀ g ∈ gs, ∀ q ∈ gateQubits g, P q)
    (s₁ : Fin M → Bool) (s₂ : Fin N → Bool)
    (hagree : ∀ q, P q → readBit s₁ q = readBit s₂ q) :
    ∀ q, P q → readBit (classicalRun gs s₁) q = readBit (classicalRun gs s₂) q := by
  induction gs generalizing s₁ s₂ with
  | nil => exact hagree
  | cons g gs ih =>
    have hgP : ∀ q ∈ gateQubits g, P q := hgs g (List.mem_cons_self ..)
    have hgtM : target g < M := hPM _ (hgP _ (List.mem_cons_self ..))
    have hgtN : target g < N := lt_of_lt_of_le hgtM hMN
    have hctrls : (controls g).all (readBit s₁) = (controls g).all (readBit s₂) := by
      have aux : ∀ cs : List ℕ, (∀ c ∈ cs, P c) → cs.all (readBit s₁) = cs.all (readBit s₂) := by
        intro cs hcs
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          simp only [List.all_cons, hagree c (hcs c (List.mem_cons_self ..)),
            ihc fun x hx => hcs x (List.mem_cons_of_mem _ hx)]
      exact aux (controls g) fun c hc => hgP c (List.mem_cons_of_mem _ hc)
    refine ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (classicalStep g s₁) (classicalStep g s₂) fun q hq => ?_
    rw [readBit_classicalStep, readBit_classicalStep, hagree q hq, hctrls]
    simp [hgtM, hgtN]

/-- If two pairs of strings `(x, y)` over `α` and `(x', y')` over `β` have identical
coordinate-wise equality predicates, then all matching vectors `λ^i` coincide. -/
theorem matchVec_eq_of_eq_iff {α : Type u} {β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x y : Fin n → α) (x' y' : Fin n → β)
    (heq : ∀ j : Fin n, x' j = y' j ↔ x j = y j) (i : ℕ) :
    matchVec x' y' i = matchVec x y i := by
  induction i with
  | zero =>
    funext j
    rw [matchVec_zero, matchVec_zero, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact heq j
  | succ i ih =>
    funext j
    simp only [matchVec_succ, ih]

/-- Equality-preserving pairs have identical `fsmIter` trajectories. -/
theorem fsmIter_eq_of_eq_iff {α : Type u} {β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x y : Fin n → α) (x' y' : Fin n → β)
    (heq : ∀ j : Fin n, x' j = y' j ↔ x j = y j)
    (d : ℕ) (init : Fin (n + 1) → Bool) (k : ℕ) :
    fsmIter x' y' d init k = fsmIter x y d init k := by
  induction k with
  | zero => rw [fsmIter_zero, fsmIter_zero]
  | succ k ih =>
    rw [fsmIter_succ, fsmIter_succ, ih]
    cases hb : d.testBit k
    · rw [fsmStep_of_testBit_false x' y' hb, fsmStep_of_testBit_false x y hb]
    · rw [fsmStep_of_testBit_true x' y' hb, fsmStep_of_testBit_true x y hb]
      congr 1; funext r; congr 1
      by_cases hr : r.1 < n
      · rw [matchVecPad_of_lt x' y' k hr, matchVecPad_of_lt x y k hr,
          matchVec_eq_of_eq_iff x y x' y' heq k]
      · have hrn : r = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := r.2; omega)
        subst hrn; rw [matchVecPad_last, matchVecPad_last]

/-- Equality-preserving pairs produce identical `fsmAlg` outputs. -/
theorem fsmAlg_eq_of_eq_iff {α : Type u} {β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x y : Fin n → α) (x' y' : Fin n → β)
    (heq : ∀ j : Fin n, x' j = y' j ↔ x j = y j)
    (d B : ℕ) (init : Fin (n + 1) → Bool) :
    fsmAlg x' y' d B init = fsmAlg x y d B init := by
  rw [Bool.eq_iff_iff, fsmAlg_eq_true_iff, fsmAlg_eq_true_iff,
    fsmIter_eq_of_eq_iff x y x' y' heq d init B]

end EmbeddingAndReduction

section GeneralCircuit

/-- Wire offset of the `w`-bit encoded input string `x` (`n * w` qubits). -/
abbrev genXOff (n B : ℕ) : ℕ := fsmTotalQubits n B

/-- Wire offset of the `w`-bit encoded input string `y` (`n * w` qubits). -/
abbrev genYOff (n B w : ℕ) : ℕ := fsmTotalQubits n B + n * w

/-- Wire offset of the per-bit equality ancilla register (`n * w` qubits, restored to `false`). -/
abbrev genEqAncOff (n B w : ℕ) : ℕ := fsmTotalQubits n B + 2 * (n * w)

/-- Wire offset of the M-CNOT reduction-tree ancilla register (`n * w` qubits, restored to
`false`). -/
abbrev genTreeAncOff (n B w : ℕ) : ℕ := fsmTotalQubits n B + 3 * (n * w)

/-- Total qubit count of the `w`-bit general-alphabet quantum FSM circuit. -/
abbrev genTotalQubits (n B w : ℕ) : ℕ := fsmTotalQubits n B + 4 * (n * w)

/-- Output qubit index `r` inside `Fin (genTotalQubits n B w)`. -/
def genRFin (n B w : ℕ) : Fin (genTotalQubits n B w) :=
  ⟨fsmRWire n B, by
    obtain ⟨_, _, _, _, _, _, ha1, ha2, htot⟩ := fsm_layout_spec n B
    dsimp only [genTotalQubits]; omega⟩

/-- Underlying natural-number wire index of `genRFin n B w`. -/
theorem genRFin_val (n B w : ℕ) : (genRFin n B w).1 = fsmRWire n B := by rfl

/-- Computational basis input state for the `w`-bit general-alphabet quantum FSM circuit:
encodes `x` at `genXOff`, `y` at `genYOff`, MSB-first `|d⟩` at `fsmDOff`, and `|0⟩` everywhere
else. -/
def fsmGeneralInitState (n B w : ℕ) {α : Type u} (enc : α → Fin w → Bool)
    (x y : Fin n → α) (d : ℕ) : Fin (genTotalQubits n B w) → Bool :=
  fun q =>
    if 2 * n ≤ q.1 ∧ q.1 < 2 * n + B then d.testBit (B - 1 - (q.1 - 2 * n))
    else if hX : inBlock (genXOff n B) (n * w) q.1 then
      have hw : 0 < w := by
        by_contra h0
        have hw0 : w = 0 := by omega
        subst hw0; simp only [Nat.mul_zero] at hX; omega
      enc (x ⟨(q.1 - genXOff n B) / w, (Nat.div_lt_iff_lt_mul hw).mpr (by omega)⟩)
        ⟨(q.1 - genXOff n B) % w, Nat.mod_lt _ hw⟩
    else if hY : inBlock (genYOff n B w) (n * w) q.1 then
      have hw : 0 < w := by
        by_contra h0
        have hw0 : w = 0 := by omega
        subst hw0; simp only [Nat.mul_zero] at hY; omega
      enc (y ⟨(q.1 - genYOff n B w) / w, (Nat.div_lt_iff_lt_mul hw).mpr (by omega)⟩)
        ⟨(q.1 - genYOff n B w) % w, Nat.mod_lt _ hw⟩
    else false

/-- Reading a bit from the `x` block of `fsmGeneralInitState`. -/
private theorem readBit_fsmGeneralInitState_x {n B w : ℕ} {α : Type u}
    (enc : α → Fin w → Bool) (x y : Fin n → α) (d : ℕ) (j : Fin n) (k : Fin w) :
    readBit (fsmGeneralInitState n B w enc x y d) (genXOff n B + j.1 * w + k.1) =
      enc (x j) k := by
  have hw : 0 < w := Nat.zero_lt_of_lt k.2
  have hmul : (j.1 + 1) * w ≤ n * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.2)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hlt : genXOff n B + j.1 * w + k.1 < genTotalQubits n B w := by
    simp only [genXOff, genTotalQubits]; omega
  have hnotD : ¬ (2 * n ≤ genXOff n B + j.1 * w + k.1 ∧
      genXOff n B + j.1 * w + k.1 < 2 * n + B) := by
    obtain ⟨_, _, _, _, _, hr, ha1, ha2, htot⟩ := fsm_layout_spec n B
    dsimp only [genXOff]; omega
  have hX : inBlock (genXOff n B) (n * w) (genXOff n B + j.1 * w + k.1) := ⟨by omega, by omega⟩
  rw [readBit_of_lt _ hlt, fsmGeneralInitState, ite_eq_right hnotD, dite_eq_left hX]
  have hsub : genXOff n B + j.1 * w + k.1 - genXOff n B = k.1 + w * j.1 := by
    rw [Nat.mul_comm]; omega
  have hdiv : (genXOff n B + j.1 * w + k.1 - genXOff n B) / w = j.1 := by
    rw [hsub, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt k.2, Nat.zero_add]
  have hmod : (genXOff n B + j.1 * w + k.1 - genXOff n B) % w = k.1 := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
  exact congrArg₂ (fun a b => enc (x a) b) (Fin.ext hdiv) (Fin.ext hmod)

/-- Reading a bit from the `y` block of `fsmGeneralInitState`. -/
private theorem readBit_fsmGeneralInitState_y {n B w : ℕ} {α : Type u}
    (enc : α → Fin w → Bool) (x y : Fin n → α) (d : ℕ) (j : Fin n) (k : Fin w) :
    readBit (fsmGeneralInitState n B w enc x y d) (genYOff n B w + j.1 * w + k.1) =
      enc (y j) k := by
  have hw : 0 < w := Nat.zero_lt_of_lt k.2
  have hmul : (j.1 + 1) * w ≤ n * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.2)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hlt : genYOff n B w + j.1 * w + k.1 < genTotalQubits n B w := by
    simp only [genYOff, genTotalQubits]; omega
  have hnotD : ¬ (2 * n ≤ genYOff n B w + j.1 * w + k.1 ∧
      genYOff n B w + j.1 * w + k.1 < 2 * n + B) := by
    obtain ⟨_, _, _, _, _, hr, ha1, ha2, htot⟩ := fsm_layout_spec n B
    dsimp only [genYOff]; omega
  have hnotX : ¬ inBlock (genXOff n B) (n * w) (genYOff n B w + j.1 * w + k.1) := by
    simp only [genXOff, genYOff]; omega
  have hY : inBlock (genYOff n B w) (n * w) (genYOff n B w + j.1 * w + k.1) :=
    ⟨by omega, by omega⟩
  rw [readBit_of_lt _ hlt, fsmGeneralInitState, ite_eq_right hnotD, dite_eq_right hnotX,
    dite_eq_left hY]
  have hsub : genYOff n B w + j.1 * w + k.1 - genYOff n B w = k.1 + w * j.1 := by
    rw [Nat.mul_comm]; omega
  have hdiv : (genYOff n B w + j.1 * w + k.1 - genYOff n B w) / w = j.1 := by
    rw [hsub, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt k.2, Nat.zero_add]
  have hmod : (genYOff n B w + j.1 * w + k.1 - genYOff n B w) % w = k.1 := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
  exact congrArg₂ (fun a b => enc (y a) b) (Fin.ext hdiv) (Fin.ext hmod)

/-- Shared tail circuit (`EXT_1 … EXT_{B-1} ; D-Loop ; Disjunction`) reused verbatim from the
binary FSM circuit on wires `[2n, fsmTotalQubits n B)`. -/
def fsmTailCircuit (n B : ℕ) : LayeredCircuit :=
  (if B = 0 then [] else fsmLambdaExtLoop n B (B - 1)) ++
  fsmDLoop n B B ++
  disjCircuit (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)

/-- **General-alphabet quantum FSM circuit (Observations 1 & 3)** on `genTotalQubits n B w`
qubits: runs `fsmInitStage`, replaces binary `matchCircuit` by `matchGeneralCircuit` on `w`-bit
encoded characters, and then runs `fsmTailCircuit`. -/
def fsmGeneralCircuit (n B w : ℕ) (mode : FSMMode) : LayeredCircuit :=
  fsmInitStage n B mode ++
  (if B = 0 then [] else
    matchGeneralCircuit (genXOff n B) (genYOff n B w) (fsmLamOff n B 0)
      (genEqAncOff n B w) (genTreeAncOff n B w) n w) ++
  fsmTailCircuit n B

/-- Concrete depth bound for `fsmGeneralCircuit`: adds at most `2 * Nat.clog 2 w + 5` layers over
the binary circuit. -/
theorem fsmGeneralCircuit_depth_le (n B w : ℕ) (mode : FSMMode) :
    layeredDepth (fsmGeneralCircuit n B w mode) ≤
      2 * Nat.clog 2 w + B * (6 * Nat.clog 2 (n + 2) + 14) + 2 * Nat.clog 2 (n + 1) + 13 := by
  simp only [fsmGeneralCircuit, fsmTailCircuit, layeredDepth_append]
  have hinit := fsmInitStage_depth_le n B mode
  have hloop := fsmDLoop_depth_le n B B
  have hdisj := disjCircuit_depth_le (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)
  have hmg := matchGeneralCircuit_depth_le (genXOff n B) (genYOff n B w) (fsmLamOff n B 0)
    (genEqAncOff n B w) (genTreeAncOff n B w) n w
  have hmul : B * (6 * Nat.clog 2 (n + 2) + 14) = B * (6 * Nat.clog 2 (n + 2) + 12) + 2 * B := by
    ring
  split_ifs with hB
  · simp only [layeredDepth_nil]; omega
  · simp only [fsmLambdaExtLoop_depth]; omega

/-- `fsmTailCircuit` is a valid classical layered circuit on `fsmTotalQubits n B` qubits. -/
theorem fsmTailCircuit_isClassicalLayered (n B : ℕ) :
    IsClassicalLayered (fsmTotalQubits n B) (fsmTailCircuit n B) := by
  obtain ⟨_, _, _, _, hdvec, hr, ha1, ha2, htot⟩ := fsm_layout_spec n B
  have hext : IsClassicalLayered (fsmTotalQubits n B)
      (if B = 0 then [] else fsmLambdaExtLoop n B (B - 1)) := by
    split_ifs with hB
    · exact IsClassicalLayered.nil _
    · exact fsmLambdaExtLoop_isClassicalLayered n B (B - 1) (by omega)
  have hdB : fsmDVecOff n B B + (n + 1) ≤ fsmRWire n B := by
    rw [hdvec B, hr, Nat.add_mul, Nat.one_mul]; omega
  have hdisj : IsClassicalLayered (fsmTotalQubits n B)
      (disjCircuit (fsmDVecOff n B B) (fsmRWire n B) (fsmAnc1Off n B) (n + 1)) :=
    disjCircuit_isClassicalLayered (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))
  exact (hext.append (fsmDLoop_isClassicalLayered n B B le_rfl)).append hdisj

/-- **Validity of `fsmGeneralCircuit`**: every layer is well-formed, wire-disjoint, and classical
on `genTotalQubits n B w` qubits. -/
theorem fsmGeneralCircuit_isClassicalLayered (n B w : ℕ) (mode : FSMMode) :
    IsClassicalLayered (genTotalQubits n B w) (fsmGeneralCircuit n B w mode) := by
  obtain ⟨_, _, _, hlam, _, hr, ha1, ha2, htot⟩ := fsm_layout_spec n B
  have hmono : fsmTotalQubits n B ≤ genTotalQubits n B w := by
    simp only [genTotalQubits]; omega
  have hinit := (fsmInitStage_isClassicalLayered n B mode).mono hmono
  have htail := (fsmTailCircuit_isClassicalLayered n B).mono hmono
  have hmatch : IsClassicalLayered (genTotalQubits n B w)
      (if B = 0 then [] else
        matchGeneralCircuit (genXOff n B) (genYOff n B w) (fsmLamOff n B 0)
          (genEqAncOff n B w) (genTreeAncOff n B w) n w) := by
    split_ifs with hB
    · exact IsClassicalLayered.nil _
    · have h0 : n ≤ B * n := by
        have := Nat.mul_le_mul_right n (Nat.pos_of_ne_zero hB); simpa using this
      have hlam0 := hlam 0
      refine matchGeneralCircuit_isClassicalLayered
        (by simp only [genXOff, genTotalQubits]; omega)
        (by simp only [genYOff, genTotalQubits]; omega)
        (by simp only [genTotalQubits]; omega)
        (by simp only [genEqAncOff, genTotalQubits]; omega)
        (by simp only [genTreeAncOff, genTotalQubits]; omega)
        (Or.inl (by simp only [genXOff, genYOff]; omega))
        (Or.inl (by simp only [genXOff, genEqAncOff]; omega))
        (Or.inl (by simp only [genYOff, genEqAncOff]; omega))
        (Or.inl (by simp only [genEqAncOff]; omega))
        (Or.inl (by simp only [genTreeAncOff]; omega))
        (Or.inl (by simp only [genEqAncOff, genTreeAncOff]; omega))
  exact (hinit.append hmatch).append htail

/-- Every gate in `fsmTailCircuit n B` acts strictly inside the core slice
`[2 * n, fsmTotalQubits n B)`. -/
private theorem fsmTailCircuit_qubits_in_core (n B : ℕ) :
    ∀ g ∈ (fsmTailCircuit n B).flatten, ∀ q ∈ gateQubits g,
      2 * n ≤ q ∧ q < fsmTotalQubits n B := by
  obtain ⟨_, _, hd, hlam, hdvec, hr, ha1, ha2, htot⟩ := fsm_layout_spec n B
  have hExt : ∀ k < B, ∀ g ∈ (fsmLambdaExtLoop n B k).flatten, ∀ q ∈ gateQubits g,
      2 * n ≤ q ∧ q < fsmTotalQubits n B := by
    intro k
    induction k with
    | zero => intro _ g hg; rw [fsmLambdaExtLoop_zero] at hg; simp at hg
    | succ k ih =>
      intro hkB g hg q hq
      rw [fsmLambdaExtLoop_succ, List.flatten_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg q hq
      · have hmul1 : (k + 1) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul1
        have hmul2' : (k + 1) * n + n ≤ B * n := by
          have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hkB)
          rwa [Nat.succ_mul] at this
        have hlk := hlam k
        have hlk1 := hlam (k + 1)
        rcases extCircuit_qubits_subset (fsmLamOff n B k) (fsmLamOff n B (k + 1)) n (2 ^ k)
          g hg q hq with hb | hb <;> omega
  have hLoop : ∀ k ≤ B, ∀ g ∈ (fsmDLoop n B k).flatten, ∀ q ∈ gateQubits g,
      2 * n ≤ q ∧ q < fsmTotalQubits n B := by
    intro k
    induction k with
    | zero => intro _ g hg; rw [fsmDLoop_zero] at hg; simp at hg
    | succ k ih =>
      intro hkB g hg q hq
      rw [fsmDLoop_succ, List.flatten_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg q hq
      · have hklt : k < B := by omega
        have hli : k * n + n ≤ B * n := by
          have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hklt); rwa [Nat.succ_mul] at this
        have hdi : k * (n + 1) + (n + 1) ≤ (B + 1) * (n + 1) := by
          have := Nat.mul_le_mul_right (n + 1) (show k + 1 ≤ B + 1 by omega)
          rwa [Nat.succ_mul] at this
        have hdi1 : (k + 1) * (n + 1) + (n + 1) ≤ (B + 1) * (n + 1) := by
          have := Nat.mul_le_mul_right (n + 1) (show k + 2 ≤ B + 1 by omega)
          rwa [Nat.succ_mul] at this
        have hlk := hlam k
        have hdk := hdvec k
        have hdk1 := hdvec (k + 1)
        rw [fsmDStepCircuit_flatten, List.mem_append, List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · rcases ctrlAndCircuit_qubits_subset (fsmDOff n + k) (fsmDVecOff n B k)
            (fsmLamOff n B k) (fsmDVecOff n B (k + 1)) (fsmAnc1Off n B) (fsmAnc2Off n B) n
            g hg q hq with rfl | hb | hb | hb | hb | hb <;> omega
        · rcases ctrlRotCircuit_qubits_subset (fsmDOff n + k) (fsmDVecOff n B (k + 1))
            (n + 1) (2 ^ k) (fsmAnc1Off n B) g hg q hq with rfl | hb | hb <;> omega
        · rcases crcCircuit_qubits_subset (fsmDOff n + k) (fsmDVecOff n B k)
            (fsmDVecOff n B (k + 1)) (fsmAnc1Off n B) (n + 1) g hg q hq with
            rfl | hb | hb | hb <;> omega
  have hdBN : fsmDVecOff n B B + (n + 1) ≤ fsmRWire n B := by
    rw [hdvec B, hr, Nat.add_mul, Nat.one_mul]; omega
  have hdB0 := hdvec B
  intro g hg q hq
  simp only [fsmTailCircuit, List.flatten_append, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · split_ifs at hg with hB
    · simp at hg
    · exact hExt (B - 1) (by omega) g hg q hq
  · exact hLoop B le_rfl g hg q hq
  · have hsub := disjCircuit_qubits_subset (N := fsmTotalQubits n B)
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) g hg q hq
    rcases hsub with rfl | hb | hb <;> omega

/-- **Output wire semantics & clean ancilla restoration of `fsmGeneralCircuit`
(Observations 1 & 3)**: for any injective `w`-bit alphabet encoding `enc : α → Fin w → Bool`,
the output wire `fsmRWire n B` holds `fsmAlg x y d B (modeInit n mode)` and all four ancilla
banks (`anc1`, `anc2`, `eqAnc`, `treeAnc`) are restored to `false`. -/
theorem readBit_classicalRun_fsmGeneralCircuit_output {n B w : ℕ} {α : Type u} [DecidableEq α]
    (hB : 0 < B) (mode : FSMMode) (enc : α → Fin w → Bool) (henc : Function.Injective enc)
    (x y : Fin n → α) (d : ℕ) :
    let final := classicalRun (fsmGeneralCircuit n B w mode).flatten
      (fsmGeneralInitState n B w enc x y d)
    readBit final (fsmRWire n B) = fsmAlg x y d B (modeInit n mode) ∧
    (∀ t < n + 1, readBit final (fsmAnc1Off n B + t) = false) ∧
    (∀ t < n + 1, readBit final (fsmAnc2Off n B + t) = false) ∧
    (∀ t < n * w, readBit final (genEqAncOff n B w + t) = false) ∧
    (∀ t < n * w, readBit final (genTreeAncOff n B w + t) = false) := by
  obtain ⟨hx, hy, hd, hlam, hdvec, hr, ha1, ha2, htot⟩ := fsm_layout_spec n B
  have hlam0 := hlam 0
  have hdvec0 := hdvec 0
  have hBne : B ≠ 0 := by omega
  have h0 : n ≤ B * n := by
    have := Nat.mul_le_mul_right n hB; simpa using this
  have hmono : fsmTotalQubits n B ≤ genTotalQubits n B w := by
    simp only [genTotalQubits]; omega
  let x' : Fin n → Bool := fun _ => true
  let y' : Fin n → Bool := fun j => decide (x j = y j)
  have hxy' : ∀ j : Fin n, x' j = y' j ↔ x j = y j := fun j => by
    simp [x', y']
  let sBinInit := classicalRun (fsmInitStage n B mode).flatten (fsmInitState n B x' y' d)
  let sBinMid := classicalRun
    (matchCircuit fsmXOff (fsmYOff n) (fsmLamOff n B 0) n).flatten sBinInit
  let sGenInit := classicalRun (fsmInitStage n B mode).flatten
    (fsmGeneralInitState n B w enc x y d)
  let mg := matchGeneralCircuit (genXOff n B) (genYOff n B w) (fsmLamOff n B 0)
    (genEqAncOff n B w) (genTreeAncOff n B w) n w
  let sGenMid := classicalRun mg.flatten sGenInit
  have hInitCore : ∀ g ∈ (fsmInitStage n B mode).flatten, ∀ q ∈ gateQubits g,
      2 * n ≤ q ∧ q < fsmTotalQubits n B := by
    intro g hg q hq
    rcases (mem_parLayers_flatten_iff _ _ _).mp hg with h1 | h2
    · have := revCircuit_qubits_subset (fsmDOff n) B g h1 q hq
      omega
    · have := initDCircuit_qubits_subset (fsmDVecOff n B 0) n mode g h2 q hq
      have h0d : n + 1 ≤ (B + 1) * (n + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
  have hInitAgree : ∀ q, (2 * n ≤ q ∧ q < fsmTotalQubits n B) →
      readBit (fsmInitState n B x' y' d) q =
        readBit (fsmGeneralInitState n B w enc x y d) q := by
    intro q ⟨hqlo, hqhi⟩
    rw [readBit_fsmInitState, readBit_of_lt _ (lt_of_lt_of_le hqhi hmono), fsmGeneralInitState]
    have hnot1 : ¬ q < n := by omega
    have hnot2 : ¬ q < 2 * n := by omega
    have hnotX : ¬ inBlock (genXOff n B) (n * w) q := by simp only [genXOff]; omega
    have hnotY : ¬ inBlock (genYOff n B w) (n * w) q := by simp only [genYOff]; omega
    by_cases h3 : q < 2 * n + B
    · rw [dite_eq_right hnot1, dite_eq_right hnot2, ite_eq_left h3, ite_eq_left ⟨hqlo, h3⟩]
    · rw [dite_eq_right hnot1, dite_eq_right hnot2, ite_eq_right h3,
        ite_eq_right (fun h => h3 h.2), dite_eq_right hnotX, dite_eq_right hnotY]
  have hsInitCore : ∀ q, (2 * n ≤ q ∧ q < fsmTotalQubits n B) →
      readBit sBinInit q = readBit sGenInit q :=
    readBit_classicalRun_embed hmono _ (fun q => 2 * n ≤ q ∧ q < fsmTotalQubits n B)
      (fun _ h => h.2) hInitCore _ _ hInitAgree
  have hsGenAbove : ∀ q, fsmTotalQubits n B ≤ q →
      readBit sGenInit q = readBit (fsmGeneralInitState n B w enc x y d) q := by
    intro q hq
    refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) _
    have := hInitCore g hg (target g) (List.mem_cons_self ..)
    omega
  have heqZ : ∀ t < n * w, readBit sGenInit (genEqAncOff n B w + t) = false := by
    intro t ht
    rw [hsGenAbove _ (by simp only [genEqAncOff]; omega),
      readBit_of_lt _ (by simp only [genEqAncOff, genTotalQubits]; omega), fsmGeneralInitState]
    rw [ite_eq_right (by dsimp only [genEqAncOff]; omega),
      dite_eq_right (by simp only [genXOff, genEqAncOff]; omega),
      dite_eq_right (by simp only [genYOff, genEqAncOff]; omega)]
  have htreeZ : ∀ t < n * w, readBit sGenInit (genTreeAncOff n B w + t) = false := by
    intro t ht
    rw [hsGenAbove _ (by simp only [genTreeAncOff]; omega),
      readBit_of_lt _ (by simp only [genTreeAncOff, genTotalQubits]; omega), fsmGeneralInitState]
    rw [ite_eq_right (by dsimp only [genTreeAncOff]; omega),
      dite_eq_right (by simp only [genXOff, genTreeAncOff]; omega),
      dite_eq_right (by simp only [genYOff, genTreeAncOff]; omega)]
  have hmgRun : ∀ q, readBit sGenMid q =
      if inBlock (fsmLamOff n B 0) n q then
        (readBit sGenInit q ^^ (List.range w).all fun k =>
          decide (readBit sGenInit (genXOff n B + (q - fsmLamOff n B 0) * w + k) =
            readBit sGenInit (genYOff n B w + (q - fsmLamOff n B 0) * w + k)))
      else readBit sGenInit q := fun q =>
    readBit_classicalRun_matchGeneralCircuit
      (by simp only [genXOff, genTotalQubits]; omega)
      (by simp only [genYOff, genTotalQubits]; omega)
      (by simp only [genTotalQubits]; omega)
      (by simp only [genEqAncOff, genTotalQubits]; omega)
      (by simp only [genTreeAncOff, genTotalQubits]; omega)
      (Or.inl (by simp only [genXOff, genYOff]; omega))
      (Or.inr (by simp only [genXOff]; omega))
      (Or.inr (by simp only [genYOff]; omega))
      (Or.inl (by simp only [genXOff, genEqAncOff]; omega))
      (Or.inl (by simp only [genYOff, genEqAncOff]; omega))
      (Or.inl (by simp only [genEqAncOff]; omega))
      (Or.inl (by simp only [genTreeAncOff]; omega))
      (Or.inl (by simp only [genEqAncOff, genTreeAncOff]; omega))
      sGenInit heqZ htreeZ q
  have hBinMatch : ∀ q, readBit sBinMid q =
      if inBlock (fsmLamOff n B 0) n q then
        (readBit sBinInit q ^^
          decide (readBit sBinInit (fsmXOff + (q - fsmLamOff n B 0)) =
            readBit sBinInit (fsmYOff n + (q - fsmLamOff n B 0))))
      else readBit sBinInit q := fun q =>
    readBit_classicalRun_matchCircuit
      (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) sBinInit q
  have hMidAgree : ∀ q, (2 * n ≤ q ∧ q < fsmTotalQubits n B) →
      readBit sBinMid q = readBit sGenMid q := by
    intro q hq
    rw [hBinMatch q, hmgRun q]
    by_cases hql : inBlock (fsmLamOff n B 0) n q
    · rw [ite_eq_left hql, ite_eq_left hql, hsInitCore q hq]
      congr 1
      let j : Fin n := ⟨q - fsmLamOff n B 0, by omega⟩
      have hbinX : readBit sBinInit (fsmXOff + j.1) = x' j := by
        rw [readBit_classicalRun_fsmInitStage, dite_eq_left (by omega)]
      have hbinY : readBit sBinInit (fsmYOff n + j.1) = y' j := by
        rw [readBit_classicalRun_fsmInitStage,
          dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg y' (Fin.ext (by dsimp only; rw [hy]; omega))
      rw [hbinX, hbinY, Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true, hxy' j]
      constructor
      · intro hxyeq k hk
        have hk' := List.mem_range.mp hk
        rw [hsGenAbove _ (by simp only [genXOff]; omega),
          hsGenAbove _ (by simp only [genYOff]; omega),
          readBit_fsmGeneralInitState_x enc x y d j ⟨k, hk'⟩,
          readBit_fsmGeneralInitState_y enc x y d j ⟨k, hk'⟩, hxyeq]
        simp
      · intro hall
        apply henc
        funext k
        have hk := hall k.1 (List.mem_range.mpr k.2)
        rw [hsGenAbove _ (by simp only [genXOff]; omega),
          hsGenAbove _ (by simp only [genYOff]; omega),
          readBit_fsmGeneralInitState_x enc x y d j k,
          readBit_fsmGeneralInitState_y enc x y d j k, decide_eq_true_eq] at hk
        exact hk
    · rw [ite_eq_right hql, ite_eq_right hql, hsInitCore q hq]
  have hBinFlat : (fsmCircuit n B mode).flatten =
      (fsmInitStage n B mode).flatten ++
      (matchCircuit fsmXOff (fsmYOff n) (fsmLamOff n B 0) n).flatten ++
      (fsmTailCircuit n B).flatten := by
    rw [fsmCircuit_flatten_of_pos n B mode hB]
    simp [fsmTailCircuit, hBne, List.flatten_append, List.append_assoc]
  have hGenFlat : (fsmGeneralCircuit n B w mode).flatten =
      (fsmInitStage n B mode).flatten ++ mg.flatten ++ (fsmTailCircuit n B).flatten := by
    simp [fsmGeneralCircuit, mg, hBne, List.flatten_append, List.append_assoc]
  have hFinalCore : ∀ q, (2 * n ≤ q ∧ q < fsmTotalQubits n B) →
      readBit (classicalRun (fsmCircuit n B mode).flatten (fsmInitState n B x' y' d)) q =
        readBit (classicalRun (fsmGeneralCircuit n B w mode).flatten
          (fsmGeneralInitState n B w enc x y d)) q := by
    intro q hq
    rw [hBinFlat, hGenFlat, classicalRun_append, classicalRun_append,
      classicalRun_append, classicalRun_append]
    exact readBit_classicalRun_embed hmono _ (fun p => 2 * n ≤ p ∧ p < fsmTotalQubits n B)
      (fun _ h => h.2) (fsmTailCircuit_qubits_in_core n B) sBinMid sGenMid hMidAgree q hq
  have hFinalAbove : ∀ q, fsmTotalQubits n B ≤ q →
      readBit (classicalRun (fsmGeneralCircuit n B w mode).flatten
        (fsmGeneralInitState n B w enc x y d)) q = readBit sGenMid q := by
    intro q hq
    rw [hGenFlat, classicalRun_append, classicalRun_append]
    refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) _
    have := fsmTailCircuit_qubits_in_core n B g hg (target g) (List.mem_cons_self ..)
    omega
  obtain ⟨hBinR, hBinA1, hBinA2⟩ := readBit_classicalRun_fsmCircuit_output hB mode x' y' d
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← hFinalCore (fsmRWire n B) ⟨by omega, by omega⟩,
      hBinR, fsmAlg_eq_of_eq_iff x y x' y' hxy']
  · rw [← hFinalCore (fsmAnc1Off n B + t) ⟨by omega, by omega⟩]
    exact hBinA1 t ht
  · rw [← hFinalCore (fsmAnc2Off n B + t) ⟨by omega, by omega⟩]
    exact hBinA2 t ht
  · rw [hFinalAbove _ (by simp only [genEqAncOff]; omega), hmgRun,
      ite_eq_right (by dsimp only [genEqAncOff]; omega)]
    exact heqZ t ht
  · rw [hFinalAbove _ (by simp only [genTreeAncOff]; omega), hmgRun,
      ite_eq_right (by dsimp only [genTreeAncOff]; omega)]
    exact htreeZ t ht

/-- **Unitary action of `fsmGeneralCircuit` (Observation 1)**: produces the computational basis
state `|z⟩` whose output qubit `genRFin n B w` equals `fsmAlg x y d B (modeInit n mode)`. -/
theorem fsmGeneralCircuit_run_ket {n B w : ℕ} {α : Type u} [DecidableEq α] (hB : 0 < B)
    (mode : FSMMode) (enc : α → Fin w → Bool) (henc : Function.Injective enc)
    (x y : Fin n → α) (d : ℕ) :
    let z := classicalRun (fsmGeneralCircuit n B w mode).flatten
      (fsmGeneralInitState n B w enc x y d)
    Circuit.run (toQuantumCircuit (genTotalQubits n B w) (fsmGeneralCircuit n B w mode))
      (fsmGeneralInitState n B w enc x y d) = ket z ∧
    z (genRFin n B w) = fsmAlg x y d B (modeInit n mode) := by
  refine ⟨eval_toQuantumCircuit_ket (fsmGeneralCircuit_isClassicalLayered n B w mode) _, ?_⟩
  have h := (readBit_classicalRun_fsmGeneralCircuit_output hB mode enc henc x y d).1
  rw [← genRFin_val n B w, readBit_of_lt _ (genRFin n B w).2] at h
  exact h

/-- **Exact measurement probability for general-alphabet FPM (Observations 1 & 2)**. -/
theorem fsmGeneralCircuit_measureProb_fpm {n B w d : ℕ} {α : Type u}
    (hB : 0 < B) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (enc : α → Fin w → Bool) (henc : Function.Injective enc)
    (x y : Fin n → α) [Decidable (FPM x y d)] :
    measureProb
      (Circuit.run (toQuantumCircuit (genTotalQubits n B w) (fsmGeneralCircuit n B w .fpm))
        (fsmGeneralInitState n B w enc x y d))
      (Finset.univ.filter fun z => z (genRFin n B w) = true) =
      if FPM x y d then 1 else 0 := by
  have : DecidableEq α := Classical.decEq α
  obtain ⟨hrun, hout⟩ := fsmGeneralCircuit_run_ket hB .fpm enc henc x y d
  rw [hrun, measureProb_ket]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, modeInit_fpm,
    fsmAlg_fpm x y hdn hdB]

/-- **Exact measurement probability for general-alphabet FFM (Observations 1 & 2)**. -/
theorem fsmGeneralCircuit_measureProb_ffm {n B w j d : ℕ} {α : Type u}
    (hB : 0 < B) (hjn : j ≤ n) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (enc : α → Fin w → Bool) (henc : Function.Injective enc)
    (x y : Fin n → α) [Decidable (FFM x y j d)] :
    measureProb
      (Circuit.run (toQuantumCircuit (genTotalQubits n B w) (fsmGeneralCircuit n B w (.ffm j)))
        (fsmGeneralInitState n B w enc x y d))
      (Finset.univ.filter fun z => z (genRFin n B w) = true) =
      if FFM x y j d then 1 else 0 := by
  have : DecidableEq α := Classical.decEq α
  obtain ⟨hrun, hout⟩ := fsmGeneralCircuit_run_ket hB (.ffm j) enc henc x y d
  rw [hrun, measureProb_ket]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, modeInit_ffm,
    fsmAlg_ffm x y hjn hdn hdB]

/-- **Exact measurement probability for general-alphabet SFSC (Observations 1 & 2)**. -/
theorem fsmGeneralCircuit_measureProb_sfsc {n B w d : ℕ} {α : Type u}
    (hB : 0 < B) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (enc : α → Fin w → Bool) (henc : Function.Injective enc)
    (x y : Fin n → α) [Decidable (SFSC x y d)] :
    measureProb
      (Circuit.run (toQuantumCircuit (genTotalQubits n B w) (fsmGeneralCircuit n B w .sfsc))
        (fsmGeneralInitState n B w enc x y d))
      (Finset.univ.filter fun z => z (genRFin n B w) = true) =
      if SFSC x y d then 1 else 0 := by
  have : DecidableEq α := Classical.decEq α
  obtain ⟨hrun, hout⟩ := fsmGeneralCircuit_run_ket hB .sfsc enc henc x y d
  rw [hrun, measureProb_ket]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, modeInit_sfsc,
    fsmAlg_sfsc x y hdn hdB]

end GeneralCircuit

section AlphabetCompressionQuantum

/-- Effective-alphabet bit width `w(n) = max 1 ⌈log₂ (2n)⌉` encoding up to `2n` distinct
characters from `x` and `y` (Observation 3). -/
abbrev genCompressedWidth (n : ℕ) : ℕ := max 1 (Nat.clog 2 (2 * n))

/-- Binary bit-vector encoding of `Fin (2 * n)` into `genCompressedWidth n` bits. -/
def finBitEnc (n : ℕ) (m : Fin (2 * n)) : Fin (genCompressedWidth n) → Bool :=
  fun k => m.1.testBit k.1

/-- `finBitEnc n` is injective for every `n`. -/
theorem finBitEnc_injective (n : ℕ) : Function.Injective (finBitEnc n) := by
  intro a b hab
  have hlt : 2 * n ≤ 2 ^ genCompressedWidth n := by
    calc 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog (by decide) (2 * n)
      _ ≤ 2 ^ genCompressedWidth n := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < genCompressedWidth n
  · exact congrFun hab ⟨k, hk⟩
  · have hpow : 2 ^ genCompressedWidth n ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (not_lt.mp hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.2 (le_trans hlt hpow)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.2 (le_trans hlt hpow))]

/-- Alphabet-compressed quantum FSM circuit for arbitrary `[DecidableEq α]` alphabets
(Observation 3). -/
abbrev fsmCompressedCircuit (n B : ℕ) (mode : FSMMode) : LayeredCircuit :=
  fsmGeneralCircuit n B (genCompressedWidth n) mode

/-- Alphabet-compressed input state encoding `compressX x y` and `compressY x y` into
`genCompressedWidth n` bits per character (Observation 3). -/
def fsmCompressedInitState (n B : ℕ) {α : Type u} [DecidableEq α]
    (x y : Fin n → α) (d : ℕ) : Fin (genTotalQubits n B (genCompressedWidth n)) → Bool :=
  fsmGeneralInitState n B (genCompressedWidth n) (finBitEnc n) (compressX x y) (compressY x y) d

/-- **Exact measurement probability for FPM over an arbitrary `[DecidableEq α]` alphabet
(Observations 1 & 3)**. -/
theorem fsmCompressed_measureProb_fpm {n B d : ℕ} {α : Type u} [DecidableEq α]
    (hB : 0 < B) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (x y : Fin n → α) [Decidable (FPM x y d)] :
    measureProb
      (Circuit.run
        (toQuantumCircuit (genTotalQubits n B (genCompressedWidth n))
          (fsmCompressedCircuit n B .fpm))
        (fsmCompressedInitState n B x y d))
      (Finset.univ.filter fun z => z (genRFin n B (genCompressedWidth n)) = true) =
      if FPM x y d then 1 else 0 := by
  have hiff : FPM (compressX x y) (compressY x y) d ↔ FPM x y d :=
    substrMatch_compress_iff x y 0 d
  have hdec : Decidable (FPM (compressX x y) (compressY x y) d) := decidable_of_iff' _ hiff
  rw [fsmCompressedInitState,
    @fsmGeneralCircuit_measureProb_fpm n B (genCompressedWidth n) d (Fin (2 * n)) hB hdn hdB
      (finBitEnc n) (finBitEnc_injective n) (compressX x y) (compressY x y) hdec]
  by_cases h : FPM x y d
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]

/-- **Exact measurement probability for FFM over an arbitrary `[DecidableEq α]` alphabet
(Observations 1 & 3)**. -/
theorem fsmCompressed_measureProb_ffm {n B j d : ℕ} {α : Type u} [DecidableEq α]
    (hB : 0 < B) (hjn : j ≤ n) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (x y : Fin n → α) [Decidable (FFM x y j d)] :
    measureProb
      (Circuit.run
        (toQuantumCircuit (genTotalQubits n B (genCompressedWidth n))
          (fsmCompressedCircuit n B (.ffm j)))
        (fsmCompressedInitState n B x y d))
      (Finset.univ.filter fun z => z (genRFin n B (genCompressedWidth n)) = true) =
      if FFM x y j d then 1 else 0 := by
  have hiff : FFM (compressX x y) (compressY x y) j d ↔ FFM x y j d :=
    substrMatch_compress_iff x y j d
  have hdec : Decidable (FFM (compressX x y) (compressY x y) j d) := decidable_of_iff' _ hiff
  rw [fsmCompressedInitState,
    @fsmGeneralCircuit_measureProb_ffm n B (genCompressedWidth n) j d (Fin (2 * n)) hB hjn hdn
      hdB (finBitEnc n) (finBitEnc_injective n) (compressX x y) (compressY x y) hdec]
  by_cases h : FFM x y j d
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]

/-- **Exact measurement probability for SFSC over an arbitrary `[DecidableEq α]` alphabet
(Observations 1 & 3)**. -/
theorem fsmCompressed_measureProb_sfsc {n B d : ℕ} {α : Type u} [DecidableEq α]
    (hB : 0 < B) (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (x y : Fin n → α) [Decidable (SFSC x y d)] :
    measureProb
      (Circuit.run
        (toQuantumCircuit (genTotalQubits n B (genCompressedWidth n))
          (fsmCompressedCircuit n B .sfsc))
        (fsmCompressedInitState n B x y d))
      (Finset.univ.filter fun z => z (genRFin n B (genCompressedWidth n)) = true) =
      if SFSC x y d then 1 else 0 := by
  have hiff : SFSC (compressX x y) (compressY x y) d ↔ SFSC x y d :=
    exists_congr fun j => substrMatch_compress_iff x y j d
  have hdec : Decidable (SFSC (compressX x y) (compressY x y) d) := decidable_of_iff' _ hiff
  rw [fsmCompressedInitState,
    @fsmGeneralCircuit_measureProb_sfsc n B (genCompressedWidth n) d (Fin (2 * n)) hB hdn hdB
      (finBitEnc n) (finBitEnc_injective n) (compressX x y) (compressY x y) hdec]
  by_cases h : SFSC x y d
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]

/-- Auxiliary bound: `genCompressedWidth n ≤ Nat.log 2 n + 2` for all `n`. -/
theorem genCompressedWidth_le (n : ℕ) :
    genCompressedWidth n ≤ Nat.log 2 n + 2 := by
  dsimp only [genCompressedWidth]
  refine max_le (by omega) ?_
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hpow : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by
    rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 by omega, pow_succ]; ring
  omega

/-- **Sharper general-alphabet depth bound**: the parallel depth of the alphabet-compressed
quantum FSM circuit is `O((log n)²)` as `n → ∞`. -/
theorem fsmCompressed_depth_isBigO_log_sq (mode : FSMMode) :
    (fun n : ℕ => (layeredDepth (fsmCompressedCircuit n (fsmBitWidth n) mode) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 1 / Real.log 2
  have hc : 0 < c := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * c ^ 2 + 46 * c + 55, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_realLog_of_three_le hn
  have hL : (Nat.log 2 n : ℝ) ≤ c * Real.log (n : ℝ) := by
    simpa [c, div_eq_inv_mul] using natLog_le_realLog_div (by omega : 1 ≤ n)
  have hcl : Nat.clog 2 (n + 2) ≤ Nat.log 2 n + 3 := clog_add_two_le_log_add_three n
  have hcl1 : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 3 :=
    le_trans (Nat.clog_mono_right 2 (by omega)) hcl
  have hw : genCompressedWidth n ≤ Nat.log 2 n + 2 := genCompressedWidth_le n
  have hclw : Nat.clog 2 (genCompressedWidth n) ≤ Nat.log 2 n + 2 := by
    have hle : Nat.clog 2 (genCompressedWidth n) ≤ genCompressedWidth n :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
    omega
  have hd_nat : layeredDepth (fsmCompressedCircuit n (fsmBitWidth n) mode) ≤
      6 * (Nat.log 2 n) ^ 2 + 46 * Nat.log 2 n + 55 := by
    have hd := fsmGeneralCircuit_depth_le n (fsmBitWidth n) (genCompressedWidth n) mode
    have hBw : fsmBitWidth n = Nat.log 2 n + 1 := rfl
    rw [hBw] at hd
    dsimp only [fsmCompressedCircuit]
    rw [hBw]
    have hmul : (Nat.log 2 n + 1) * (6 * Nat.clog 2 (n + 2) + 14) ≤
        (Nat.log 2 n + 1) * (6 * (Nat.log 2 n + 3) + 14) :=
      Nat.mul_le_mul_left _ (by omega)
    have hexp : (Nat.log 2 n + 1) * (6 * (Nat.log 2 n + 3) + 14) =
        6 * (Nat.log 2 n) ^ 2 + 38 * Nat.log 2 n + 32 := by ring
    omega
  have hd_real : (layeredDepth (fsmCompressedCircuit n (fsmBitWidth n) mode) : ℝ) ≤
      6 * (Nat.log 2 n : ℝ) ^ 2 + 46 * (Nat.log 2 n : ℝ) + 55 := by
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
  calc (layeredDepth (fsmCompressedCircuit n (fsmBitWidth n) mode) : ℝ)
      ≤ 6 * (Nat.log 2 n : ℝ) ^ 2 + 46 * (Nat.log 2 n : ℝ) + 55 := hd_real
    _ ≤ 6 * (c ^ 2 * (Real.log (n : ℝ)) ^ 2) + 46 * (c * (Real.log (n : ℝ)) ^ 2) +
          55 * (Real.log (n : ℝ)) ^ 2 := by linarith
    _ = (6 * c ^ 2 + 46 * c + 55) * (Real.log (n : ℝ)) ^ 2 := by ring

/-- **Headline general-alphabet depth bound (Observations 1 & 3)**: the parallel depth of
`fsmCompressedCircuit n (fsmBitWidth n) mode` is `O((log n)⁴)` (and in fact `O((log n)²)`). -/
theorem fsmCompressed_depth_isBigO_log_pow_four (mode : FSMMode) :
    (fun n : ℕ => (layeredDepth (fsmCompressedCircuit n (fsmBitWidth n) mode) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (Real.log (n : ℝ)) ^ 4) := by
  refine (fsmCompressed_depth_isBigO_log_sq mode).trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_realLog_of_three_le hn
  have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.log (n : ℝ) * Real.log (n : ℝ) := mul_le_mul h1 h1 (by positivity) (by linarith)
      _ = (Real.log (n : ℝ)) ^ 2 := (sq _).symm
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1sq (sq_nonneg _)
    _ = 1 * (Real.log (n : ℝ)) ^ 4 := by ring

/-- **Intrinsic ASAP DAG depth bound (Observations 1 & 3)**: the dependency-graph depth of the
flattened alphabet-compressed quantum FSM circuit is `O((log n)⁴)`. -/
theorem fsmCompressed_asapDepth_isBigO_log_pow_four (mode : FSMMode) :
    (fun n : ℕ => (asapDepth (fsmCompressedCircuit n (fsmBitWidth n) mode).flatten : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (Real.log (n : ℝ)) ^ 4) := by
  refine Asymptotics.IsBigO.trans ?_ (fsmCompressed_depth_isBigO_log_pow_four mode)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hvalid : IsValidLayered (genTotalQubits n (fsmBitWidth n) (genCompressedWidth n))
      (fsmCompressedCircuit n (fsmBitWidth n) mode) := fun L hL =>
    let ⟨hcls, hpw⟩ :=
      fsmGeneralCircuit_isClassicalLayered n (fsmBitWidth n) (genCompressedWidth n) mode L hL
    ⟨fun g hg => (hcls g hg).2, hpw⟩
  exact_mod_cast asapDepth_flatten_le_depth hvalid

/-- **General-alphabet qubit complexity (Observations 1 & 3)**: the total qubit count
`genTotalQubits n (fsmBitWidth n) (genCompressedWidth n)` is `O(n log n)`. -/
theorem fsmCompressed_totalQubits_isBigO :
    (fun n : ℕ => (genTotalQubits n (fsmBitWidth n) (genCompressedWidth n) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 1 / Real.log 2
  have hc : 0 < c := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * c + 20, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_realLog_of_three_le hn
  have hL : (Nat.log 2 n : ℝ) ≤ c * Real.log (n : ℝ) := by
    simpa [c, div_eq_inv_mul] using natLog_le_realLog_div (by omega : 1 ≤ n)
  have hw : genCompressedWidth n ≤ Nat.log 2 n + 2 := genCompressedWidth_le n
  have htot_le : genTotalQubits n (fsmBitWidth n) (genCompressedWidth n) ≤
      6 * n * Nat.log 2 n + 15 * n + 2 * Nat.log 2 n + 6 := by
    have h4 : 4 * (n * genCompressedWidth n) ≤ 4 * (n * (Nat.log 2 n + 2)) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left n hw)
    have hbin : fsmTotalQubits n (fsmBitWidth n) =
        2 * n * Nat.log 2 n + 7 * n + 2 * Nat.log 2 n + 6 := by
      obtain ⟨_, _, _, _, _, hr, ha1, ha2, htot⟩ := fsm_layout_spec n (fsmBitWidth n)
      have hBw : fsmBitWidth n = Nat.log 2 n + 1 := rfl
      rw [htot, ha2, ha1, hr, hBw]; ring
    have hexp : 4 * (n * (Nat.log 2 n + 2)) = 4 * n * Nat.log 2 n + 8 * n := by ring
    have hsum : 6 * n * Nat.log 2 n = 2 * n * Nat.log 2 n + 4 * n * Nat.log 2 n := by ring
    dsimp only [genTotalQubits]
    omega
  have htot_real : (genTotalQubits n (fsmBitWidth n) (genCompressedWidth n) : ℝ) ≤
      6 * (n : ℝ) * (Nat.log 2 n : ℝ) + 15 * (n : ℝ) + 2 * (Nat.log 2 n : ℝ) + 6 := by
    exact_mod_cast htot_le
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog_le_n : (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    have : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
    have : Nat.log 2 n ≤ n := le_trans (le_of_lt this) (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast this
  have h1n : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left h1 hn_pos
  have hnL : (n : ℝ) * (Nat.log 2 n : ℝ) ≤ c * ((n : ℝ) * Real.log (n : ℝ)) := by
    calc (n : ℝ) * (Nat.log 2 n : ℝ) ≤ (n : ℝ) * (c * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL hn_pos
      _ = c * ((n : ℝ) * Real.log (n : ℝ)) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hprod_pos : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hn_pos (by linarith)
  calc (genTotalQubits n (fsmBitWidth n) (genCompressedWidth n) : ℝ)
      ≤ 6 * (n : ℝ) * (Nat.log 2 n : ℝ) + 15 * (n : ℝ) + 2 * (Nat.log 2 n : ℝ) + 6 := htot_real
    _ ≤ 6 * (c * ((n : ℝ) * Real.log (n : ℝ))) + 15 * ((n : ℝ) * Real.log (n : ℝ)) +
          2 * ((n : ℝ) * Real.log (n : ℝ)) + 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
        linarith
    _ ≤ (6 * c + 20) * ((n : ℝ) * Real.log (n : ℝ)) := by linarith

end AlphabetCompressionQuantum

section GeneralWitnesses

/-- **Unconditional intended-domain general-alphabet quantum witness (Example 3 & Fig. 2,
`n = 16, d = 5, B = 3`)**: on the paper's DNA strings `ex3X = "agccatgccaatgcat"` and
`ex3Y = "cgcgataccaattcat"`, measuring the output qubit of `fsmCompressedCircuit` returns `1`
with probability `0` for FPM, `1` for FFM at `j = 7`, `0` for FFM at `j = 1`, and `1` for
SFSC. -/
theorem example3_general_fsm_quantum_witness :
    measureProb
      (Circuit.run
        (toQuantumCircuit (genTotalQubits 16 3 (genCompressedWidth 16))
          (fsmCompressedCircuit 16 3 .fpm))
        (fsmCompressedInitState 16 3 ex3X ex3Y 5))
      (Finset.univ.filter fun z => z (genRFin 16 3 (genCompressedWidth 16)) = true) = 0 ∧
    measureProb
      (Circuit.run
        (toQuantumCircuit (genTotalQubits 16 3 (genCompressedWidth 16))
          (fsmCompressedCircuit 16 3 (.ffm 7)))
        (fsmCompressedInitState 16 3 ex3X ex3Y 5))
      (Finset.univ.filter fun z => z (genRFin 16 3 (genCompressedWidth 16)) = true) = 1 ∧
    measureProb
      (Circuit.run
        (toQuantumCircuit (genTotalQubits 16 3 (genCompressedWidth 16))
          (fsmCompressedCircuit 16 3 (.ffm 1)))
        (fsmCompressedInitState 16 3 ex3X ex3Y 5))
      (Finset.univ.filter fun z => z (genRFin 16 3 (genCompressedWidth 16)) = true) = 0 ∧
    measureProb
      (Circuit.run
        (toQuantumCircuit (genTotalQubits 16 3 (genCompressedWidth 16))
          (fsmCompressedCircuit 16 3 .sfsc))
        (fsmCompressedInitState 16 3 ex3X ex3Y 5))
      (Finset.univ.filter fun z => z (genRFin 16 3 (genCompressedWidth 16)) = true) = 1 := by
  have htrace := example3_fig2_trace
  have hsfsc : SFSC ex3X ex3Y 5 :=
    (fsmAlg_sfsc ex3X ex3Y (d := 5) (B := 3) (by omega) (by decide)).mp htrace.2.2.2.1
  have hffm7 : FFM ex3X ex3Y 7 5 :=
    (fsmAlg_ffm ex3X ex3Y (j := 7) (d := 5) (B := 3) (by omega) (by omega) (by decide)).mp
      htrace.2.2.2.2.1
  have hfpm : ¬ FPM ex3X ex3Y 5 := by
    intro h
    have ht := (fsmAlg_fpm ex3X ex3Y (d := 5) (B := 3) (by omega) (by decide)).mpr h
    rw [htrace.2.2.2.2.2] at ht
    exact Bool.noConfusion ht
  have hffm1 : ¬ FFM ex3X ex3Y 1 5 := by
    intro ⟨_, hm⟩
    have h2 : ex3X ⟨1 + 2, by omega⟩ = ex3Y ⟨1 + 2, by omega⟩ := hm 2 (by omega)
    have hne : ex3X ⟨3, by omega⟩ ≠ ex3Y ⟨3, by omega⟩ := by decide
    exact hne h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (@fsmCompressed_measureProb_fpm 16 3 5 Char _
      (by omega) (by omega) (by decide) ex3X ex3Y (isFalse hfpm)).trans (ite_eq_right hfpm)
  · exact (@fsmCompressed_measureProb_ffm 16 3 7 5 Char _
      (by omega) (by omega) (by omega) (by decide) ex3X ex3Y (isTrue hffm7)).trans
        (ite_eq_left hffm7)
  · exact (@fsmCompressed_measureProb_ffm 16 3 1 5 Char _
      (by omega) (by omega) (by omega) (by decide) ex3X ex3Y (isFalse hffm1)).trans
        (ite_eq_right hffm1)
  · exact (@fsmCompressed_measureProb_sfsc 16 3 5 Char _
      (by omega) (by omega) (by decide) ex3X ex3Y (isTrue hsfsc)).trans (ite_eq_left hsfsc)

end GeneralWitnesses

end Papers.arxiv_2308_11758
