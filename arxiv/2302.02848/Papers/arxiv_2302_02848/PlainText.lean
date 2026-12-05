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

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2302_02848.AmplitudeAmplification
public import Papers.arxiv_2302_02848.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum String Matching in Plain Text (Section 4 & Appendix A)

This module formalizes Section 4 (`main.tex:157–255`) and the plain-text reduction of Appendix A
(`main.tex:541`) of `arXiv:2302.02848`:

- **Algorithm 1 (`alg:quantumPlainText`, `main.tex:192–248`)**:
  Explicit register configuration `PlainTextConfig n m` and reversible gate-by-gate unitary
  implementation (`ptIterPerm`, `ptLoopUnitary`, `ptPrepState`) using QRAM XOR reads, `CX`, `X`,
  Toffoli `CCX`, exact uncomputation of `C_T` and `C_P`, and modular register increments.
- **Lemma 1 (`lemma:PlainTextInvariant`, `main.tex:170–173`)**:
  Exact loop invariant `lemma_plainTextInvariant` and non-cyclic specialization
  `lemma_plainTextInvariant_noncyclic`, together with the cyclic wrap-around boundary
  counterexample (`plainText_wraparound_counterexample`) and sentinel-padding elimination
  (`plainText_padded_exact_iff`).
- **Appendix A (`main.tex:541`)**:
  Power-of-two index-wrapping reduction (`plainText_powerOfTwo_reduction`).
- **Refutations of Theorem 1's single-pass additive-time claim (`main.tex:185–187`)**:
  - `theorem_plainText_naiveGrover_refutation`: decoupled Grover diffusion on register `I` leaves
    flag probability invariant at `1 / 32`, failing `1 - (7/8)^c` for every `c ≥ 1`.
  - `theorem_plainText_singlePass_refutation`: no `T`-independent post-preparation linear isometry
    with zero false positives on `0^{32}` can exceed `1 - (15/16)^c < 1 - (7/8)^c` on `e_0`.
  - `theorem_plainText_singlePass_twoSided_refutation`: even with two-sided error on `c = 6` copies
    (`n = 2^{18}`), no `T`-independent post-processing achieves `> 1 - (7/8)^6` on both inputs.
  - `theorem_plainText_bbbv_query_lower_bound`: direct specialization of
    `Cslib.Quantum.card_sub_two_le` (BBBV) showing `n - 2 ≤ 144 T^2`.
- **Repaired Theorem 1 (Brassard–Høyer–Mosca–Tapp Amplitude Amplification + BBHT)**:
  - `theorem_plainText_repaired_no_match`, `theorem_plainText_repaired_has_match`, and
    `theorem_plainText_repaired_time_bound` (`O(c · |P| · √|T|)` multiplicative time).
-/

public section

namespace Papers.arxiv_2302_02848

open Finset

/-! ### Register Configuration and Reversible Gates for Algorithm 1 -/

/-- Computational-basis configuration of Algorithm 1 (`main.tex:158–165`):
text index register `I`, pattern index register `J`, character qubits `C_T, C_P`,
initial marker `A_{-1}`, and prefix-match ancilla qubits `A_0, ..., A_{m-1}`. -/
@[ext] structure PlainTextConfig (n m : ℕ) where
  /-- Text index register `I ∈ [0, n - 1]`. -/
  regI : Fin n
  /-- Pattern index register `J ∈ [0, m]`. -/
  regJ : Fin (m + 1)
  /-- Current text character qubit `C_T`. -/
  regCT : Bool
  /-- Current pattern character qubit `C_P`. -/
  regCP : Bool
  /-- Auxiliary qubit `A_{-1}` (initialized to `|1⟩`). -/
  regANeg : Bool
  /-- Prefix-match qubits `A_0, ..., A_{m-1}`. -/
  regA : Fin m → Bool
  deriving DecidableEq

/-- Equivalence splitting `PlainTextConfig n m` into its index register `I` and the remaining
registers, used to formalize unitaries acting solely on `I`. -/
def PlainTextConfig.splitRegI (n m : ℕ) :
    PlainTextConfig n m ≃ Fin n × (Fin (m + 1) × Bool × Bool × Bool × (Fin m → Bool)) where
  toFun c := (c.regI, c.regJ, c.regCT, c.regCP, c.regANeg, c.regA)
  invFun | (i, j, ct, cp, an, a) => ⟨i, j, ct, cp, an, a⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n m : ℕ) : Fintype (PlainTextConfig n m) :=
  Fintype.ofEquiv _ (PlainTextConfig.splitRegI n m).symm

/-- Modular increment permutation `x ↦ (x + 1) mod k` on `Fin k` for `0 < k`. -/
def finModSuccPerm {k : ℕ} (hk : 0 < k) : Equiv.Perm (Fin k) where
  toFun x := ⟨(x.val + 1) % k, Nat.mod_lt _ hk⟩
  invFun x := ⟨(x.val + k - 1) % k, Nat.mod_lt _ hk⟩
  left_inv x := by
    apply Fin.ext
    dsimp
    by_cases hx : x.val + 1 < k
    · rw [Nat.mod_eq_of_lt hx, show x.val + 1 + k - 1 = x.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    · have hxeq : x.val + 1 = k := by omega
      rw [hxeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv x := by
    apply Fin.ext
    dsimp
    rw [Nat.mod_add_mod, show x.val + k - 1 + 1 = x.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- Value of the modular increment permutation `finModSuccPerm`. -/
@[simp] theorem finModSuccPerm_val {k : ℕ} (hk : 0 < k) (x : Fin k) :
    (finModSuccPerm hk x).val = (x.val + 1) % k := by
  rfl

/-- QRAM XOR read of `T[I]` into `C_T` (`main.tex:214`). -/
def ptReadT {n m : ℕ} (T : Fin n → Bool) : Equiv.Perm (PlainTextConfig n m) where
  toFun c := { c with regCT := c.regCT ^^ T c.regI }
  invFun c := { c with regCT := c.regCT ^^ T c.regI }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- QRAM XOR read of `P[J]` into `C_P` when `J < m` (`main.tex:214`). -/
def ptReadP {n m : ℕ} (P : Fin m → Bool) : Equiv.Perm (PlainTextConfig n m) where
  toFun c :=
    { c with regCP := c.regCP ^^ (if h : c.regJ.val < m then P ⟨c.regJ.val, h⟩ else false) }
  invFun c :=
    { c with regCP := c.regCP ^^ (if h : c.regJ.val < m then P ⟨c.regJ.val, h⟩ else false) }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- `CX` gate with control `C_T` and target `C_P` (`main.tex:218`). -/
def ptCX (n m : ℕ) : Equiv.Perm (PlainTextConfig n m) where
  toFun c := { c with regCP := c.regCP ^^ c.regCT }
  invFun c := { c with regCP := c.regCP ^^ c.regCT }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- `X` gate on `C_P` (`main.tex:222`). -/
def ptXCP (n m : ℕ) : Equiv.Perm (PlainTextConfig n m) where
  toFun c := { c with regCP := !c.regCP }
  invFun c := { c with regCP := !c.regCP }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- Toffoli gate `CCX` with controls `C_P` and `A_{j-1}` and target `A_j` (`main.tex:226`). -/
def ptToffoliA {n m : ℕ} (j : Fin m) : Equiv.Perm (PlainTextConfig n m) where
  toFun c :=
    let prev := if j.val = 0 then c.regANeg else c.regA ⟨j.val - 1, by omega⟩
    { c with regA := Function.update c.regA j (c.regA j ^^ (c.regCP && prev)) }
  invFun c :=
    let prev := if j.val = 0 then c.regANeg else c.regA ⟨j.val - 1, by omega⟩
    { c with regA := Function.update c.regA j (c.regA j ^^ (c.regCP && prev)) }
  left_inv c := by
    ext k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · by_cases hjk : k = j
      · subst hjk
        by_cases hj0 : k.val = 0
        · simp [hj0]
        · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ k := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hj0, Function.update, hne]
      · simp [Function.update, hjk]
  right_inv c := by
    ext k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · by_cases hjk : k = j
      · subst hjk
        by_cases hj0 : k.val = 0
        · simp [hj0]
        · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ k := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hj0, Function.update, hne]
      · simp [Function.update, hjk]

/-- Modular increment of register `I` (`main.tex:165, 238`). -/
def ptIncI {n m : ℕ} (hn : 0 < n) : Equiv.Perm (PlainTextConfig n m) where
  toFun c := { c with regI := finModSuccPerm hn c.regI }
  invFun c := { c with regI := (finModSuccPerm hn).symm c.regI }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- Modular increment of register `J` (`main.tex:238`). -/
def ptIncJ (n m : ℕ) : Equiv.Perm (PlainTextConfig n m) where
  toFun c := { c with regJ := finModSuccPerm (Nat.succ_pos m) c.regJ }
  invFun c := { c with regJ := (finModSuccPerm (Nat.succ_pos m)).symm c.regJ }
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

/-- One full iteration `j` of Algorithm 1's `for m times` loop (`main.tex:212–239`), composed of
11 reversible Word-QRAM operations (2 QRAM reads, `CX`, `X`, `CCX`, 4 uncomputations, and 2
increments). -/
def ptIterPerm {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool) (j : Fin m) :
    Equiv.Perm (PlainTextConfig n m) :=
  ptIncJ n m * ptIncI hn * ptReadT T * ptReadP P * ptCX n m * ptXCP n m *
    ptToffoliA j * ptXCP n m * ptCX n m * ptReadP P * ptReadT T

/-- First `k` iterations (`0 ≤ k ≤ m`) of Algorithm 1's `for` loop. -/
def ptLoopPerm {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool) :
    (k : ℕ) → k ≤ m → Equiv.Perm (PlainTextConfig n m)
  | 0, _ => 1
  | k + 1, hk => ptIterPerm hn T P ⟨k, hk⟩ * ptLoopPerm hn T P k (by omega)

/-- Unitary operator for the first `k` iterations of Algorithm 1. -/
noncomputable def ptLoopUnitary {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool)
    (k : ℕ) (hk : k ≤ m) :
    EuclideanSpace ℂ (PlainTextConfig n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (PlainTextConfig n m) :=
  permUnitary (ptLoopPerm hn T P k hk)

/-- Initial branch basis state `|i⟩_I |0⟩_J |0⟩_{C_T} |0⟩_{C_P} |1⟩_{A_{-1}} |0⟩_A` after
applying `H^{⊗ log n}` to register `I` (`main.tex:199–209`). -/
def ptInitConfig {n m : ℕ} (i : Fin n) : PlainTextConfig n m where
  regI := i
  regJ := 0
  regCT := false
  regCP := false
  regANeg := true
  regA := fun _ ↦ false

theorem ptInitConfig_injective (n m : ℕ) :
    Function.Injective (ptInitConfig (n := n) (m := m)) := by
  intro i₁ i₂ h
  exact congrArg PlainTextConfig.regI h

/-- Initial uniform superposition state of Algorithm 1 after `H^{⊗ log n}` on register `I`. -/
noncomputable def ptInitState (n m : ℕ) : EuclideanSpace ℂ (PlainTextConfig n m) :=
  uniformBranchState (ptInitConfig (n := n) (m := m))

/-- Classical branch configuration reached from `ptInitConfig i` after `k` iterations. -/
def ptBranchAfter {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool)
    (k : ℕ) (hk : k ≤ m) (i : Fin n) : PlainTextConfig n m :=
  ptLoopPerm hn T P k hk (ptInitConfig i)

/-- Quantum state of Algorithm 1 after `k` iterations of the `for` loop. -/
noncomputable def ptStateAfter {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool)
    (k : ℕ) (hk : k ≤ m) : EuclideanSpace ℂ (PlainTextConfig n m) :=
  ptLoopUnitary hn T P k hk (ptInitState n m)

/-- Final prepared quantum state of Algorithm 1 after all `m` iterations of the `for` loop
(immediately before the Grover step at `main.tex:242`). -/
noncomputable def ptPrepState {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool) :
    EuclideanSpace ℂ (PlainTextConfig n m) :=
  ptStateAfter hn T P m le_rfl

/-- `ptStateAfter` is the equal superposition over `ptBranchAfter`. -/
theorem ptStateAfter_eq_uniformBranchState {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool)
    (P : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    ptStateAfter hn T P k hk = uniformBranchState (ptBranchAfter hn T P k hk) := by
  exact permUnitary_uniformBranchState (ptLoopPerm hn T P k hk) ptInitConfig

/-- The branch encoding `ptBranchAfter` is injective on `Fin n`. -/
theorem ptBranchAfter_injective {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool)
    (k : ℕ) (hk : k ≤ m) :
    Function.Injective (ptBranchAfter hn T P k hk) :=
  (ptLoopPerm hn T P k hk).injective.comp (ptInitConfig_injective n m)

/-- Exact Word-QRAM operation count of one pass of Algorithm 1's state preparation
(`1` Hadamard preparation on `I` plus `11` primitive operations per iteration). -/
def ptPrepOpCount (m : ℕ) : ℕ := 11 * m + 1

/-! ### Lemma 1: Plain-Text Loop Invariant (`lemma:PlainTextInvariant`, `main.tex:170–173`) -/

private theorem bool_not_xor_eq_decide_eq (a b : Bool) : (!(b ^^ a)) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Exact action of one iteration `ptIterPerm` on any cleanly-uncomputed configuration. -/
private theorem ptIterPerm_apply_clean {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool)
    (j : Fin m) (c : PlainTextConfig n m)
    (hCT : c.regCT = false) (hCP : c.regCP = false) (hJ : c.regJ.val = j.val) :
    ptIterPerm hn T P j c =
      { regI := finModSuccPerm hn c.regI
        regJ := finModSuccPerm (Nat.succ_pos m) c.regJ
        regCT := false
        regCP := false
        regANeg := c.regANeg
        regA := Function.update c.regA j
          (c.regA j ^^ (decide (T c.regI = P j) &&
            (if j.val = 0 then c.regANeg else c.regA ⟨j.val - 1, by omega⟩))) } := by
  have hjlt : c.regJ.val < m := by omega
  have hPj : P ⟨c.regJ.val, hjlt⟩ = P j := congrArg P (Fin.ext hJ)
  simp only [ptIterPerm, Equiv.Perm.mul_apply, ptReadT, ptReadP, ptCX, ptXCP, ptToffoliA,
    ptIncI, ptIncJ, Equiv.coe_fn_mk, hCT, hCP, hjlt, ↓reduceDIte, hPj, Bool.false_xor]
  ext k
  · rfl
  · rfl
  · simp
  · simp
  · rfl
  · simp only [bool_not_xor_eq_decide_eq]

/-- **Lemma 1 (`lemma:PlainTextInvariant`, `main.tex:170–173`)**:
after `k ≤ m` iterations of Algorithm 1's `for` loop, in every branch `i : Fin n`:
- `C_T` and `C_P` are cleanly uncomputed to `false`;
- `A_{-1} = true`, `I = (i + k) mod n`, and `J = k`;
- for every `j < k`, qubit `A_j` is `true` iff `HasCyclicPrefixMatch hn T P i j`, and for `j ≥ k`,
  `A_j = false`. -/
theorem lemma_plainTextInvariant {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool) (P : Fin m → Bool)
    (k : ℕ) (hk : k ≤ m) (i : Fin n) :
    let cfg := ptBranchAfter hn T P k hk i
    cfg.regCT = false ∧ cfg.regCP = false ∧ cfg.regANeg = true ∧
      cfg.regI.val = (i.val + k) % n ∧ cfg.regJ.val = k ∧
      (∀ (j : Fin m), j.val < k → (cfg.regA j = true ↔ HasCyclicPrefixMatch hn T P i j.val)) ∧
      (∀ (j : Fin m), k ≤ j.val → cfg.regA j = false) := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, fun _ _ ↦ rfl⟩
    · simp [ptBranchAfter, ptLoopPerm, ptInitConfig, Nat.mod_eq_of_lt i.isLt]
    · intro j hj; omega
  | succ k ih =>
    obtain ⟨hCT, hCP, hANeg, hI, hJ, hlt, hge⟩ := ih (by omega)
    have hstep : ptBranchAfter hn T P (k + 1) hk i =
        ptIterPerm hn T P ⟨k, hk⟩ (ptBranchAfter hn T P k (by omega) i) := rfl
    rw [hstep, ptIterPerm_apply_clean hn T P ⟨k, hk⟩ _ hCT hCP hJ]
    refine ⟨rfl, rfl, hANeg, ?_, ?_, ?_, ?_⟩
    · simp only [finModSuccPerm, Equiv.coe_fn_mk, hI]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    · simp only [finModSuccPerm, Equiv.coe_fn_mk, hJ]
      exact Nat.mod_eq_of_lt (by omega)
    · intro j hj
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        have hA0 : (ptBranchAfter hn T P k (by omega) i).regA ⟨k, hk⟩ = false :=
          hge ⟨k, hk⟩ le_rfl
        simp only [Function.update_self, hA0, Bool.false_xor, Bool.and_eq_true, decide_eq_true_eq]
        have hTidx : (ptBranchAfter hn T P k (by omega) i).regI =
            ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ := Fin.ext hI
        rw [hTidx]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, hANeg, and_true, hasCyclicPrefixMatch_iff]
          constructor
          · intro h0 r hr _
            have hr0 : r = 0 := by omega
            subst hr0
            exact h0
          · intro hmatch
            exact hmatch 0 le_rfl hk
        · simp only [hk0, ↓reduceIte]
          rw [hlt ⟨k - 1, by omega⟩ (by dsimp; omega), hasCyclicPrefixMatch_iff,
            hasCyclicPrefixMatch_iff]
          constructor
          · rintro ⟨hchar, hprev⟩ r hr hrm
            by_cases hrk : r < k
            · exact hprev r (by dsimp; omega) hrm
            · have hreq : r = k := by omega
              subst hreq
              exact hchar
          · intro hmatch
            refine ⟨hmatch k le_rfl hk, fun r hr hrm ↦ hmatch r (by dsimp at hr; omega) hrm⟩
      · have hjlt : j.val < k := by
          have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          omega
        simp only [Function.update_of_ne hjk]
        exact hlt j hjlt
    · intro j hj
      have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp only [Function.update_of_ne hne]
      exact hge j (by omega)

/-- Non-cyclic specialization of Lemma 1 (`main.tex:172`): when `i + j < n`, after iteration `j`
(i.e. `j + 1` iterations), qubit `A_j` in branch `i` is `true` iff `T[i..i+j] = P[0..j]`. -/
theorem lemma_plainTextInvariant_noncyclic {n m : ℕ} (hn : 0 < n) (T : Fin n → Bool)
    (P : Fin m → Bool) (j : Fin m) (i : Fin n) (hbound : i.val + j.val < n) :
    (ptBranchAfter hn T P (j.val + 1) j.isLt i).regA j = true ↔
      HasPrefixMatchFin T P i.val j.val := by
  have hinv := (lemma_plainTextInvariant hn T P (j.val + 1) j.isLt i).2.2.2.2.2.1 j (by omega)
  exact hinv.trans (hasCyclicPrefixMatch_iff_hasPrefixMatchFin hn T P i j.val hbound)

/-- Flag characterization after all `m` iterations (`0 < m`): qubit `A_{m-1}` in branch `i` is
`true` iff `HasCyclicMatch hn T P i`. -/
theorem ptBranchAfter_flag_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (T : Fin n → Bool) (P : Fin m → Bool) (i : Fin n) :
    (ptBranchAfter hn T P m le_rfl i).regA ⟨m - 1, by omega⟩ = true ↔
      HasCyclicMatch hn T P i := by
  have hinv := (lemma_plainTextInvariant hn T P m le_rfl i).2.2.2.2.2.1 ⟨m - 1, by omega⟩
    (by dsimp; omega)
  exact hinv.trans (hasCyclicPrefixMatch_last_iff hn hm T P i)

/-- **Wrap-around boundary counterexample**: on `T = [false, true]` and `P = [true, false]`
(`n = 2, m = 2`), Algorithm 1's modulo-`n` increment sets `A_1 = true` in branch `i = 1` even
though `P` is not a contiguous non-cyclic substring of `T`. -/
theorem plainText_wraparound_counterexample :
    let T : Fin 2 → Bool := ![false, true]
    let P : Fin 2 → Bool := ![true, false]
    (ptBranchAfter (by decide : 0 < 2) T P 2 le_rfl ⟨1, by decide⟩).regA ⟨1, by decide⟩ = true ∧
      ¬ ∃ i, HasExactMatchFin T P i := by
  intro T P
  refine ⟨?_, ?_⟩
  · rw [ptBranchAfter_flag_iff (by decide : 0 < 2) (by decide : 0 < 2), hasCyclicMatch_iff]
    intro r
    fin_cases r <;> rfl
  · rintro ⟨i, hmatch⟩
    rw [hasExactMatchFin_iff] at hmatch
    obtain ⟨hi, hchar⟩ := hmatch
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 := hchar ⟨0, by decide⟩
    simp [T, P] at h0

/-- **Sentinel padding eliminates wrap-around**: appending `m` copies of `none` to a text
over `Option α` makes cyclic matching of `some ∘ P` coincide identically with exact non-cyclic
substring matching. -/
theorem plainText_padded_exact_iff {α : Type*} {n m : ℕ} (hm : 0 < m)
    (T : Fin n → α) (P : Fin m → α) :
    let Tpad : Fin (n + m) → Option α :=
      fun k ↦ if h : k.val < n then some (T ⟨k.val, h⟩) else none
    let Ppad : Fin m → Option α := fun j ↦ some (P j)
    (∃ i : Fin (n + m), HasCyclicMatch (by omega : 0 < n + m) Tpad Ppad i) ↔
      ∃ i : ℕ, HasExactMatchFin T P i := by
  intro Tpad Ppad
  constructor
  · rintro ⟨i, hcyc⟩
    rw [hasCyclicMatch_iff] at hcyc
    have hib : i.val + m ≤ n := by
      by_contra hgt
      have hbad : ∃ r : Fin m, ¬ ((i.val + r.val) % (n + m) < n) := by
        by_cases hi_lt : i.val < n
        · refine ⟨⟨n - i.val, by omega⟩, ?_⟩
          have hmod : (i.val + (n - i.val)) % (n + m) = n := by
            rw [Nat.add_sub_of_le (le_of_lt hi_lt), Nat.mod_eq_of_lt (by omega)]
          dsimp
          omega
        · refine ⟨⟨0, hm⟩, ?_⟩
          dsimp
          rw [Nat.mod_eq_of_lt i.isLt]
          exact hi_lt
      obtain ⟨r, hr⟩ := hbad
      have heq := hcyc r
      simp only [Tpad, Ppad, hr, ↓reduceDIte] at heq
      cases heq
    refine ⟨i.val, (hasExactMatchFin_iff T P i.val).mpr ⟨hib, fun r ↦ ?_⟩⟩
    have heq := hcyc r
    have hmod : (i.val + r.val) % (n + m) = i.val + r.val := Nat.mod_eq_of_lt (by omega)
    have hlt : (i.val + r.val) % (n + m) < n := by rw [hmod]; omega
    simp only [Tpad, Ppad, hlt, ↓reduceDIte] at heq
    have hfin : (⟨(i.val + r.val) % (n + m), hlt⟩ : Fin n) = ⟨i.val + r.val, by omega⟩ :=
      Fin.ext hmod
    rw [hfin] at heq
    exact Option.some.inj heq
  · rintro ⟨i, hmatch⟩
    rw [hasExactMatchFin_iff] at hmatch
    obtain ⟨hib, hexact⟩ := hmatch
    refine ⟨⟨i, by omega⟩, (hasCyclicMatch_iff _ _ _ _).mpr fun r ↦ ?_⟩
    have hmod : (i + r.val) % (n + m) = i + r.val := Nat.mod_eq_of_lt (by omega)
    have hlt : (i + r.val) % (n + m) < n := by rw [hmod]; omega
    simp only [Tpad, Ppad, hlt, ↓reduceDIte]
    congr 1
    have hfin : (⟨(i + r.val) % (n + m), hlt⟩ : Fin n) = ⟨i + r.val, by omega⟩ := Fin.ext hmod
    rw [hfin]
    exact hexact r

/-! ### Appendix A: Plain-Text Power-of-Two Reduction (`main.tex:541`) -/

/-- **Appendix A plain-text reduction (`main.tex:541`)**: lifting register `I` to a power-of-two
superposition of size `2^x ≥ n` via `i' ↦ i' mod n` preserves the existence of a match. -/
theorem plainText_powerOfTwo_reduction {α : Type*} {n m x : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ x)
    (T : Fin n → α) (P : Fin m → α) :
    (∃ i' : Fin (2 ^ x), HasCyclicMatch hn T P ⟨i'.val % n, Nat.mod_lt _ hn⟩) ↔
      ∃ i : Fin n, HasCyclicMatch hn T P i := by
  constructor
  · rintro ⟨i', h⟩
    exact ⟨⟨i'.val % n, Nat.mod_lt _ hn⟩, h⟩
  · rintro ⟨i, h⟩
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, ?_⟩
    simpa [Nat.mod_eq_of_lt i.isLt] using h

/-! ### Refutations of Theorem 1's Single-Pass Additive-Time Claim (`main.tex:185–187`) -/

/-- All-zero binary text of length `n`. -/
def ptZeroText (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Binary text of length `n` with a single `true` at index `0`. -/
def ptSingleOneText (n : ℕ) : Fin n → Bool := fun i ↦ decide (i.val = 0)

/-- Length-2 binary pattern `[true, false]`. -/
def ptPatternTwo : Fin 2 → Bool := ![true, false]

/-- `ptPatternTwo` has no cyclic match in `ptZeroText n`. -/
theorem not_hasCyclicMatch_ptZeroText {n : ℕ} (hn : 0 < n) :
    ¬ ∃ i : Fin n, HasCyclicMatch hn (ptZeroText n) ptPatternTwo i := by
  rintro ⟨i, hi⟩
  rw [hasCyclicMatch_iff] at hi
  have h0 := hi ⟨0, by decide⟩
  simp [ptZeroText, ptPatternTwo] at h0

/-- For `n ≥ 2`, `ptPatternTwo` matches `ptSingleOneText n` at index `i = 0` and nowhere else. -/
theorem hasCyclicMatch_ptSingleOneText_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    HasCyclicMatch (by omega : 0 < n) (ptSingleOneText n) ptPatternTwo i ↔ i.val = 0 := by
  rw [hasCyclicMatch_iff]
  constructor
  · intro hi
    have h0 := hi ⟨0, by decide⟩
    simpa [ptSingleOneText, ptPatternTwo, Nat.mod_eq_of_lt i.isLt] using h0
  · intro hi0 r
    fin_cases r
    · simp [ptSingleOneText, ptPatternTwo, hi0]
    · simp [ptSingleOneText, ptPatternTwo, hi0, Nat.mod_eq_of_lt (by omega : 1 < n)]

/-- For `n ≥ 2` and every branch `i ≠ 0`, `ptBranchAfter` produces the exact same basis
configuration on `ptZeroText n` and `ptSingleOneText n` for `ptPatternTwo`. -/
theorem ptBranchAfter_agree_ne_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (hi : i ≠ ⟨0, by omega⟩) :
    ptBranchAfter (by omega : 0 < n) (ptSingleOneText n) ptPatternTwo 2 le_rfl i =
      ptBranchAfter (by omega : 0 < n) (ptZeroText n) ptPatternTwo 2 le_rfl i := by
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have h1 := lemma_plainTextInvariant (by omega : 0 < n) (ptSingleOneText n) ptPatternTwo 2 le_rfl i
  have h0 := lemma_plainTextInvariant (by omega : 0 < n) (ptZeroText n) ptPatternTwo 2 le_rfl i
  ext j
  · exact h1.2.2.2.1.trans h0.2.2.2.1.symm
  · exact h1.2.2.2.2.1.trans h0.2.2.2.2.1.symm
  · exact h1.1.trans h0.1.symm
  · exact h1.2.1.trans h0.2.1.symm
  · exact h1.2.2.1.trans h0.2.2.1.symm
  · rw [Bool.eq_iff_iff, h1.2.2.2.2.2.1 j j.isLt, h0.2.2.2.2.2.1 j j.isLt,
      hasCyclicPrefixMatch_iff, hasCyclicPrefixMatch_iff]
    constructor
    · intro hmatch
      have hm0 := hmatch 0 (Nat.zero_le _) (by decide)
      have h0 : i.val = 0 := by
        simpa [ptSingleOneText, ptPatternTwo, Nat.mod_eq_of_lt i.isLt] using hm0
      exact absurd h0 hi0
    · intro hmatch
      have hm0 := hmatch 0 (Nat.zero_le _) (by decide)
      simp [ptZeroText, ptPatternTwo] at hm0

/-- Exact Hilbert-space squared distance `2 / n` between Algorithm 1's prepared states on
`ptSingleOneText n` and `ptZeroText n` with `ptPatternTwo`. -/
theorem norm_sq_sub_ptPrepState {n : ℕ} (hn : 2 ≤ n) :
    ‖ptPrepState (by omega : 0 < n) (ptSingleOneText n) ptPatternTwo -
        ptPrepState (by omega : 0 < n) (ptZeroText n) ptPatternTwo‖ ^ 2 =
      2 / (n : ℝ) := by
  rw [ptPrepState, ptPrepState, ptStateAfter_eq_uniformBranchState,
    ptStateAfter_eq_uniformBranchState]
  refine norm_sq_sub_uniformBranchState_of_agree_except_one (j₀ := ⟨0, by omega⟩)
    (fun j hj ↦ ptBranchAfter_agree_ne_zero hn j hj) ?_
  intro heq
  have h1 : (ptBranchAfter (by omega : 0 < n) (ptSingleOneText n) ptPatternTwo 2 le_rfl
      ⟨0, by omega⟩).regA ⟨1, by decide⟩ = true := by
    rw [ptBranchAfter_flag_iff (by omega) (by decide), hasCyclicMatch_ptSingleOneText_iff hn]
  have h0 : (ptBranchAfter (by omega : 0 < n) (ptZeroText n) ptPatternTwo 2 le_rfl
      ⟨0, by omega⟩).regA ⟨1, by decide⟩ = false := by
    rw [Bool.eq_false_iff]
    intro ht
    rw [ptBranchAfter_flag_iff (by omega) (by decide)] at ht
    exact not_hasCyclicMatch_ptZeroText (by omega) ⟨⟨0, by omega⟩, ht⟩
  have hflag := congrArg (fun c : PlainTextConfig n 2 ↦ c.regA ⟨1, by decide⟩) heq
  rw [h1, h0] at hflag
  exact Bool.noConfusion hflag

/-- **Refutation of Theorem 1 under decoupled Grover post-processing (`main.tex:185–187, 243`)**:
on binary text `ptSingleOneText 32` (`|T| = 32 = 2^5`) and binary pattern `ptPatternTwo`
(`|P| = 2`), iterating any decoupled Grover operator `D ∘ S_{A_1}` whose diffusion `D` acts only on
register `I` (e.g. `D_I ⊗ I`) preserves the measurement probability of `A_1 = true` at `1 / 32` for
every iteration count `k`, so `c` independent trials succeed with probability
`1 - (31 / 32)^c < 1 - (7 / 8)^c` for every `c ≥ 1`. -/
theorem theorem_plainText_naiveGrover_refutation
    (U_I : EuclideanSpace ℂ (Fin 32) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 32))
    (k : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    let e := PlainTextConfig.splitRegI 32 2
    let D : EuclideanSpace ℂ (PlainTextConfig 32 2) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (PlainTextConfig 32 2) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
        ((actOnFst U_I).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm)
    let marked : PlainTextConfig 32 2 → Bool := fun cfg ↦ cfg.regA ⟨1, by decide⟩
    let ψ := ptPrepState (by decide : 0 < 32) (ptSingleOneText 32) ptPatternTwo
    let p := Cslib.Quantum.measureProb (((phaseFlip marked).trans D)^[k] ψ)
      (univ.filter fun cfg ↦ marked cfg = true)
    p = 1 / 32 ∧ repeatedSuccessProb p c < 1 - (7 / 8 : ℝ) ^ c := by
  intro e D marked ψ p
  have hD : ∀ φ : EuclideanSpace ℂ (PlainTextConfig 32 2),
      Cslib.Quantum.measureProb (D φ) (univ.filter fun cfg ↦ marked cfg = true) =
        Cslib.Quantum.measureProb φ (univ.filter fun cfg ↦ marked cfg = true) := by
    intro φ
    have hmap : ∀ (χ : EuclideanSpace ℂ (PlainTextConfig 32 2)),
        Cslib.Quantum.measureProb χ (univ.filter fun cfg ↦ marked cfg = true) =
          Cslib.Quantum.measureProb (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e χ)
            (univ.filter fun q ↦ q.2.2.2.2.2 ⟨1, by decide⟩ = true) := by
      intro χ
      rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
      refine Finset.sum_nbij' (fun cfg ↦ e cfg) (fun q ↦ e.symm q) ?_ ?_ ?_ ?_ ?_
      · intro cfg hcfg
        simpa [e, PlainTextConfig.splitRegI, marked] using hcfg
      · intro q hq
        simpa [e, PlainTextConfig.splitRegI, marked] using hq
      · intro cfg _; exact e.symm_apply_apply cfg
      · intro q _; exact e.apply_symm_apply q
      · intro cfg _
        simp [LinearIsometryEquiv.piLpCongrLeft]
    rw [hmap (D φ), hmap φ]
    have hcancel : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (D φ) =
        actOnFst U_I (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e φ) := by
      dsimp only [D]
      exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).apply_symm_apply _
    rw [hcancel]
    exact measureProb_actOnFst_snd_invariant U_I _
      (fun r : Fin 3 × Bool × Bool × Bool × (Fin 2 → Bool) ↦ r.2.2.2.2 ⟨1, by decide⟩)
  have hp_eq : p = Cslib.Quantum.measureProb ψ (univ.filter fun cfg ↦ marked cfg = true) :=
    measureProb_decoupled_grover_invariant marked D hD ψ k
  have hp_val : p = 1 / 32 := by
    rw [hp_eq, show ψ = uniformBranchState (ptBranchAfter (by decide : 0 < 32)
        (ptSingleOneText 32) ptPatternTwo 2 le_rfl) from
        ptStateAfter_eq_uniformBranchState _ _ _ _ _,
      measureProb_uniformBranchState (ptBranchAfter_injective _ _ _ _ _)]
    have hfilt : (univ.filter fun j : Fin 32 ↦
        ptBranchAfter (by decide : 0 < 32) (ptSingleOneText 32) ptPatternTwo 2 le_rfl j ∈
          univ.filter fun cfg ↦ marked cfg = true) = {⟨0, by decide⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, marked, Fin.ext_iff]
      rw [ptBranchAfter_flag_iff (by decide : 0 < 32) (by decide : 0 < 2),
        hasCyclicMatch_ptSingleOneText_iff (by decide : 2 ≤ 32)]
    rw [hfilt, card_singleton]
    norm_num
  exact ⟨hp_val, repeatedSuccessProb_lt_one_sub_seven_eighths_pow hc (by rw [hp_val]; norm_num)⟩

/-- **Universal one-sided refutation of Theorem 1's single-pass architecture (`main.tex:185–187`)**:
for ANY `T`-independent post-preparation linear isometry `V` and ANY accepting measurement set `S`
returning `no` with probability `1` on `ptZeroText 32` (zero false positives), the single-trial
acceptance probability on `ptSingleOneText 32` is at most `1 / 16`, so `c` independent trials
succeed with probability strictly less than `1 - (7 / 8)^c` for every `c ≥ 1`. -/
theorem theorem_plainText_singlePass_refutation {κ : Type*} [Fintype κ]
    (V : EuclideanSpace ℂ (PlainTextConfig 32 2) →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (S : Finset κ)
    (hzero : Cslib.Quantum.measureProb
      (V (ptPrepState (by decide : 0 < 32) (ptZeroText 32) ptPatternTwo)) S = 0)
    {c : ℕ} (hc : 1 ≤ c) :
    let p := Cslib.Quantum.measureProb
      (V (ptPrepState (by decide : 0 < 32) (ptSingleOneText 32) ptPatternTwo)) S
    p ≤ 1 / 16 ∧ repeatedSuccessProb p c < 1 - (7 / 8 : ℝ) ^ c := by
  intro p
  have hle : p ≤ 1 / 16 := by
    have h1 := measureProb_le_norm_sq_sub_of_zero V
      (ψ₁ := ptPrepState (by decide : 0 < 32) (ptSingleOneText 32) ptPatternTwo) hzero
    rw [norm_sq_sub_ptPrepState (by decide : 2 ≤ 32)] at h1
    linarith
  exact ⟨hle, repeatedSuccessProb_lt_one_sub_seven_eighths_pow hc (by linarith)⟩

/-- **Universal two-sided refutation of Theorem 1's single-pass architecture (`main.tex:185–187`)**:
even allowing arbitrary entangled post-processing `V` and two-sided error on `c = 6` copies of
Algorithm 1's single-pass prepared state (`n = 2^{18}`, `P = ptPatternTwo`), `V` cannot
simultaneously accept `ptSingleOneText (2^18)` with probability `> 1 - (7/8)^6` and reject
`ptZeroText (2^18)` with probability `> 1 - (7/8)^6`. -/
theorem theorem_plainText_singlePass_twoSided_refutation {κ : Type*} [Fintype κ]
    (V : EuclideanSpace ℂ (Fin 6 → PlainTextConfig (2 ^ 18) 2) →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (S : Finset κ) :
    let ψ₀ := ptPrepState (by positivity : 0 < 2 ^ 18) (ptZeroText (2 ^ 18)) ptPatternTwo
    let ψ₁ := ptPrepState (by positivity : 0 < 2 ^ 18) (ptSingleOneText (2 ^ 18)) ptPatternTwo
    ¬ (1 - (7 / 8 : ℝ) ^ 6 < Cslib.Quantum.measureProb (V (tensorPow ψ₁ 6)) S ∧
        Cslib.Quantum.measureProb (V (tensorPow ψ₀ 6)) S < (7 / 8 : ℝ) ^ 6) := by
  intro ψ₀ ψ₁ ⟨hacc, hrej⟩
  have hn0 : ‖ψ₀‖ = 1 := by
    rw [show ψ₀ = uniformBranchState _ from ptStateAfter_eq_uniformBranchState _ _ _ _ _]
    exact norm_uniformBranchState (by positivity) (ptBranchAfter_injective _ _ _ _ _)
  have hn1 : ‖ψ₁‖ = 1 := by
    rw [show ψ₁ = uniformBranchState _ from ptStateAfter_eq_uniformBranchState _ _ _ _ _]
    exact norm_uniformBranchState (by positivity) (ptBranchAfter_injective _ _ _ _ _)
  have hgap := abs_measureProb_tensorPow_sub_le V hn0 hn1 S
  have hdist_sq : ‖ψ₁ - ψ₀‖ ^ 2 = 2 / ((2 ^ 18 : ℕ) : ℝ) :=
    norm_sq_sub_ptPrepState (by norm_num : 2 ≤ 2 ^ 18)
  have hdist : ‖ψ₁ - ψ₀‖ ≤ 1 / 256 := by
    have hsq : ‖ψ₁ - ψ₀‖ ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [hdist_sq]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have habs_le : Cslib.Quantum.measureProb (V (tensorPow ψ₁ 6)) S -
      Cslib.Quantum.measureProb (V (tensorPow ψ₀ 6)) S ≤ 12 / 256 := by
    have h1 := (abs_le.mp hgap).2
    norm_num at h1 ⊢
    linarith
  norm_num at hacc hrej habs_le
  linarith

/-- **BBBV query lower bound for plain-text matching (`|P| = 1`, reusing
`Cslib.Quantum.card_sub_two_le`)**: any `T`-query quantum algorithm finding a unique `1` in a
binary text of length `n` with probability at least `2 / 3` satisfies `n - 2 ≤ 144 T^2`. -/
theorem theorem_plainText_bbbv_query_lower_bound {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    {ψ₀ : Cslib.Quantum.State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin n, 2 / 3 ≤ Cslib.Quantum.regProb
      (Cslib.Quantum.run U ψ₀ (Cslib.Quantum.marked z) T) z) :
    (n : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 :=
  Cslib.Quantum.card_sub_two_le U hψ₀ T hsucc

/-! ### Repaired Theorem 1: Genuine Amplitude Amplification + BBHT (`O(c |P| √|T|)`) -/

/-- Flag predicate testing whether `A_{m-1} = true` in a `PlainTextConfig n m`. -/
def ptMarked {n m : ℕ} (hm : 0 < m) (cfg : PlainTextConfig n m) : Bool :=
  cfg.regA ⟨m - 1, by omega⟩

/-- **Repaired Theorem 1 (No-match case)**: when `P` has no cyclic match in `T`, genuine
amplitude amplification (`reflectAbout (ptPrepState ...) ∘ phaseFlip (ptMarked hm)`) with BBHT
random iteration count returns `no` with probability `1` (acceptance probability `0`). -/
theorem theorem_plainText_repaired_no_match {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (T : Fin n → Bool) (P : Fin m → Bool)
    (hnone : ¬ ∃ i : Fin n, HasCyclicMatch hn T P i) (c : ℕ) :
    repeatedSuccessProb
      (bbhtSingleTrialProb (ptPrepState hn T P) (ptMarked hm) (Nat.sqrt n + 1)) c = 0 := by
  rw [ptPrepState, ptStateAfter_eq_uniformBranchState, bbhtSingleTrialProb_eq_zero_of_none hn
    (ptBranchAfter_injective hn T P m le_rfl)]
  · exact repeatedSuccessProb_zero c
  · intro i
    rw [ptMarked, Bool.eq_false_iff]
    intro ht
    exact hnone ⟨i, (ptBranchAfter_flag_iff hn hm T P i).mp ht⟩

/-- **Repaired Theorem 1 (Match case)**: when `P` has at least one cyclic match in `T` and
`c ≥ 1`, `c` independent trials of genuine amplitude amplification with BBHT random iteration
count in `{0, ..., ⌊√n⌋}` succeed with probability `≥ 1 - (3/4)^c > 1 - (7/8)^c`. -/
theorem theorem_plainText_repaired_has_match {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (T : Fin n → Bool) (P : Fin m → Bool)
    (hex : ∃ i : Fin n, HasCyclicMatch hn T P i) {c : ℕ} (hc : 1 ≤ c) :
    1 - (7 / 8 : ℝ) ^ c <
      repeatedSuccessProb
        (bbhtSingleTrialProb (ptPrepState hn T P) (ptMarked hm) (Nat.sqrt n + 1)) c := by
  rw [ptPrepState, ptStateAfter_eq_uniformBranchState]
  refine bbhtRepeatedProb_gt_one_sub_seven_eighths_pow hn
    (ptBranchAfter_injective hn T P m le_rfl) (ptMarked hm) ?_ hc
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, (ptBranchAfter_flag_iff hn hm T P i).mpr hi⟩

/-- Worst-case Word-QRAM operation count of `c` trials of repaired Algorithm 1: each trial prepares
`ptPrepState` once and performs at most `⌊√n⌋` amplitude-amplification iterates
`U_prep S_0 U_prep† S_mark` (each calling `U_prep` and `U_prep†`, costing
`2 · ptPrepOpCount m + 2`). -/
def ptRepairedOpCount (n m c : ℕ) : ℕ :=
  c * (ptPrepOpCount m + Nat.sqrt n * (2 * ptPrepOpCount m + 2) + 1)

/-- **Repaired Theorem 1 time complexity bound**: `O(c · |P| · √|T|)` (multiplicative in `|P|`
and `√|T|`, rather than the additive `O(c (|P| + √|T|))` claimed in `main.tex:186`). -/
theorem theorem_plainText_repaired_time_bound (n m c : ℕ) :
    (ptRepairedOpCount n m c : ℝ) ≤
      c * ((22 * (m : ℝ) + 4) * Real.sqrt n + 11 * m + 2) := by
  have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hcast : (ptRepairedOpCount n m c : ℝ) =
      c * ((22 * (m : ℝ) + 4) * (Nat.sqrt n : ℝ) + 11 * m + 2) := by
    simp only [ptRepairedOpCount, ptPrepOpCount]
    push_cast
    ring
  rw [hcast]
  have hcoeff : (0 : ℝ) ≤ 22 * (m : ℝ) + 4 := by positivity
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith

/-- Non-vacuity witness for plain-text quantum matching on a nontrivial binary text of length 8 and
pattern of length 3. -/
theorem plainText_nonvacuity :
    ∃ (T : Fin 8 → Bool) (P : Fin 3 → Bool) (i : Fin 8),
      HasExactMatchFin T P i.val ∧
        (ptBranchAfter (by decide : 0 < 8) T P 3 le_rfl i).regA ⟨2, by decide⟩ = true ∧
        1 - (7 / 8 : ℝ) ^ 2 <
          repeatedSuccessProb
            (bbhtSingleTrialProb (ptPrepState (by decide : 0 < 8) T P)
              (ptMarked (by decide : 0 < 3)) (Nat.sqrt 8 + 1)) 2 := by
  let T : Fin 8 → Bool := ![false, false, true, false, true, true, false, false]
  let P : Fin 3 → Bool := ![true, false, true]
  refine ⟨T, P, ⟨2, by decide⟩, ?_, ?_, ?_⟩
  · rw [hasExactMatchFin_iff]
    refine ⟨by decide, fun r ↦ ?_⟩
    fin_cases r <;> rfl
  · rw [ptBranchAfter_flag_iff (by decide : 0 < 8) (by decide : 0 < 3), hasCyclicMatch_iff]
    intro r
    fin_cases r <;> rfl
  · refine theorem_plainText_repaired_has_match (by decide) (by decide) T P ?_ (by decide)
    exact ⟨⟨2, by decide⟩, (hasCyclicMatch_iff _ _ _ _).mpr fun r ↦ by fin_cases r <;> rfl⟩

end Papers.arxiv_2302_02848

end
