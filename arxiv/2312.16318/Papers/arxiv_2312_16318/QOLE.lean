module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapaswini Mohanty, Vikas Srivastava, Sumit
   Kumar Debnath, Pantelimon Stanica, "Quantum Secure Protocols for Multiparty Computations",
   arXiv:2312.16318, https://arxiv.org/abs/2312.16318. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2312_16318.QuantumOTP
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Oblivious Linear Evaluation (`qOLE`)

This module formalizes Section 3 (`main.tex:124-279`) of *Quantum Secure Protocols for Multiparty
Computations* (`arXiv:2312.16318`):

- **Linear functions & `qOLE` protocol (`main.tex:124-168`)**: affine functions `f(x) = a x + b`
  over a commutative ring `R` (instantiated at `ZMod p`), algebraic correctness `V(d) - g = f(α)`,
  and end-to-end quantum execution correctness through binary encoding, `qOTP` encryption, decoy
  interleaving, decoy removal, `qOTP` decryption, and computational-basis measurement.
- **Toy example (`main.tex:169-199`)**: exact verification of every intermediate quantum state
  (`|S'⟩`, `|d'⟩`, `|g'⟩`, `|l'⟩`, `|V⟩`, `|V'⟩`) and the final evaluation `f(4) = 3 (mod 8)`.
- **External attack analysis (`main.tex:203-237`)**:
  - *Entangled measurement attack*: Case I on `{|0⟩, |1⟩}`; a compiling counterexample refuting
    the literal single-term Case II display identity (`main.tex:229`) together with the exact
    two-term decomposition and the resulting `1/2` Hadamard-basis detection probability when
    `f(0) ≠ f(1)`.
  - *Intercept-and-resend attack*: exact Born-rule single-decoy survival probability `3/4`,
    `δ`-decoy detection probability `1 - (3/4)^δ`, and convergence to `1` as `δ → ∞`.
- **Internal attack analysis — Theorems 1, 2, 3 (`main.tex:239-258`)**:
  - Full 3-party `Cslib.Crypto.Protocols.MPC.Protocol` formalization of `qOLE` proving
    `PerfectSemiHonestPrivateLe 1` (and hence `semiHonestAdvantage = 0` against every single
    corrupted party: Alice, Bob, or TP).
  - Direct `PMF` view-indistinguishability and quantum `qOTP` density-matrix secrecy for Alice
    (Theorem 1), Bob (Theorem 2), and TP (Theorem 3, with independent one-time keys for `|l⟩`
    and `|V⟩`).
- **Communication cost (`main.tex:260-264`)**: exact payload qubit count `7 k = O(log₂ p)`.

## Main definitions

- `Papers.arxiv_2312_16318.LinearFun`: linear functions `f(x) = a x + b`.
- `Papers.arxiv_2312_16318.qoleProtocol`, `qoleFunctionality`, `qoleSim`: 3-party MPC model of
  `qOLE` over `Cslib.Crypto.Protocols.MPC`.
- `Papers.arxiv_2312_16318.oracleUnitary`: entangled-measurement oracle `|x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩`.
- `Papers.arxiv_2312_16318.interceptResendPassProb`: Born-rule survival probability against an
  intercept-and-resend attacker.

## Main results

- `Papers.arxiv_2312_16318.qole_correctness`, `qole_quantum_correctness`: algebraic and
  end-to-end quantum correctness of `qOLE`.
- `Papers.arxiv_2312_16318.entangled_attack_case2_literal_counterexample`,
  `entangled_attack_case2_plus`, `entangled_attack_case2_minus`,
  `entangled_attack_hadamard_detection_prob_half`: Case-1 discrepancy counterexample and exact
  repaired entangled-measurement analysis.
- `Papers.arxiv_2312_16318.interceptResend_single_pass_prob`,
  `interceptResend_detection_prob_tendsto_one`: `1 - (3/4)^δ → 1` detection bound.
- `Papers.arxiv_2312_16318.qoleProtocol_perfectSemiHonestPrivateLe_one`,
  `theorem_1_qole_alice_privacy`, `theorem_2_qole_bob_privacy`, `theorem_3_qole_tp_privacy`:
  Theorems 1–3 (`main.tex:241-257`).
-/

public section

namespace Papers.arxiv_2312_16318

open Matrix Finset Filter Cslib Cslib.Quantum Cslib.BitString
open Cslib.Crypto.Protocols.Quantum Cslib.Crypto.Protocols.MPC
open Cslib.Probability Cslib.ProbComp

/-! ### Linear Functions and Algebraic `qOLE` Correctness -/

section LinearFunctions

/-- A linear (affine) function `f(x) = a x + b` over a ring `R` (`main.tex:126,134`). -/
@[ext]
structure LinearFun (R : Type*) where
  /-- Linear coefficient `a` in `f(x) = a x + b`. -/
  slope : R
  /-- Constant term `b` in `f(x) = a x + b`. -/
  intercept : R
  deriving DecidableEq, Repr

/-- Evaluation of a linear function `f(x) = f.slope * x + f.intercept`. -/
def LinearFun.eval {R : Type*} [Mul R] [Add R] (f : LinearFun R) (x : R) : R :=
  f.slope * x + f.intercept

/-- Evaluation of a linear function constructed from `(a, b)`. -/
@[simp]
theorem LinearFun.eval_mk {R : Type*} [Mul R] [Add R] (a b x : R) :
    (LinearFun.mk a b).eval x = a * x + b := by
  rfl

/-- Pointwise sum of two linear functions. -/
def LinearFun.add {R : Type*} [Add R] (f g : LinearFun R) : LinearFun R :=
  ⟨f.slope + g.slope, f.intercept + g.intercept⟩

/-- Input-shifted linear function `x ↦ f(l + x) = a x + (a l + b)`. -/
def LinearFun.shift {R : Type*} [Mul R] [Add R] (f : LinearFun R) (l : R) : LinearFun R :=
  ⟨f.slope, f.slope * l + f.intercept⟩

/-- The masked polynomial `V(x) = f(l + x) + S(x)` computed by Bob in `qOLE.Comp`
(`main.tex:150`). -/
def LinearFun.qoleV {R : Type*} [Mul R] [Add R] (f S : LinearFun R) (l : R) : LinearFun R :=
  (f.shift l).add S

/-- Canonical equivalence `LinearFun R ≃ R × R`. -/
def LinearFun.equivProd (R : Type*) : LinearFun R ≃ R × R where
  toFun f := (f.slope, f.intercept)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {R : Type*} [Fintype R] : Fintype (LinearFun R) :=
  Fintype.ofEquiv (R × R) (LinearFun.equivProd R).symm

instance {R : Type*} [Nonempty R] : Nonempty (LinearFun R) :=
  ⟨⟨Classical.arbitrary R, Classical.arbitrary R⟩⟩

/-- `(f.add g).eval x = f.eval x + g.eval x`. -/
theorem LinearFun.eval_add {R : Type*} [CommRing R] (f g : LinearFun R) (x : R) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [LinearFun.eval, LinearFun.add]
  ring

/-- `(f.shift l).eval x = f.eval (l + x)`. -/
theorem LinearFun.eval_shift {R : Type*} [CommRing R] (f : LinearFun R) (l x : R) :
    (f.shift l).eval x = f.eval (l + x) := by
  simp only [LinearFun.eval, LinearFun.shift]
  ring

/-- `(f.qoleV S l).eval x = f.eval (l + x) + S.eval x`. -/
theorem LinearFun.eval_qoleV {R : Type*} [CommRing R] (f S : LinearFun R) (l x : R) :
    (f.qoleV S l).eval x = f.eval (l + x) + S.eval x := by
  rw [LinearFun.qoleV, LinearFun.eval_add, LinearFun.eval_shift]

/-- **Algebraic correctness of `qOLE`** (`main.tex:161-167`): for any linear functions `f, S`,
input `α`, and random shift `d` over any commutative ring `R`, setting `g = S(d)`, `l = α - d`,
and `V(x) = f(l + x) + S(x)` gives `V(d) - g = f(α)`. -/
theorem qole_correctness {R : Type*} [CommRing R] (f S : LinearFun R) (α d : R) :
    (f.qoleV S (α - d)).eval d - S.eval d = f.eval α := by
  rw [LinearFun.eval_qoleV]
  have h : α - d + d = α := sub_add_cancel α d
  rw [h, add_sub_cancel_right]

end LinearFunctions

/-! ### Full Quantum Execution of `qOLE` (`main.tex:128-167`) -/

section QuantumExecution

/-- QKD keys shared in `qOLE.Kg` (`main.tex:130`): `kA` (TP–Alice, `2k` qubits), `kB` (TP–Bob,
`2k` qubits), and fresh independent Alice–Bob one-time keys `kAB1` (`k` qubits for `|l⟩`) and
`kAB2` (`2k` qubits for `|V(x)⟩`). -/
structure QOLEKeys (k : ℕ) where
  /-- Key shared between TP and Alice for encrypting `(|d⟩, |g⟩)`. -/
  kA : (Fin (k + k) → Bool) × (Fin (k + k) → Bool)
  /-- Key shared between TP and Bob for encrypting `|S(x)⟩`. -/
  kB : (Fin (k + k) → Bool) × (Fin (k + k) → Bool)
  /-- Key segment shared between Alice and Bob for encrypting `|l⟩`. -/
  kAB1 : (Fin k → Bool) × (Fin k → Bool)
  /-- Key segment shared between Alice and Bob for encrypting `|V(x)⟩`. -/
  kAB2 : (Fin (k + k) → Bool) × (Fin (k + k) → Bool)

/-- Decoy frames and BB84 decoy photon states for the four quantum transmissions of `qOLE`. -/
structure QOLEDecoys (k δS δDG δL δV : ℕ) where
  /-- Decoy layout for `|S''(x)⟩` sent from TP to Bob. -/
  frameS : DecoyFrame (k + k) δS
  /-- BB84 decoys inserted into `|S'(x)⟩`. -/
  decoysS : Fin δS → BB84State
  /-- Decoy layout for `|d''⟩, |g''⟩` sent from TP to Alice. -/
  frameDG : DecoyFrame (k + k) δDG
  /-- BB84 decoys inserted into `|d'⟩, |g'⟩`. -/
  decoysDG : Fin δDG → BB84State
  /-- Decoy layout for `|l''⟩` sent from Alice to Bob. -/
  frameL : DecoyFrame k δL
  /-- BB84 decoys inserted into `|l'⟩`. -/
  decoysL : Fin δL → BB84State
  /-- Decoy layout for `|V''(x)⟩` sent from Bob to Alice. -/
  frameV : DecoyFrame (k + k) δV
  /-- BB84 decoys inserted into `|V'(x)⟩`. -/
  decoysV : Fin δV → BB84State

/-- Encode a classical `m`-bit string as `m` single-qubit states, encrypt each qubit with `qOTP`,
and interleave `δ` BB84 decoy photons. -/
noncomputable def qoleSendBits {m δ : ℕ} (k : (Fin m → Bool) × (Fin m → Bool))
    (frame : DecoyFrame m δ) (decoys : Fin δ → BB84State) (bits : Fin m → Bool) :
    Fin (m + δ) → Qubits 1 :=
  insertDecoys frame (fun i => qotpEncSingle (k.1 i) (k.2 i) (ket (fun _ : Fin 1 => bits i))) decoys

/-- Discard decoys from an `(m + δ)`-photon stream, form the `m`-qubit register state, and
decrypt with `qOTP`. -/
noncomputable def qoleRecvState {m δ : ℕ} (k : (Fin m → Bool) × (Fin m → Bool))
    (frame : DecoyFrame m δ) (stream : Fin (m + δ) → Qubits 1) : Qubits m :=
  qotpDecState k (tensorProductQubits (discardDecoys frame stream))

/-- Sending a bit string through `qOTP` + decoy insertion and receiving via decoy removal +
`qOTP` decryption recovers the exact computational basis state `|bits⟩`. -/
theorem qoleRecvState_qoleSendBits {m δ : ℕ} (k : (Fin m → Bool) × (Fin m → Bool))
    (frame : DecoyFrame m δ) (decoys : Fin δ → BB84State) (bits : Fin m → Bool) :
    qoleRecvState k frame (qoleSendBits k frame decoys bits) = ket bits := by
  rw [qoleRecvState, qoleSendBits, discardDecoys_insertDecoys,
    tensorProductQubits_qotpEncSingle_ket, qotpDecState_qotpEncState]

/-- Measuring the decrypted register recovers `bits` with probability `1`. -/
theorem measure_qoleRecvState_qoleSendBits {m δ : ℕ} (k : (Fin m → Bool) × (Fin m → Bool))
    (frame : DecoyFrame m δ) (decoys : Fin δ → BB84State) (bits : Fin m → Bool) :
    Cslib.Quantum.measure (qoleRecvState k frame (qoleSendBits k frame decoys bits))
      (by rw [qoleRecvState_qoleSendBits]; exact norm_ket bits) = PMF.pure bits := by
  have h := qoleRecvState_qoleSendBits k frame decoys bits
  ext y
  rw [Cslib.Quantum.measure_apply, h, PMF.pure_apply, ket_apply]
  split_ifs with hy <;> simp

/-- **End-to-end quantum correctness of `qOLE`** (`main.tex:131-167`): for any modulus `p ≤ 2 ^ k`,
any private inputs `f`, `α`, any TP choices `S`, `d`, any QKD keys, and any decoy layouts, all four
quantum transmissions (`|S''⟩`, `|d''⟩|g''⟩`, `|l''⟩`, `|V''⟩`) decrypt and measure with
probability `1` to the exact classical messages and Alice computes `V(d) - g = f(α)`. -/
theorem qole_quantum_correctness {p k δS δDG δL δV : ℕ} [NeZero p] (hp : p ≤ 2 ^ k)
    (f S : LinearFun (ZMod p)) (α d : ZMod p)
    (keys : QOLEKeys k) (decoys : QOLEDecoys k δS δDG δL δV) :
    let g := S.eval d
    let bitsS := encodeZModPair hp (S.slope, S.intercept)
    let bitsDG := encodeZModPair hp (d, g)
    let streamS := qoleSendBits keys.kB decoys.frameS decoys.decoysS bitsS
    let streamDG := qoleSendBits keys.kA decoys.frameDG decoys.decoysDG bitsDG
    let recvS := qoleRecvState keys.kB decoys.frameS streamS
    let recvDG := qoleRecvState keys.kA decoys.frameDG streamDG
    let dRec := (decodeZModPair p bitsDG).1
    let gRec := (decodeZModPair p bitsDG).2
    let l := α - dRec
    let bitsL := encodeZMod hp l
    let streamL := qoleSendBits keys.kAB1 decoys.frameL decoys.decoysL bitsL
    let recvL := qoleRecvState keys.kAB1 decoys.frameL streamL
    let SRec := (LinearFun.equivProd (ZMod p)).symm (decodeZModPair p bitsS)
    let lRec := decodeZMod p bitsL
    let V := f.qoleV SRec lRec
    let bitsV := encodeZModPair hp (V.slope, V.intercept)
    let streamV := qoleSendBits keys.kAB2 decoys.frameV decoys.decoysV bitsV
    let recvV := qoleRecvState keys.kAB2 decoys.frameV streamV
    let VRec := (LinearFun.equivProd (ZMod p)).symm (decodeZModPair p bitsV)
    recvS = ket bitsS ∧ recvDG = ket bitsDG ∧ recvL = ket bitsL ∧ recvV = ket bitsV ∧
      VRec.eval dRec - gRec = f.eval α := by
  refine ⟨qoleRecvState_qoleSendBits .., qoleRecvState_qoleSendBits ..,
    qoleRecvState_qoleSendBits .., qoleRecvState_qoleSendBits .., ?_⟩
  simp only [decodeZModPair_encodeZModPair, decodeZMod_encodeZMod]
  exact qole_correctness f S α d

end QuantumExecution

/-! ### Section 3.1: Toy Example (`main.tex:169-199`) -/

section ToyExample

/-- Key `K_A = 01 11 01 01 00 11` from Section 3.1 (`main.tex:170`), split into
`(Z-bits, X-bits)`. -/
def toyKA : (Fin 6 → Bool) × (Fin 6 → Bool) :=
  (![false, true, false, false, false, true], ![true, true, true, true, false, true])

/-- Key `K_B = 10 10 01 11 00 01` from Section 3.1 (`main.tex:170`), split into
`(Z-bits, X-bits)`. -/
def toyKB : (Fin 6 → Bool) × (Fin 6 → Bool) :=
  (![true, true, false, true, false, false], ![false, false, true, true, false, true])

/-- Key `K_{AB} = 11 10 01 00 01 01` from Section 3.1 (`main.tex:170`), split into
`(Z-bits, X-bits)`. -/
def toyKAB : (Fin 6 → Bool) × (Fin 6 → Bool) :=
  (![true, true, false, false, false, false], ![true, false, true, false, true, true])

/-- First 6 bits of `K_{AB}` (`11 10 01`) used for `|l⟩` in `main.tex:185`. -/
def toyKABPrefix : (Fin 3 → Bool) × (Fin 3 → Bool) :=
  (![true, true, false], ![true, false, true])

/-- Helper verifying the 3-bit MSB encoding of elements of `ZMod 8`. -/
private theorem toy_encodeZMod_three :
    encodeZMod (p := 8) (k := 3) (by decide) (3 : ZMod 8) = ![false, true, true] := by
  apply (bitsEquivFinMSB 3).injective
  apply Fin.ext
  rw [bitsEquivFinMSB_encodeZMod, bitsEquivFinMSB_val, val_equivFin_eq_sum]
  decide

private theorem toy_encodeZMod_one :
    encodeZMod (p := 8) (k := 3) (by decide) (1 : ZMod 8) = ![false, false, true] := by
  apply (bitsEquivFinMSB 3).injective
  apply Fin.ext
  rw [bitsEquivFinMSB_encodeZMod, bitsEquivFinMSB_val, val_equivFin_eq_sum]
  decide

private theorem toy_encodeZMod_two :
    encodeZMod (p := 8) (k := 3) (by decide) (2 : ZMod 8) = ![false, true, false] := by
  apply (bitsEquivFinMSB 3).injective
  apply Fin.ext
  rw [bitsEquivFinMSB_encodeZMod, bitsEquivFinMSB_val, val_equivFin_eq_sum]
  decide

private theorem toy_encodeZMod_seven :
    encodeZMod (p := 8) (k := 3) (by decide) (7 : ZMod 8) = ![true, true, true] := by
  apply (bitsEquivFinMSB 3).injective
  apply Fin.ext
  rw [bitsEquivFinMSB_encodeZMod, bitsEquivFinMSB_val, val_equivFin_eq_sum]
  decide

private theorem toy_encodeZMod_five :
    encodeZMod (p := 8) (k := 3) (by decide) (5 : ZMod 8) = ![true, false, true] := by
  apply (bitsEquivFinMSB 3).injective
  apply Fin.ext
  rw [bitsEquivFinMSB_encodeZMod, bitsEquivFinMSB_val, val_equivFin_eq_sum]
  decide

private theorem toy_encodeZMod_zero :
    encodeZMod (p := 8) (k := 3) (by decide) (0 : ZMod 8) = ![false, false, false] := by
  apply (bitsEquivFinMSB 3).injective
  apply Fin.ext
  rw [bitsEquivFinMSB_encodeZMod, bitsEquivFinMSB_val, val_equivFin_eq_sum]
  decide

/-- **Toy Example (`main.tex:169-199`)**: verifies `g = S(2) = 7`, `l = 4 - 2 = 2`,
`V(x) = 5x + 0`, `V(2) - 7 = 3 = f(4)` in `ZMod 8`, and every single encrypted qubit state
`|S'(x)⟩`, `|d'⟩|g'⟩`, `|l'⟩`, and `|V'(x)⟩` reported in Section 3.1. -/
theorem toy_example_verification :
    let f : LinearFun (ZMod 8) := ⟨2, 3⟩
    let S : LinearFun (ZMod 8) := ⟨3, 1⟩
    let α : ZMod 8 := 4
    let d : ZMod 8 := 2
    let g := S.eval d
    let l := α - d
    let V := f.qoleV S l
    let bS := encodeZModPair (p := 8) (k := 3) (by decide) (S.slope, S.intercept)
    let bDG := encodeZModPair (p := 8) (k := 3) (by decide) (d, g)
    let bL := encodeZMod (p := 8) (k := 3) (by decide) l
    let bV := encodeZModPair (p := 8) (k := 3) (by decide) (V.slope, V.intercept)
    g = 7 ∧ l = 2 ∧ V = ⟨5, 0⟩ ∧ V.eval d - g = 3 ∧ f.eval α = 3 ∧
      (fun i => qotpEncSingle (toyKB.1 i) (toyKB.2 i) (ket (fun _ : Fin 1 => bS i))) =
        ![bb84Ket .zero, -(bb84Ket .one), bb84Ket .zero, -(bb84Ket .one),
          bb84Ket .zero, bb84Ket .zero] ∧
      (fun i => qotpEncSingle (toyKA.1 i) (toyKA.2 i) (ket (fun _ : Fin 1 => bDG i))) =
        ![bb84Ket .one, bb84Ket .zero, bb84Ket .one, bb84Ket .zero,
          bb84Ket .one, bb84Ket .zero] ∧
      (fun i => qotpEncSingle (toyKABPrefix.1 i) (toyKABPrefix.2 i)
          (ket (fun _ : Fin 1 => bL i))) =
        ![-(bb84Ket .one), -(bb84Ket .one), bb84Ket .one] ∧
      (fun i => qotpEncSingle (toyKAB.1 i) (toyKAB.2 i) (ket (fun _ : Fin 1 => bV i))) =
        ![bb84Ket .zero, bb84Ket .zero, bb84Ket .zero, bb84Ket .zero,
          bb84Ket .one, bb84Ket .one] := by
  dsimp only
  have hg : (⟨3, 1⟩ : LinearFun (ZMod 8)).eval 2 = 7 := by decide
  have hl : (4 : ZMod 8) - 2 = 2 := by decide
  have hV : (⟨2, 3⟩ : LinearFun (ZMod 8)).qoleV ⟨3, 1⟩ (4 - 2) = ⟨5, 0⟩ := by decide
  have hout : (⟨5, 0⟩ : LinearFun (ZMod 8)).eval 2 - 7 = 3 := by decide
  have hf : (⟨2, 3⟩ : LinearFun (ZMod 8)).eval 4 = 3 := by decide
  have hket : ∀ (b : Bool) (x : Fin 1 → Bool),
      (ket (fun _ : Fin 1 => b)).ofLp x = if x 0 = b then 1 else 0 := by
    intro b x
    rw [ket_apply]
    have heq : (x = fun _ => b) ↔ x 0 = b :=
      ⟨fun h => congrFun h 0, fun h => funext fun j => by fin_cases j; exact h⟩
    exact if_congr heq rfl rfl
  have hbS : encodeZModPair (p := 8) (k := 3) (by decide) ((3 : ZMod 8), (1 : ZMod 8)) =
      ![false, true, true, false, false, true] := by
    rw [encodeZModPair_eq_append, toy_encodeZMod_three, toy_encodeZMod_one]
    ext j; fin_cases j <;> rfl
  have hbDG : encodeZModPair (p := 8) (k := 3) (by decide) ((2 : ZMod 8), (7 : ZMod 8)) =
      ![false, true, false, true, true, true] := by
    rw [encodeZModPair_eq_append, toy_encodeZMod_two, toy_encodeZMod_seven]
    ext j; fin_cases j <;> rfl
  have hbV : encodeZModPair (p := 8) (k := 3) (by decide) ((5 : ZMod 8), (0 : ZMod 8)) =
      ![true, false, true, false, false, false] := by
    rw [encodeZModPair_eq_append, toy_encodeZMod_five, toy_encodeZMod_zero]
    ext j; fin_cases j <;> rfl
  refine ⟨hg, hl, hV, by rw [hV, hg]; exact hout, hf, ?_, ?_, ?_, ?_⟩
  · ext i x
    rw [qotpEncSingle_ket, hbS]
    fin_cases i <;>
      simp [toyKB, signVal_false, signVal_true, funext_iff]
  · ext i x
    rw [qotpEncSingle_ket, hg, hbDG]
    fin_cases i <;>
      simp [toyKA, signVal_false, funext_iff]
  · ext i x
    rw [qotpEncSingle_ket, hl, toy_encodeZMod_two]
    fin_cases i <;>
      simp [toyKABPrefix, signVal_false, signVal_true, funext_iff]
  · ext i x
    rw [qotpEncSingle_ket, hV, hbV]
    fin_cases i <;>
      simp [toyKAB, signVal_false, funext_iff]

end ToyExample

/-! ### Section 3.2.1: External Attacks (`main.tex:203-237`) -/

section ExternalAttacks

/-- Two-qubit product state `|φ⟩ ⊗ |ψ⟩` in `Qubits 2`. -/
noncomputable def tensor2 (φ ψ : Qubits 1) : Qubits 2 :=
  tensorProductQubits ![φ, ψ]

/-- Amplitude of `tensor2 φ ψ` on `(x₀, x₁)`. -/
theorem tensor2_apply (φ ψ : Qubits 1) (x : Fin 2 → Bool) :
    (tensor2 φ ψ).ofLp x = φ.ofLp (fun _ => x 0) * ψ.ofLp (fun _ => x 1) := by
  rw [tensor2, tensorProductQubits_apply, Fin.prod_univ_two]
  rfl

/-- Entangled-measurement oracle unitary `U_f : |x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩` (`main.tex:208`), built
directly from `Cslib.Quantum.xorQuery`. -/
noncomputable def oracleUnitary (f : Bool → Bool) : Qubits 2 ≃ₗᵢ[ℂ] Qubits 2 :=
  (xorQuery (a := 1) (b := 1) (m := 2) (fun x _ => f (x 0)) (Function.Embedding.refl (Fin 2))).eval

/-- Explicit action of `oracleUnitary f` on a 2-qubit state `ψ`:
`(U_f ψ)(x₀, x₁) = ψ(x₀, x₁ ⊕ f(x₀))`. -/
theorem oracleUnitary_apply (f : Bool → Bool) (ψ : Qubits 2) (x : Fin 2 → Bool) :
    (oracleUnitary f ψ).ofLp x = ψ.ofLp ![x 0, x 1 ^^ f (x 0)] := by
  unfold oracleUnitary
  let A : Fin (1 + 1) ↪ Fin 2 := Function.Embedding.refl (Fin 2)
  let qx : Fin 1 → Bool := fun _ => x 0
  let qy : Fin 1 → Bool := fun _ => x 1
  let qw : {j : Fin 2 // ¬∃ i, A i = j} → Bool := fun j => (j.2 ⟨j.1, rfl⟩).elim
  have h1 : (queryRegisters A).symm (qx, qy, qw) = x := by
    ext i
    fin_cases i
    · exact queryRegisters_symm_query A qx qy qw 0
    · exact queryRegisters_symm_response A qx qy qw 0
  have h2 : (queryRegisters A).symm (qx, qy + (fun _ => f (qx 0)), qw) =
      ![x 0, x 1 ^^ f (x 0)] := by
    ext i
    fin_cases i
    · exact queryRegisters_symm_query A qx (qy + fun _ => f (qx 0)) qw 0
    · exact queryRegisters_symm_response A qx (qy + fun _ => f (qx 0)) qw 0
  conv_lhs => rw [← h1]
  rw [xorQuery_eval_apply, h2]

/-- **Entangled measurement attack, Case I (`|0⟩`)** (`main.tex:212-219`):
`U_f |0⟩|0⟩_a = |0⟩|f(0)⟩_a`. -/
theorem entangled_attack_case1_zero (f : Bool → Bool) :
    oracleUnitary f (tensor2 (bb84Ket .zero) (bb84Ket .zero)) =
      tensor2 (bb84Ket .zero) (ket (fun _ : Fin 1 => f false)) := by
  ext x
  rw [oracleUnitary_apply, tensor2_apply, tensor2_apply]
  have h0 : x 0 = false ∨ x 0 = true := by cases x 0 <;> simp
  have h1 : x 1 = false ∨ x 1 = true := by cases x 1 <;> simp
  rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> cases hf : f false <;>
    simp [ket_apply, hx0, hx1, hf, funext_iff]

/-- **Entangled measurement attack, Case I (`|1⟩`)** (`main.tex:212-219`):
`U_f |1⟩|0⟩_a = |1⟩|f(1)⟩_a`. -/
theorem entangled_attack_case1_one (f : Bool → Bool) :
    oracleUnitary f (tensor2 (bb84Ket .one) (bb84Ket .zero)) =
      tensor2 (bb84Ket .one) (ket (fun _ : Fin 1 => f true)) := by
  ext x
  rw [oracleUnitary_apply, tensor2_apply, tensor2_apply]
  have h0 : x 0 = false ∨ x 0 = true := by cases x 0 <;> simp
  have h1 : x 1 = false ∨ x 1 = true := by cases x 1 <;> simp
  rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> cases hf : f true <;>
    simp [ket_apply, hx0, hx1, hf, funext_iff]

/-- The literal single-term expression printed on the right-hand side of `main.tex:229` for Case II
of the entangled measurement attack:
`(1/√2) * ((|0⟩ ± |1⟩)/√2 ⊗ (|f(0)⟩ ± |f(1)⟩)/√2)`. -/
noncomputable def paperCase2LiteralRHS (f : Bool → Bool) (isMinus : Bool) : Qubits 2 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    tensor2 (if isMinus then bb84Ket .minus else bb84Ket .plus)
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (fun _ : Fin 1 => f false) +
          (if isMinus then (-1 : ℂ) else 1) • ket (fun _ : Fin 1 => f true)))

/-- **Counterexample to the literal Case II display identity (`main.tex:229`)**: for the CNOT
oracle `f = id` (`f(0) = 0`, `f(1) = 1`) on `|+⟩|0⟩_a`, the left-hand side
`U_id |+⟩|0⟩_a = (|00⟩ + |11⟩)/√2` has amplitude `0` on `|01⟩`, whereas the printed single-term
right-hand side has amplitude `1/(2√2) ≠ 0` (the missing second term
`(1/√2) |-⟩ ⊗ (|f(0)⟩ - |f(1)⟩)/√2` cancels the off-diagonal terms). -/
theorem entangled_attack_case2_literal_counterexample :
    oracleUnitary id (tensor2 (bb84Ket .plus) (bb84Ket .zero)) ≠
      paperCase2LiteralRHS id false := by
  intro heq
  have h01 := congrArg (fun v : Qubits 2 => v.ofLp ![false, true]) heq
  rw [oracleUnitary_apply, tensor2_apply, paperCase2LiteralRHS] at h01
  simp only [id_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, PiLp.smul_apply,
    smul_eq_mul, tensor2_apply, PiLp.add_apply, one_smul, bb84Ket_plus_apply, bb84Ket_zero_apply,
    ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.xor_false, mul_zero] at h01
  have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h =>
    Bool.false_ne_true (congrFun h 0).symm
  simp only [hne, ↓reduceIte, zero_add, mul_one] at h01
  have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact mul_ne_zero hinv (mul_ne_zero hinv hinv) h01.symm

/-- **Repaired entangled measurement attack, Case II (`|+⟩`)** (`main.tex:224-230`):
`U_f |+⟩|0⟩_a = (1/2) |+⟩ ⊗ (|f(0)⟩ + |f(1)⟩) + (1/2) |-⟩ ⊗ (|f(0)⟩ - |f(1)⟩)`. -/
theorem entangled_attack_case2_plus (f : Bool → Bool) :
    oracleUnitary f (tensor2 (bb84Ket .plus) (bb84Ket .zero)) =
      (1 / 2 : ℂ) • tensor2 (bb84Ket .plus)
          (ket (fun _ : Fin 1 => f false) + ket (fun _ : Fin 1 => f true)) +
      (1 / 2 : ℂ) • tensor2 (bb84Ket .minus)
          (ket (fun _ : Fin 1 => f false) - ket (fun _ : Fin 1 => f true)) := by
  ext x
  rw [oracleUnitary_apply, tensor2_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tensor2_apply, PiLp.sub_apply]
  have h0 : x 0 = false ∨ x 0 = true := by cases x 0 <;> simp
  have h1 : x 1 = false ∨ x 1 = true := by cases x 1 <;> simp
  rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;>
    cases hf0 : f false <;> cases hf1 : f true <;>
    simp [ket_apply, hx0, hx1, hf0, hf1, funext_iff] <;> ring

/-- **Repaired entangled measurement attack, Case II (`|-⟩`)** (`main.tex:224-230`):
`U_f |-⟩|0⟩_a = (1/2) |-⟩ ⊗ (|f(0)⟩ + |f(1)⟩) + (1/2) |+⟩ ⊗ (|f(0)⟩ - |f(1)⟩)`. -/
theorem entangled_attack_case2_minus (f : Bool → Bool) :
    oracleUnitary f (tensor2 (bb84Ket .minus) (bb84Ket .zero)) =
      (1 / 2 : ℂ) • tensor2 (bb84Ket .minus)
          (ket (fun _ : Fin 1 => f false) + ket (fun _ : Fin 1 => f true)) +
      (1 / 2 : ℂ) • tensor2 (bb84Ket .plus)
          (ket (fun _ : Fin 1 => f false) - ket (fun _ : Fin 1 => f true)) := by
  ext x
  rw [oracleUnitary_apply, tensor2_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tensor2_apply, PiLp.sub_apply]
  have h0 : x 0 = false ∨ x 0 = true := by cases x 0 <;> simp
  have h1 : x 1 = false ∨ x 1 = true := by cases x 1 <;> simp
  rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;>
    cases hf0 : f false <;> cases hf1 : f true <;>
    simp [ket_apply, hx0, hx1, hf0, hf1, funext_iff] <;> ring

/-- **Hadamard-basis disturbance of the entangled measurement attack (`main.tex:231`)**: whenever
`f(0) ≠ f(1)` (so the attacker distinguishes `|0⟩` and `|1⟩` in Case I), measuring the decoy
photon of `U_f |±⟩|0⟩_a` in the Hadamard basis `{|+⟩, |-⟩}` yields the original state `|±⟩` with
probability `1/2` and the orthogonal error state `|∓⟩` with probability `1/2`. -/
theorem entangled_attack_hadamard_detection_prob_half (f : Bool → Bool) (hf : f false ≠ f true)
    (b : Bool) :
    let ψ := oracleUnitary f (tensor2 (if b then bb84Ket .minus else bb84Ket .plus) (bb84Ket .zero))
    let H0 : Qubits 2 ≃ₗᵢ[ℂ] Qubits 2 :=
      (PlacedGate.mk 1 Gate.hadamard ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩).eval
    measureProb (H0 ψ) (Finset.univ.filter fun x : Fin 2 → Bool => x 0 = b) = 1 / 2 ∧
    measureProb (H0 ψ) (Finset.univ.filter fun x : Fin 2 → Bool => x 0 = !b) = 1 / 2 := by
  have hne : f false = false ∧ f true = true ∨ f false = true ∧ f true = false := by
    cases h0 : f false <;> cases h1 : f true <;> simp_all
  have hcalc : ∀ (b' : Bool),
      let ψ := oracleUnitary f
        (tensor2 (if b' then bb84Ket .minus else bb84Ket .plus) (bb84Ket .zero))
      let H0 : Qubits 2 ≃ₗᵢ[ℂ] Qubits 2 :=
        (PlacedGate.mk 1 Gate.hadamard ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩).eval
      ∀ y : Fin 2 → Bool, ‖(H0 ψ).ofLp y‖ ^ 2 = (1 / 4 : ℝ) := by
    intro b' ψ H0 y
    have hH : (H0 ψ).ofLp y =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (ψ.ofLp ![false, y 1] + (if y 0 then (-1 : ℂ) else 1) * ψ.ofLp ![true, y 1]) := by
      change (((PlacedGate.mk (n := 2) 1 Gate.hadamard
          ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *ᵥ ψ.ofLp) y = _
      rw [mulVec, dotProduct]
      let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun z => (z 0, z 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun z => by ext i; fin_cases i <;> rfl
          right_inv := fun p => by ext <;> rfl }
      rw [← Fintype.sum_equiv e2.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_bool, e2, Equiv.coe_fn_symm_mk]
      have hentry : ∀ (a c : Bool),
          ((PlacedGate.mk (n := 2) 1 Gate.hadamard
              ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩).matrix :
              Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y ![a, c] =
            if y 1 = c then (if y 0 && a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 0 := by
        intro a c
        rw [PlacedGate.matrix_apply]
        have hoff : (∀ j : Fin 2, (¬∃ i : Fin 1, (0 : Fin 2) = j) → y j = ![a, c] j) ↔
            y 1 = c := by
          constructor
          · intro h
            exact h 1 (by simp)
          · intro h j hj
            fin_cases j
            · exact (hj ⟨0, rfl⟩).elim
            · exact h
        have hw : ∀ i : Fin 1,
            (⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ Fin 2) i = 0 := fun _ => rfl
        simp only [Gate.hadamard_apply, Function.comp_apply, hw, hoff, Matrix.cons_val_zero]
      simp only [hentry]
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp <;> ring
    rw [hH]
    have hψ0 : ψ.ofLp ![false, y 1] =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y 1 = f false then 1 else 0) := by
      dsimp only [ψ]
      rw [oracleUnitary_apply, tensor2_apply]
      cases b' <;> cases hy1 : y 1 <;> cases hf0 : f false <;>
        simp [hf0]
    have hψ1 : ψ.ofLp ![true, y 1] =
        (if b' then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if y 1 = f true then 1 else 0) := by
      dsimp only [ψ]
      rw [oracleUnitary_apply, tensor2_apply]
      cases b' <;> cases hy1 : y 1 <;> cases hf1 : f true <;>
        simp [hf1]
    rw [hψ0, hψ1]
    rcases hne with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      cases b' <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp only [h0, h1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, one_mul, neg_mul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹)] <;>
      ring_nf <;>
      rw [show (Real.sqrt 2)⁻¹ ^ 4 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 by ring, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      norm_num
  constructor <;>
  · rw [measureProb]
    have hcard : ∀ c : Bool,
        (Finset.univ.filter fun x : Fin 2 → Bool => x 0 = c).card = 2 := by
      intro c; cases c <;> decide
    rw [Finset.sum_congr rfl (fun y _ => hcalc b y), Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num

/-- Measurement basis for BB84 decoy photons: computational (`{|0⟩, |1⟩}`) or Hadamard
(`{|+⟩, |-⟩}`). -/
inductive BB84Basis : Type
  /-- Computational (`Z`) basis `{|0⟩, |1⟩}`. -/
  | comp
  /-- Hadamard (`X`) basis `{|+⟩, |-⟩}`. -/
  | had
  deriving DecidableEq, Repr

/-- The two BB84 eigenstates forming a measurement basis. -/
def bb84BasisStates : BB84Basis → Finset BB84State
  | .comp => {.zero, .one}
  | .had => {.plus, .minus}

/-- Born-rule squared overlap `|⟨s|t⟩|²` between two BB84 states. -/
noncomputable def bb84OverlapSq (s t : BB84State) : ℝ :=
  ‖@inner ℂ (Qubits 1) _ (bb84Ket s) (bb84Ket t)‖ ^ 2

/-- Explicit evaluation of `bb84OverlapSq` across all 16 pairs of BB84 states. -/
theorem bb84OverlapSq_eval (s t : BB84State) :
    bb84OverlapSq s t =
      if s = t then 1
      else if (s = .zero ∧ t = .one) ∨ (s = .one ∧ t = .zero) ∨
              (s = .plus ∧ t = .minus) ∨ (s = .minus ∧ t = .plus) then 0
      else 1 / 2 := by
  have hinner : ∀ u v : BB84State,
      @inner ℂ (Qubits 1) _ (bb84Ket u) (bb84Ket v) =
        (bb84Ket u).ofLp (fun _ => false) * (bb84Ket v).ofLp (fun _ => false) +
          (bb84Ket u).ofLp (fun _ => true) * (bb84Ket v).ofLp (fun _ => true) := by
    intro u v
    rw [PiLp.inner_apply]
    let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have huf : e.symm false = fun _ : Fin 1 => false := funext fun i => by fin_cases i; rfl
    have hut : e.symm true = fun _ : Fin 1 => true := funext fun i => by fin_cases i; rfl
    rw [← Fintype.sum_equiv e.symm
      (fun b => @inner ℂ ℂ _ ((bb84Ket u).ofLp (e.symm b)) ((bb84Ket v).ofLp (e.symm b))) _
      (fun _ => rfl), Fintype.sum_bool, huf, hut]
    have hreal : ∀ w : BB84State, ∀ b : Bool,
        star ((bb84Ket w).ofLp (fun _ : Fin 1 => b)) = (bb84Ket w).ofLp (fun _ : Fin 1 => b) := by
      intro w b
      cases w <;> cases b <;> simp
    simp only [RCLike.inner_apply, ← Complex.star_def, hreal]
    ring
  rw [bb84OverlapSq, hinner]
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hsqc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hsq]
    push_cast
    rfl
  cases s <;> cases t <;>
    simp only [bb84Ket_zero_apply, bb84Ket_one_apply, bb84Ket_plus_apply, bb84Ket_minus_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add, neg_mul, mul_neg, neg_neg, hsqc, reduceCtorEq, false_or, or_false,
      and_self, and_false, false_and, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹)] <;>
    norm_num [hsq]

/-- Born-rule probability that a decoy photon prepared in state `s` passes the receiver's
eavesdropping check after an intercept-and-resend attacker measures and resends in `eveBasis`. -/
noncomputable def interceptResendPassProb (eveBasis : BB84Basis) (s : BB84State) : ℝ :=
  ∑ m ∈ bb84BasisStates eveBasis, bb84OverlapSq s m * bb84OverlapSq m s

/-- **Single-decoy intercept-and-resend survival probability (`main.tex:234`)**: averaged over a
uniformly random BB84 decoy photon `s ∈ {|0⟩, |1⟩, |+⟩, |-⟩}`, the attacker escapes detection on a
single decoy with probability exactly `3 / 4` (detection probability `1 / 4`), regardless of which
basis `eveBasis` the attacker chooses. -/
theorem interceptResend_single_pass_prob (eveBasis : BB84Basis) :
    (1 / 4 : ℝ) * ∑ s : BB84State, interceptResendPassProb eveBasis s = 3 / 4 := by
  have huniv : (Finset.univ : Finset BB84State) = {.zero, .one, .plus, .minus} := rfl
  rw [huniv]
  cases eveBasis <;>
    simp [interceptResendPassProb, bb84BasisStates, bb84OverlapSq_eval] <;>
    norm_num

/-- **Multi-decoy detection probability (`main.tex:234`)**: over `δ` independent decoy photons,
the probability `1 - (3/4)^δ` of detecting an intercept-and-resend eavesdropper converges to `1`
as `δ → ∞`. -/
theorem interceptResend_detection_prob_tendsto_one :
    Tendsto (fun δ : ℕ => 1 - (3 / 4 : ℝ) ^ δ) atTop (nhds 1) := by
  have h0 : Tendsto (fun δ : ℕ => (3 / 4 : ℝ) ^ δ) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub h0

end ExternalAttacks

/-! ### Section 3.2.2: 3-Party MPC Model & Internal Attacks (Theorems 1–3, `main.tex:239-258`) -/

section InternalAttacks

/-- Party indices for the 3-party `qOLE` protocol: `0` = Alice, `1` = Bob, `2` = TP. -/
abbrev qoleAlice : Fin 3 := 0
/-- Bob's party index in `qOLE`. -/
abbrev qoleBob : Fin 3 := 1
/-- Third party `TP`'s index in `qOLE`. -/
abbrev qoleTP : Fin 3 := 2

/-- Input types for the 3 parties in `qOLE`: Alice holds `α : ZMod p`, Bob holds
`f : LinearFun (ZMod p)`, and TP has no secret input (`Unit`). -/
abbrev QOLEIn (p : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => ZMod p
  | ⟨1, _⟩ => LinearFun (ZMod p)
  | ⟨2, _⟩ => Unit

/-- Random coin types in `qOLE`: Alice and Bob are deterministic (`Unit`) and TP samples
`(S, d) : LinearFun (ZMod p) × ZMod p`. -/
abbrev QOLECoins (p : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => LinearFun (ZMod p) × ZMod p

instance (p : ℕ) [NeZero p] : ∀ i : Fin 3, Fintype (QOLECoins p i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨2, _⟩ => inferInstanceAs (Fintype (LinearFun (ZMod p) × ZMod p))

instance (p : ℕ) : ∀ i : Fin 3, Nonempty (QOLECoins p i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty Unit)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty Unit)
  | ⟨2, _⟩ => inferInstanceAs (Nonempty (LinearFun (ZMod p) × ZMod p))

/-- Output types in `qOLE`: Alice outputs `f(α) : ZMod p`, while Bob and TP output `Unit`. -/
abbrev QOLEOut (p : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => ZMod p
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => Unit

/-- The 4-round communication schedule of `qOLE` over private pairwise channels
(`main.tex:131-152`):
1. TP → Bob: `S : LinearFun (ZMod p)`
2. TP → Alice: `(d, g) : ZMod p × ZMod p`
3. Alice → Bob: `l : ZMod p`
4. Bob → Alice: `V : LinearFun (ZMod p)` -/
abbrev qoleSchedule (p : ℕ) : Schedule 3 noOracleSpec :=
  [ .message qoleTP qoleBob (LinearFun (ZMod p)),
    .message qoleTP qoleAlice (ZMod p × ZMod p),
    .message qoleAlice qoleBob (ZMod p),
    .message qoleBob qoleAlice (LinearFun (ZMod p)) ]

/-- The deterministic 3-party OLE functionality `(α, f, ()) ↦ (f(α), (), ())`. -/
def qoleFunctionality (p : ℕ) (x : (i : Fin 3) → QOLEIn p i) : (i : Fin 3) → QOLEOut p i
  | ⟨0, _⟩ => (x qoleBob).eval (x qoleAlice)
  | ⟨1, _⟩ => ()
  | ⟨2, _⟩ => ()

/-- The synchronous 3-party `qOLE` protocol over `Cslib.Crypto.Protocols.MPC`. -/
noncomputable def qoleProtocol (p : ℕ) [NeZero p] :
    Protocol 3 noOracleSpec (qoleSchedule p) (QOLEIn p) (QOLECoins p) (QOLEOut p) where
  sampleCoins
    | ⟨0, _⟩ => pure ()
    | ⟨1, _⟩ => pure ()
    | ⟨2, _⟩ => uniform (LinearFun (ZMod p) × ZMod p)
  steps :=
    .message (fun stTP => stTP.2.1) <|
    .message (fun stTP => (stTP.1.2.2, stTP.1.2.1.eval stTP.1.2.2)) <|
    .message (fun stA => stA.1.1.1 - (stA.2 rfl).1) <|
    .message (fun stB => stB.1.1.1.1.qoleV (stB.1.1.2 rfl) (stB.2 rfl)) <|
    .done fun i st =>
      match i with
      | ⟨0, _⟩ => (st.2 rfl).eval (st.1.1.2 rfl).1 - (st.1.1.2 rfl).2
      | ⟨1, _⟩ => ()
      | ⟨2, _⟩ => ()

/-- Helper: sampling `qoleProtocol`'s independent party coins is equivalent to sampling TP's
coins `(S, d)` uniformly from `LinearFun (ZMod p) × ZMod p`. -/
private def qoleCoinsOfTP {p : ℕ} (sd : LinearFun (ZMod p) × ZMod p) :
    (i : Fin 3) → QOLECoins p i
  | ⟨0, _⟩ => ()
  | ⟨1, _⟩ => ()
  | ⟨2, _⟩ => sd

private theorem eval_pi_qoleCoins (p : ℕ) [NeZero p] :
    ProbComp.eval (OracleComp.pi (qoleProtocol p).sampleCoins) =
      (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map qoleCoinsOfTP := by
  have heq : ∀ i : Fin 3,
      ProbComp.eval ((qoleProtocol p).sampleCoins i) = PMF.uniformOfFintype (QOLECoins p i) := by
    intro i
    fin_cases i
    · exact (Probability.PMF.uniformOfFintype_unit).symm
    · exact (Probability.PMF.uniformOfFintype_unit).symm
    · exact ProbComp.eval_uniform _
  rw [ProbComp.eval_pi_congr (q := fun i => uniform (QOLECoins p i)) (fun i => by
    rw [heq i, ProbComp.eval_uniform]), ProbComp.eval_pi_uniform]
  let e : LinearFun (ZMod p) × ZMod p ≃ ((i : Fin 3) → QOLECoins p i) :=
    { toFun := qoleCoinsOfTP
      invFun := fun r => r qoleTP
      left_inv := fun _ => rfl
      right_inv := fun r => by
        funext i
        fin_cases i <;> rfl }
  have hmap : (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map e =
      PMF.uniformOfFintype ((i : Fin 3) → QOLECoins p i) := by
    rw [← PMF.bind_pure_comp]
    have h := Probability.PMF.uniformOfFintype_bind_bijective (f := e) e.bijective
      (k := PMF.pure) (k' := PMF.pure ∘ e) (fun _ => rfl)
    simpa only [PMF.bind_pure] using h
  exact hmap.symm

/-- Deterministic transcript produced by `qoleProtocol` on inputs `x` and TP coins `(S, d)`. -/
private def qoleRealViews {p : ℕ} (x : (i : Fin 3) → QOLEIn p i)
    (sd : LinearFun (ZMod p) × ZMod p) :
    (i : Fin 3) → PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) i :=
  let S := sd.1
  let d := sd.2
  let g := S.eval d
  let l := x qoleAlice - d
  let V := (x qoleBob).qoleV S l
  fun i =>
    { input := x i
      coins := qoleCoinsOfTP sd i
      received :=
        (Round.deliverMessage (spec := noOracleSpec) (sender := qoleTP) (receiver := qoleBob) S i,
         Round.deliverMessage (spec := noOracleSpec) (sender := qoleTP) (receiver := qoleAlice)
           (d, g) i,
         Round.deliverMessage (spec := noOracleSpec) (sender := qoleAlice) (receiver := qoleBob)
           l i,
         Round.deliverMessage (spec := noOracleSpec) (sender := qoleBob) (receiver := qoleAlice)
           V i,
         ()) }

private theorem qoleProtocol_evalWith_eq (p : ℕ) [NeZero p] (x : (i : Fin 3) → QOLEIn p i) :
    (qoleProtocol p).evalWith noOracleWorld x =
      (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map fun sd =>
        (qoleRealViews x sd, qoleFunctionality p x) := by
  rw [Protocol.evalWith_eq, eval_pi_qoleCoins, PMF.bind_map]
  have hsteps : ∀ sd : LinearFun (ZMod p) × ZMod p,
      ((qoleProtocol p).steps.evalWith noOracleWorld
        (fun i => (x i, qoleCoinsOfTP sd i))).map (fun recv =>
          let views : (i : Fin 3) → PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) i :=
            fun i => ⟨x i, qoleCoinsOfTP sd i, recv i⟩
          (views, fun i => (qoleProtocol p).outputOfView i (views i))) =
      PMF.pure (qoleRealViews x sd, qoleFunctionality p x) := by
    intro sd
    simp only [qoleProtocol, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
    congr 1
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      · change ((x qoleBob).qoleV sd.1 (x qoleAlice - sd.2)).eval sd.2 - sd.1.eval sd.2 =
          (x qoleBob).eval (x qoleAlice)
        exact qole_correctness (x qoleBob) sd.1 (x qoleAlice) sd.2
      · rfl
      · rfl
  rw [← PMF.bind_pure_comp]
  congr 1
  funext sd
  exact hsteps sd

/-- **MPC output correctness of `qoleProtocol`**: every supported execution computes the exact
deterministic OLE functionality `(α, f, ()) ↦ (f(α), (), ())`. -/
theorem qoleProtocol_correct (p : ℕ) [NeZero p] (x : (i : Fin 3) → QOLEIn p i)
    (r : ((i : Fin 3) → PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) i) ×
      ((i : Fin 3) → QOLEOut p i))
    (hr : r ∈ ((qoleProtocol p).evalWith noOracleWorld x).support) :
    r.2 = qoleFunctionality p x := by
  rw [qoleProtocol_evalWith_eq, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨sd, _, rfl⟩
  rfl

/-- Explicit Alice view constructed from `(α, y, d, g, V₁)` where `V₀ = g + y - V₁ * d`. -/
private def qoleAliceSimView {p : ℕ} (α y : ZMod p) (d g V₁ : ZMod p) :
    PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) qoleAlice where
  input := α
  coins := ()
  received :=
    (fun h => False.elim ((by decide : qoleAlice ≠ qoleBob) h),
     fun _ => (d, g),
     fun h => False.elim ((by decide : qoleAlice ≠ qoleBob) h),
     fun _ => ⟨V₁, g + y - V₁ * d⟩,
     ())

/-- Explicit Bob view constructed from `(f, S, l)`. -/
private def qoleBobSimView {p : ℕ} (f : LinearFun (ZMod p)) (S : LinearFun (ZMod p))
    (l : ZMod p) :
    PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) qoleBob where
  input := f
  coins := ()
  received :=
    (fun _ => S,
     fun h => False.elim ((by decide : qoleBob ≠ qoleAlice) h),
     fun _ => l,
     fun h => False.elim ((by decide : qoleBob ≠ qoleAlice) h),
     ())

/-- Explicit TP view constructed from `(S, d)`. -/
private def qoleTPSimView {p : ℕ} (sd : LinearFun (ZMod p) × ZMod p) :
    PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) qoleTP where
  input := ()
  coins := sd
  received :=
    (fun h => False.elim ((by decide : qoleTP ≠ qoleBob) h),
     fun h => False.elim ((by decide : qoleTP ≠ qoleAlice) h),
     fun h => False.elim ((by decide : qoleTP ≠ qoleBob) h),
     fun h => False.elim ((by decide : qoleTP ≠ qoleAlice) h),
     ())

/-- Helper constructing party `j`'s simulated view from sampled randomness. -/
private def qoleSimViewAt {p : ℕ} (d g V₁ : ZMod p) (S : LinearFun (ZMod p)) (l : ZMod p)
    (sd : LinearFun (ZMod p) × ZMod p) :
    (j : Fin 3) → QOLEIn p j → QOLEOut p j →
      PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) j
  | ⟨0, _⟩, α, y => qoleAliceSimView α y d g V₁
  | ⟨1, _⟩, f, _ => qoleBobSimView f S l
  | ⟨2, _⟩, _, _ => qoleTPSimView sd

/-- Single-party coalition simulator for `qoleProtocol` covering `∅`, `{Alice}`, `{Bob}`, and
`{TP}` (and returning a dummy view on larger coalitions, which are outside `I.card ≤ 1`). -/
noncomputable def qoleSim (p : ℕ) [NeZero p] (I : Finset (Fin 3)) :
    CoalitionSimulator (qoleSchedule p) (QOLEIn p) (QOLECoins p) (QOLEOut p) I :=
  fun xI yI => do
    let d ← uniform (ZMod p)
    let g ← uniform (ZMod p)
    let V₁ ← uniform (ZMod p)
    let S ← uniform (LinearFun (ZMod p))
    let l ← uniform (ZMod p)
    let sd ← uniform (LinearFun (ZMod p) × ZMod p)
    return fun i => qoleSimViewAt d g V₁ S l sd i.1 (xI i) (yI i)

/-- Bijection between TP's coins `(S, d)` and Alice's independent view coordinates `(d, g, V₁)`
for fixed `(f, α)`: `(a₁, b₁, d) ↦ (d, a₁ d + b₁, a + a₁)`. -/
private def qoleAliceCoinEquiv {p : ℕ} (f : LinearFun (ZMod p)) :
    (LinearFun (ZMod p) × ZMod p) ≃ (ZMod p × ZMod p × ZMod p) where
  toFun sd := (sd.2, sd.1.eval sd.2, f.slope + sd.1.slope)
  invFun t := (⟨t.2.2 - f.slope, t.2.1 - (t.2.2 - f.slope) * t.1⟩, t.1)
  left_inv sd := by
    rcases sd with ⟨⟨a₁, b₁⟩, d⟩
    apply Prod.ext
    · ext
      · simp only [add_sub_cancel_left]
      · simp only [LinearFun.eval, add_sub_cancel_left, add_sub_cancel_left]
    · rfl
  right_inv t := by
    rcases t with ⟨d, g, V₁⟩
    simp only [LinearFun.eval, add_sub_cancel, add_sub_cancel]

/-- Bijection between TP's coins `(S, d)` and Bob's view coordinates `(S, α - d)` for fixed `α`. -/
private def qoleBobCoinEquiv {p : ℕ} (α : ZMod p) :
    (LinearFun (ZMod p) × ZMod p) ≃ (LinearFun (ZMod p) × ZMod p) where
  toFun sd := (sd.1, α - sd.2)
  invFun sl := (sl.1, α - sl.2)
  left_inv sd := by
    rcases sd with ⟨S, d⟩
    simp only [sub_sub_cancel]
  right_inv sl := by
    rcases sl with ⟨S, l⟩
    simp only [sub_sub_cancel]

/-- **1-private perfect semi-honest security of `qOLE`** (`main.tex:241-257`): for every single
corrupted party (`I.card ≤ 1`, i.e., Alice alone, Bob alone, or TP alone), the real joint
view-and-output distribution of `qoleProtocol` equals the ideal distribution simulated by
`qoleSim`. -/
theorem qoleProtocol_perfectSemiHonestPrivateLe_one (p : ℕ) [NeZero p] :
    PerfectSemiHonestPrivateLe 1 (qoleProtocol p) noOracleWorld
      (Functionality.ofDeterministic (qoleFunctionality p)) (qoleSim p) := by
  refine perfectSemiHonestPrivateLe_of_deterministic 1 (qoleProtocol p) noOracleWorld
    (qoleFunctionality p) (qoleSim p) ?_ (qoleProtocol_correct p)
  intro I hI x
  rw [qoleProtocol_evalWith_eq, PMF.map_comp]
  have hcases : I = ∅ ∨ I = {qoleAlice} ∨ I = {qoleBob} ∨ I = {qoleTP} := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hI with ⟨a, ha⟩
    rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
    · exact Or.inl rfl
    · fin_cases a
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hcases with rfl | rfl | rfl | rfl
  · -- Empty coalition `∅`
    have hsub : Subsingleton ((i : (∅ : Finset (Fin 3))) →
        PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) i) := by
      constructor
      intro u v
      funext ⟨i, hi⟩
      exact (Finset.notMem_empty i hi).elim
    ext u
    have h1 : ProbComp.eval (qoleSim p ∅ (Finset.restrict ∅ x)
        (Finset.restrict ∅ (qoleFunctionality p x))) = PMF.pure u := by
      ext v
      have hvu : v = u := Subsingleton.elim v u
      subst hvu
      rw [PMF.pure_apply_self]
      have htsum := (ProbComp.eval (qoleSim p ∅ (Finset.restrict ∅ x)
        (Finset.restrict ∅ (qoleFunctionality p x)))).tsum_coe
      rwa [tsum_eq_single v (fun w hw => (hw (Subsingleton.elim w v)).elim)] at htsum
    have h2 : (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map
        ((fun r : ((i : Fin 3) → _) × ((i : Fin 3) → _) => Finset.restrict ∅ r.1) ∘
          fun sd => (qoleRealViews x sd, qoleFunctionality p x)) = PMF.pure u := by
      ext v
      have hvu : v = u := Subsingleton.elim v u
      subst hvu
      rw [PMF.pure_apply_self]
      have htsum := ((PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map
        ((fun r : ((i : Fin 3) → _) × ((i : Fin 3) → _) => Finset.restrict ∅ r.1) ∘
          fun sd => (qoleRealViews x sd, qoleFunctionality p x))).tsum_coe
      rwa [tsum_eq_single v (fun w hw => (hw (Subsingleton.elim w v)).elim)] at htsum
    rw [h1, h2]
  · -- Corrupted Alice (`I = {qoleAlice}`)
    have hsim : ProbComp.eval (qoleSim p {qoleAlice} (Finset.restrict {qoleAlice} x)
        (Finset.restrict {qoleAlice} (qoleFunctionality p x))) =
        (PMF.uniformOfFintype (ZMod p × ZMod p × ZMod p)).map (fun t =>
          singletonView (qoleAliceSimView (x qoleAlice) ((x qoleBob).eval (x qoleAlice))
            t.1 t.2.1 t.2.2)) := by
      simp only [qoleSim, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      have hfn : ∀ d g V₁ S l sd,
          (fun i : ({qoleAlice} : Finset (Fin 3)) =>
            qoleSimViewAt d g V₁ S l sd i.1 (Finset.restrict {qoleAlice} x i)
              (Finset.restrict {qoleAlice} (qoleFunctionality p x) i)) =
          singletonView (qoleAliceSimView (x qoleAlice) ((x qoleBob).eval (x qoleAlice))
            d g V₁) := by
        intro d g V₁ S l sd
        funext ⟨i, hi⟩
        have hi0 : i = qoleAlice := Finset.mem_singleton.mp hi
        subst hi0
        rfl
      simp only [hfn, PMF.bind_const]
      have hinner : ∀ d : ZMod p,
          ((PMF.uniformOfFintype (ZMod p)).bind fun g =>
            (PMF.uniformOfFintype (ZMod p)).bind fun V₁ =>
              PMF.pure (singletonView (qoleAliceSimView (x qoleAlice)
                ((x qoleBob).eval (x qoleAlice)) d g V₁))) =
          (PMF.uniformOfFintype (ZMod p × ZMod p)).map fun gv =>
            singletonView (qoleAliceSimView (x qoleAlice) ((x qoleBob).eval (x qoleAlice))
              d gv.1 gv.2) := by
        intro d
        simpa only [← PMF.bind_pure_comp, Function.comp_def] using
          (Probability.PMF.uniformOfFintype_bind_map (α := ZMod p) (β := ZMod p) fun g V₁ =>
            singletonView (qoleAliceSimView (x qoleAlice) ((x qoleBob).eval (x qoleAlice))
              d g V₁))
      simp only [hinner]
      exact Probability.PMF.uniformOfFintype_bind_map (α := ZMod p) (β := ZMod p × ZMod p)
        fun d gv => singletonView (qoleAliceSimView (x qoleAlice) ((x qoleBob).eval (x qoleAlice))
          d gv.1 gv.2)
    rw [hsim, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective (f := qoleAliceCoinEquiv (x qoleBob))
      (qoleAliceCoinEquiv (x qoleBob)).bijective fun sd => ?_
    dsimp only [Function.comp_apply]
    congr 1
    funext ⟨i, hi⟩
    have hi0 : i = qoleAlice := Finset.mem_singleton.mp hi
    subst hi0
    apply PartyView.ext
    · rfl
    · rfl
    · refine Prod.ext (Round.received_message_eq_of_ne (by decide : qoleAlice ≠ qoleBob) _ _) <|
        Prod.ext (Round.received_message_ext fun _ => rfl) <|
        Prod.ext (Round.received_message_eq_of_ne (by decide : qoleAlice ≠ qoleBob) _ _) <|
        Prod.ext (Round.received_message_ext fun _ => ?_) rfl
      ext
      · change (x qoleBob).slope + sd.1.slope = (x qoleBob).slope + sd.1.slope
        rfl
      · change (x qoleBob).slope * (x qoleAlice - sd.2) + (x qoleBob).intercept + sd.1.intercept =
          sd.1.eval sd.2 + (x qoleBob).eval (x qoleAlice) -
            ((x qoleBob).slope + sd.1.slope) * sd.2
        simp only [LinearFun.eval]
        ring
  · -- Corrupted Bob (`I = {qoleBob}`)
    have hsim : ProbComp.eval (qoleSim p {qoleBob} (Finset.restrict {qoleBob} x)
        (Finset.restrict {qoleBob} (qoleFunctionality p x))) =
        (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map (fun sl =>
          singletonView (qoleBobSimView (x qoleBob) sl.1 sl.2)) := by
      simp only [qoleSim, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      have hfn : ∀ d g V₁ S l sd,
          (fun i : ({qoleBob} : Finset (Fin 3)) =>
            qoleSimViewAt d g V₁ S l sd i.1 (Finset.restrict {qoleBob} x i)
              (Finset.restrict {qoleBob} (qoleFunctionality p x) i)) =
          singletonView (qoleBobSimView (x qoleBob) S l) := by
        intro d g V₁ S l sd
        funext ⟨i, hi⟩
        have hi1 : i = qoleBob := Finset.mem_singleton.mp hi
        subst hi1
        rfl
      simp only [hfn, PMF.bind_const]
      simpa only [← PMF.bind_pure_comp, Function.comp_def] using
        (Probability.PMF.uniformOfFintype_bind_map (α := LinearFun (ZMod p)) (β := ZMod p)
          fun S l => singletonView (qoleBobSimView (x qoleBob) S l))
    rw [hsim, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective (f := qoleBobCoinEquiv (x qoleAlice))
      (qoleBobCoinEquiv (x qoleAlice)).bijective fun sd => ?_
    dsimp only [Function.comp_apply]
    congr 1
    funext ⟨i, hi⟩
    have hi1 : i = qoleBob := Finset.mem_singleton.mp hi
    subst hi1
    apply PartyView.ext
    · rfl
    · rfl
    · refine Prod.ext (Round.received_message_ext fun _ => rfl) <|
        Prod.ext (Round.received_message_eq_of_ne (by decide : qoleBob ≠ qoleAlice) _ _) <|
        Prod.ext (Round.received_message_ext fun _ => rfl) <|
        Prod.ext (Round.received_message_eq_of_ne (by decide : qoleBob ≠ qoleAlice) _ _) rfl
  · -- Corrupted TP (`I = {qoleTP}`)
    have hsim : ProbComp.eval (qoleSim p {qoleTP} (Finset.restrict {qoleTP} x)
        (Finset.restrict {qoleTP} (qoleFunctionality p x))) =
        (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map (fun sd =>
          singletonView (qoleTPSimView sd)) := by
      simp only [qoleSim, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      have hfn : ∀ d g V₁ S l sd,
          (fun i : ({qoleTP} : Finset (Fin 3)) =>
            qoleSimViewAt d g V₁ S l sd i.1 (Finset.restrict {qoleTP} x i)
              (Finset.restrict {qoleTP} (qoleFunctionality p x) i)) =
          singletonView (qoleTPSimView sd) := by
        intro d g V₁ S l sd
        funext ⟨i, hi⟩
        have hi2 : i = qoleTP := Finset.mem_singleton.mp hi
        subst hi2
        rfl
      simp only [hfn, PMF.bind_const]
      exact (PMF.bind_pure_comp _ _).symm
    rw [hsim]
    congr 1
    funext sd
    funext ⟨i, hi⟩
    have hi2 : i = qoleTP := Finset.mem_singleton.mp hi
    subst hi2
    apply PartyView.ext
    · rfl
    · rfl
    · refine Prod.ext (Round.received_message_eq_of_ne (by decide : qoleTP ≠ qoleBob) _ _) <|
        Prod.ext (Round.received_message_eq_of_ne (by decide : qoleTP ≠ qoleAlice) _ _) <|
        Prod.ext (Round.received_message_eq_of_ne (by decide : qoleTP ≠ qoleBob) _ _) <|
        Prod.ext (Round.received_message_eq_of_ne (by decide : qoleTP ≠ qoleAlice) _ _) rfl

/-- Zero semi-honest distinguishing advantage for every single corrupted party (`i : Fin 3`) in
`qoleProtocol`. -/
theorem qoleProtocol_semiHonestAdvantage_zero (p : ℕ) [NeZero p] (i : Fin 3)
    (x : (j : Fin 3) → QOLEIn p j)
    (D : ((j : ({i} : Finset (Fin 3))) →
        PartyView (QOLEIn p) (QOLECoins p) (qoleSchedule p) j) ×
      ((j : Fin 3) → QOLEOut p j) → ProbComp Bool) :
    semiHonestAdvantage (qoleProtocol p) noOracleWorld
      (Functionality.ofDeterministic (qoleFunctionality p)) {i} (qoleSim p {i}) x D = 0 :=
  (qoleProtocol_perfectSemiHonestPrivateLe_one p).semiHonestAdvantage_eq_zero (I := {i})
    (by simp) x D

/-- Classical view distribution of Alice `(d, g, V)` in `qOLE` on inputs `(f, α)`. -/
noncomputable def qoleAliceViewDist {p : ℕ} [NeZero p] (f : LinearFun (ZMod p)) (α : ZMod p) :
    PMF (ZMod p × ZMod p × LinearFun (ZMod p)) :=
  (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map fun sd =>
    (sd.2, sd.1.eval sd.2, f.qoleV sd.1 (α - sd.2))

/-- Classical view distribution of Bob `(S, l)` in `qOLE` on inputs `(f, α)`. -/
noncomputable def qoleBobViewDist {p : ℕ} [NeZero p] (_f : LinearFun (ZMod p)) (α : ZMod p) :
    PMF (LinearFun (ZMod p) × ZMod p) :=
  (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map fun sd =>
    (sd.1, α - sd.2)

/-- Classical view distribution of TP `(S, d, g)` in `qOLE` on inputs `(f, α)`. -/
noncomputable def qoleTPViewDist {p : ℕ} [NeZero p] (_f : LinearFun (ZMod p)) (_α : ZMod p) :
    PMF (LinearFun (ZMod p) × ZMod p × ZMod p) :=
  (PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p)).map fun sd =>
    (sd.1, sd.2, sd.1.eval sd.2)

/-- **Theorem 1 (`main.tex:241-245`): Alice cannot obtain `f(x)`**.
1. *Classical privacy*: any two linear functions `f₁, f₂` agreeing at `α` (`f₁(α) = f₂(α)`) induce
   the exact same distribution on Alice's view `(d, g, V)`.
2. *Quantum channel secrecy*: over uniformly random `K_B`, the key-averaged eavesdropped state of
   `|S'(x)⟩` (even jointly with an arbitrary reference system `κ`) is completely decoupled from `S`
   as `I / 2^(2k) ⊗ Tr_A ρ`.
3. *MPC zero advantage*: Alice has distinguishing advantage `0` against `qoleSim p {qoleAlice}`. -/
theorem theorem_1_qole_alice_privacy {p k : ℕ} [NeZero p] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f₁ f₂ : LinearFun (ZMod p)) (α : ZMod p) (heval : f₁.eval α = f₂.eval α)
    {ρ₁ ρ₂ : Matrix ((Fin (k + k) → Bool) × κ) ((Fin (k + k) → Bool) × κ) ℂ}
    (href : partialTraceLeft ρ₁ = partialTraceLeft ρ₂) :
    qoleAliceViewDist f₁ α = qoleAliceViewDist f₂ α ∧
      qotpAverageCiphertextWith ρ₁ = qotpAverageCiphertextWith ρ₂ := by
  refine ⟨?_, qotp_perfect_secrecy_with_ref href⟩
  have hsim : ∀ f : LinearFun (ZMod p),
      qoleAliceViewDist f α =
        (PMF.uniformOfFintype (ZMod p × ZMod p × ZMod p)).map fun t =>
          (t.1, t.2.1, ⟨t.2.2, t.2.1 + f.eval α - t.2.2 * t.1⟩) := by
    intro f
    rw [qoleAliceViewDist, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.uniformOfFintype_bind_bijective (f := qoleAliceCoinEquiv f)
      (qoleAliceCoinEquiv f).bijective fun sd => ?_
    dsimp only [Function.comp_apply]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext
    · rfl
    · change f.slope * (α - sd.2) + f.intercept + sd.1.intercept =
        sd.1.eval sd.2 + f.eval α - (f.slope + sd.1.slope) * sd.2
      simp only [LinearFun.eval]
      ring
  rw [hsim f₁, hsim f₂, heval]

/-- **Theorem 2 (`main.tex:246-251`): Bob cannot obtain `α` and `f(α)`**.
1. *Classical privacy*: Bob's view `(S, l)` is uniformly distributed on
   `LinearFun (ZMod p) × ZMod p` and identical for all inputs `α₁, α₂` (revealing nothing about
   `α` or `f(α)`).
2. *Quantum channel secrecy*: over uniformly random `K_A`, the key-averaged eavesdropped state of
   `(|d'⟩, |g'⟩)` (even jointly with an arbitrary reference system `κ`) is decoupled from
   `(d, g)`. -/
theorem theorem_2_qole_bob_privacy {p k : ℕ} [NeZero p] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : LinearFun (ZMod p)) (α₁ α₂ : ZMod p)
    {ρ₁ ρ₂ : Matrix ((Fin (k + k) → Bool) × κ) ((Fin (k + k) → Bool) × κ) ℂ}
    (href : partialTraceLeft ρ₁ = partialTraceLeft ρ₂) :
    qoleBobViewDist f α₁ = PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p) ∧
      qoleBobViewDist f α₁ = qoleBobViewDist f α₂ ∧
      qotpAverageCiphertextWith ρ₁ = qotpAverageCiphertextWith ρ₂ := by
  have hunif : ∀ α : ZMod p,
      qoleBobViewDist f α = PMF.uniformOfFintype (LinearFun (ZMod p) × ZMod p) := by
    intro α
    rw [qoleBobViewDist, ← PMF.bind_pure_comp]
    have h := Probability.PMF.uniformOfFintype_bind_bijective (f := qoleBobCoinEquiv α)
      (qoleBobCoinEquiv α).bijective (k := PMF.pure)
      (k' := PMF.pure ∘ fun sd : LinearFun (ZMod p) × ZMod p => (sd.1, α - sd.2))
      (fun _ => rfl)
    simpa only [PMF.bind_pure] using h
  exact ⟨hunif α₁, (hunif α₁).trans (hunif α₂).symm, qotp_perfect_secrecy_with_ref href⟩

/-- **Theorem 3 (`main.tex:253-257`): TP cannot obtain `f(x)`, `α`, and `f(α)`**.
1. *Classical privacy*: TP receives no classical messages in `qOLE.Comp`, so its view `(S, d, g)`
   is identically distributed for all `(f₁, α₁)` and `(f₂, α₂)`.
2. *Quantum channel secrecy*: when `|l⟩` (`k` qubits) and `|V(x)⟩` (`2k` qubits) are encrypted
   under independent uniform `qOTP` keys `K_{AB}^{(1)}, K_{AB}^{(2)}` (combined register
   `Fin k ⊕ Fin (k + k)`), TP's key-averaged eavesdropped joint state (even with TP's own internal
   reference system `κ`) is maximally mixed on the ciphertexts and completely independent of
   `(f, α, f(α))`. -/
theorem theorem_3_qole_tp_privacy {p k : ℕ} [NeZero p] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f₁ f₂ : LinearFun (ZMod p)) (α₁ α₂ : ZMod p)
    {ρ₁ ρ₂ : Matrix (((Fin k ⊕ Fin (k + k)) → Bool) × κ) (((Fin k ⊕ Fin (k + k)) → Bool) × κ) ℂ}
    (href : partialTraceLeft ρ₁ = partialTraceLeft ρ₂) :
    qoleTPViewDist f₁ α₁ = qoleTPViewDist f₂ α₂ ∧
      qotpAverageCiphertextWith ρ₁ = qotpAverageCiphertextWith ρ₂ :=
  ⟨rfl, qotp_two_register_perfect_secrecy href⟩

end InternalAttacks

/-! ### Section 3.3: `qOLE` Communication Cost (`main.tex:260-264`) -/

section Efficiency

/-- Total number of payload qubits exchanged in one execution of `qOLE` for `k`-bit ring elements:
`2k` (`|S⟩`, TP → Bob) + `2k` (`|d⟩, |g⟩`, TP → Alice) + `k` (`|l⟩`, Alice → Bob) + `2k`
(`|V⟩`, Bob → Alice) = `7k = O(log₂ p)`. -/
def qolePayloadQubits (k : ℕ) : ℕ :=
  2 * k + 2 * k + k + 2 * k

/-- Exact payload qubit count of `qOLE`: `7 * k`. -/
theorem qolePayloadQubits_eq (k : ℕ) : qolePayloadQubits k = 7 * k := by
  unfold qolePayloadQubits
  omega

end Efficiency

end Papers.arxiv_2312_16318
