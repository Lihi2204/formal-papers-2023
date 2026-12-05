module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Kearney, Carlos A Perez-Delgado,
   "Quantum Blockchain Miners Provide Massive Energy Savings", arXiv:2306.03321,
   https://arxiv.org/abs/2306.03321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Papers.arxiv_2306_03321.ErrorCorrection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`prot:2`): Quantum Proof-of-Work Mining and Multi-Solution Grover Analysis

This module formalizes the quantum Proof-of-Work (PoW) mining algorithm from Appendix A
(Algorithm 1 `prot:2`, `main.tex:272-311`) and the Grover search iteration analysis from Section 3
and Section 4 (`main.tex:146,188-201,249,274-276`) of `arXiv:2306.03321` (*Quantum Blockchain
Miners Provide Massive Energy Savings*):

- **Block header input and PoW validity** (`prot:2`, `main.tex:281-295`): full 9-field
  `BlockInput` structure, validity predicate `H(B) ≤ target`, and concrete Bitcoin double-SHA256
  instantiation built directly on `Cslib.Crypto.SHA2.sha256` and `Cslib.BitString.binaryValue`.
- **Exact Algorithm 1 (`prot:2`) Steps 5 and 6(b)-(d)** (`main.tex:300-308`):
  - `hadamardRegister n` (`Cslib.Quantum.hadamardTransform`) and circuit realization
    `Cslib.Quantum.hadamardCodes 0 n` preparing the uniform superposition `|s⟩ = H^{⊗n}|0^n⟩`.
  - Zero-state phase shift `zeroPhaseShift n` mapping `|0^n⟩ ↦ |0^n⟩` and `|x⟩ ↦ -|x⟩` for
    `x ≠ 0^n` (`main.tex:306`).
  - Operator identity `H^{⊗n} ∘ R_0 ∘ H^{⊗n} = 2|s⟩⟨s| - I`, plus exact equivalence with
    `Cslib.Quantum.diffusion (2 ^ n)` on the control-`1` subspace via `Cslib.BitString.equivFin`.
- **Multi-solution Grover PoW success probability and quadratic speedup** (`main.tex:188-198,249`):
  built on `Cslib.Quantum.run_grover_of_weight`, proving `powSuccessProb N x k = sin²((2k+1) θ)`,
  near-certain mining `≥ 1 - M / N` in `⌊π / (4θ)⌋ ≤ (π / 4) √(N / M) < √(N / M)` iterations,
  tunable partial-iteration lower bound `(4 / π²) (2k + 1)² (M / N) ≤ powSuccessProb N x k`,
  and the BBBV query lower bound (`Cslib.Quantum.card_sub_two_le`).
- **Formalization note on Algorithm 1 Step 2 (`main.tex:298` vs. `main.tex:192`)**: proves that
  the linear formula `2^256 - D * 2^32` becomes non-positive for `D ≥ 2^224` and disagrees with
  the Methodology formula `M = maxTarget / D` already at `D = 1`.

## Main definitions

- `BlockInput`: 9-field miner block input (`prot:2`, `main.tex:282-293`).
- `doubleSha256`, `fixedBytesToNat`, `bitcoinHashNat`, `blockHeaderBytes`: concrete Bitcoin
  double-SHA256 PoW instantiation via `Cslib.Crypto.SHA2.sha256`.
- `hadamardRegister`, `uniformQubits`, `zeroPhaseShift`, `algorithmDiffusion`: exact unitary
  operators of Algorithm 1 Steps 5 and 6(b)-(d).
- `powSuccessProb`: probability of measuring a valid nonce after `k` Grover PoW iterations.
- `algorithmTargetExpr`: literal target formula `2^256 - D * 2^32` from `main.tex:298`.

## Main results

- `hadamardCodes_run_zero_eq_uniformQubits`: the `n`-gate Hadamard circuit prepares `uniformQubits`.
- `algorithmDiffusion_eq_reflection` and `embedControlOne_algorithmDiffusion`: Algorithm 1's
  `H^{⊗n} R_0 H^{⊗n}` equals `2|s⟩⟨s| - I` and intertwines `Cslib.Quantum.diffusion (2 ^ n)`.
- `powSuccessProb_eq_sin_sq` and `powGrover_near_certain_success`: exact multi-solution Grover
  PoW amplification achieving `≥ 1 - M / N` in `≤ (π / 4) √(N / M) < √(N / M)` iterations.
- `powGrover_partial_iterations_lower_bound`: quadratic partial-iteration amplification bound.
- `algorithmTargetExpr_nonpos_of_ge` and `algorithmTargetExpr_ne_methodologyTargetCount`:
  formalization-note witnesses comparing `main.tex:298` and `main.tex:192`.
-/

public section

namespace Papers.arxiv_2306_03321

open Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.SHA2 Finset

/-! ### Block Structure and Bitcoin Double-SHA256 PoW (`prot:2`, `main.tex:281-295`) -/

/-- The 9-field miner block input specified in Algorithm 1 (`prot:2`, `main.tex:282-293`). -/
@[ext] structure BlockInput where
  /-- Protocol version number (`main.tex:284`). -/
  version : ℕ
  /-- 256-bit hash of the previous block (`main.tex:285`). -/
  prevBlockHash : FixedBytes 32
  /-- 256-bit Merkle root hash of included transactions (`main.tex:286`). -/
  merkleRoot : FixedBytes 32
  /-- Block timestamp (`main.tex:287`). -/
  timestamp : ℕ
  /-- Encoded difficulty target `D` (`main.tex:288`). -/
  difficultyTarget : ℕ
  /-- Searchable nonce `i` (`main.tex:289`). -/
  nonce : ℕ
  /-- Serialized block size (`main.tex:290`). -/
  blockSize : ℕ
  /-- Transaction counter (`main.tex:291`). -/
  txCounter : ℕ
  /-- List of transactions `T₁, ..., Tₙ` (`main.tex:292`). -/
  transactions : List (List Byte)

/-- Replace the nonce field of a candidate block while keeping all other header and body fields
fixed (`prot:2`, `main.tex:289,297`). -/
@[expose] def BlockInput.withNonce (B : BlockInput) (i : ℕ) : BlockInput :=
  { B with nonce := i }

/-- Proof-of-Work validity predicate `H(B) ≤ B_target` (`prot:2`, `main.tex:294`). -/
@[expose] def IsValidBlock (H : BlockInput → ℕ) (target : ℕ) (B : BlockInput) : Prop :=
  H B ≤ target

/-- Boolean oracle predicate marking nonce indices `i : Fin N` whose block hash satisfies
`H i ≤ target` (`prot:2` Step 3, `main.tex:299`). -/
@[expose] def powOraclePredicate {N : ℕ} (H : Fin N → ℕ) (target : ℕ) : Fin N → Bool :=
  fun i ↦ decide (H i ≤ target)

/-- Bitcoin double-SHA256 hash `SHA256(SHA256(bs))`, built on `Cslib.Crypto.SHA2.sha256`. -/
@[expose] def doubleSha256 (bs : List Byte) : FixedBytes 32 :=
  sha256 (sha256Bytes bs)

/-- Interpret a big-endian `k`-byte array as an unsigned natural number `< 2 ^ (8 * k)` via
`Cslib.BitString.binaryValue` and `Cslib.Crypto.bytesToBitsBE`. -/
@[expose] def fixedBytesToNat {k : ℕ} (b : FixedBytes k) : ℕ :=
  binaryValue (bytesToBitsBE b.toList)

/-- Every `k`-byte digest decodes to a natural number strictly below `2 ^ (8 * k)`. -/
theorem fixedBytesToNat_lt {k : ℕ} (b : FixedBytes k) :
    fixedBytesToNat b < 2 ^ (8 * k) := by
  have hlen : (bytesToBitsBE b.toList).length = 8 * k := by
    rw [length_bytesToBitsBE, FixedBytes.length_toList]
  simpa only [fixedBytesToNat, hlen] using binaryValue_lt_two_pow (bytesToBitsBE b.toList)

/-- Canonical 80-byte Bitcoin block header serialization from a `BlockInput`
(4B version, 32B previous hash, 32B Merkle root, 4B timestamp, 4B difficulty target, 4B nonce). -/
@[expose] def blockHeaderBytes (B : BlockInput) : List Byte :=
  (natToFixedBytesBE 4 B.version).toList ++
    B.prevBlockHash.toList ++
    B.merkleRoot.toList ++
    (natToFixedBytesBE 4 B.timestamp).toList ++
    (natToFixedBytesBE 4 B.difficultyTarget).toList ++
    (natToFixedBytesBE 4 B.nonce).toList

/-- The canonical Bitcoin block header serialization always has length `80` bytes. -/
theorem length_blockHeaderBytes (B : BlockInput) :
    (blockHeaderBytes B).length = 80 := by
  simp [blockHeaderBytes, FixedBytes.length_toList]

/-- Every 80-byte Bitcoin block header is a valid SHA-256 input (`< 2^61` bytes). -/
theorem validSHA256Input_blockHeaderBytes (B : BlockInput) :
    ValidSHA256Input (blockHeaderBytes B) := by
  simp [ValidSHA256Input, length_blockHeaderBytes]

/-- Concrete Bitcoin double-SHA256 numerical hash value of a candidate block. -/
@[expose] def bitcoinHashNat (headerBytes : BlockInput → List Byte) (B : BlockInput) : ℕ :=
  fixedBytesToNat (doubleSha256 (headerBytes B))

/-- Every Bitcoin double-SHA256 hash lies in the 256-bit search space `[0, 2^256)`
(`main.tex:162,197,274`). -/
theorem bitcoinHashNat_lt_pow_256 (headerBytes : BlockInput → List Byte) (B : BlockInput) :
    bitcoinHashNat headerBytes B < 2 ^ 256 := by
  simpa only [bitcoinHashNat] using fixedBytesToNat_lt (doubleSha256 (headerBytes B))

/-! ### Algorithm 1 (`prot:2`) Steps 5 and 6(b)-(d): Hadamard Layer and Diffusion Identity -/

/-- The all-zero `n`-bit string `0^n : Fin n → Bool`. -/
@[expose] def zeroBitString (n : ℕ) : Fin n → Bool :=
  fun _ ↦ false

/-- The `n`-qubit Walsh–Hadamard transform `H^{⊗n}` on `Cslib.Quantum.Qubits n`, defined directly
from `Cslib.Quantum.hadamardTransform`. -/
@[expose] noncomputable def hadamardRegister (n : ℕ) :
    Qubits n →ₗᵢ[ℂ] Qubits n :=
  hadamardTransform (Equiv.prodUnique (Fin n → Bool) Unit).symm

/-- Explicit amplitude formula for `hadamardRegister n` (`H^{⊗n}`). -/
theorem hadamardRegister_apply (n : ℕ) (ψ : Qubits n) (y : Fin n → Bool) :
    (hadamardRegister n ψ).ofLp y =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ∑ a : Fin n → Bool, ((signVal (a ⬝ᵥ y) : ℝ) : ℂ) * ψ.ofLp a := by
  simp [hadamardRegister, hadamardTransform_apply]

/-- Uniform superposition `|s⟩ = H^{⊗n} |0^n⟩` prepared in Step 5 of Algorithm 1
(`prot:2`, `main.tex:301`). -/
@[expose] noncomputable def uniformQubits (n : ℕ) : Qubits n :=
  hadamardRegister n (ket (zeroBitString n))

/-- Every computational basis state in `uniformQubits n` has amplitude `2^{-n/2}`. -/
theorem uniformQubits_apply (n : ℕ) (y : Fin n → Bool) :
    (uniformQubits n).ofLp y = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  have hdot : zeroBitString n ⬝ᵥ y = false := by
    change (0 : Fin n → Bool) ⬝ᵥ y = 0
    exact zero_dotProduct y
  simp [uniformQubits, hadamardRegister, hadamardTransform_ket, hdot, signVal_false]

/-- The uniform superposition `uniformQubits n` has unit norm. -/
theorem norm_uniformQubits (n : ℕ) :
    ‖uniformQubits n‖ = 1 := by
  rw [uniformQubits, (hadamardRegister n).norm_map, norm_ket]

/-- **Circuit realization of Step 5 (`prot:2`, `main.tex:301`)**: executing the explicit `n`-gate
Hadamard circuit `Circuit.ofCodes n (hadamardCodes 0 n)` on `|0^n⟩` produces `uniformQubits n`. -/
theorem hadamardCodes_run_zero_eq_uniformQubits (n : ℕ) :
    Circuit.run (Circuit.ofCodes n (hadamardCodes 0 n)) (zeroBitString n) = uniformQubits n := by
  rw [Circuit.run, eval_hadamardCodes_ket (o := 0) (p := n) (h := by omega)
    (X := zeroBitString n) (hX := fun _ ↦ rfl)]
  have hsqrt_pow : Real.sqrt 2 ^ n = Real.sqrt (2 ^ n) := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (by positivity)]
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, hsqrt_pow]
  have hglue : ∀ r : Fin n → Bool,
      glue (blockEmb 0 (by omega : 0 + n ≤ n)) r (zeroBitString n) = r := by
    intro r
    funext i
    rw [glue_blockEmb_apply]
    have hi : 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + n := ⟨Nat.zero_le _, by simp⟩
    rw [dite_eq_left hi]
    congr 1
  rw [← sum_smul_ket (uniformQubits n)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hglue r, hpow, uniformQubits_apply]

/-- `hadamardRegister n` is self-adjoint on `Qubits n`. -/
theorem hadamardRegister_inner (n : ℕ) (φ ψ : Qubits n) :
    inner ℂ (hadamardRegister n φ) ψ = inner ℂ φ (hadamardRegister n ψ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
    hadamardRegister_apply, map_mul, map_sum, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hsum_comm : ∑ i : Fin n, y i * a i = ∑ i : Fin n, a i * y i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (a i)
  rw [hsum_comm]
  ring

/-- `hadamardRegister n` is an involution: `H^{⊗n} (H^{⊗n} ψ) = ψ`. -/
theorem hadamardRegister_involutive (n : ℕ) (ψ : Qubits n) :
    hadamardRegister n (hadamardRegister n ψ) = ψ := by
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [← hadamardRegister_inner, (hadamardRegister n).inner_map_map]

/-- The phase-shift operator `R₀` of Step 6(c) of Algorithm 1 (`prot:2`, `main.tex:306`),
mapping `|0^n⟩ ↦ |0^n⟩` and `|x⟩ ↦ -|x⟩` for all `x ≠ 0^n`. -/
@[expose] noncomputable def zeroPhaseShift (n : ℕ) : Qubits n →ₗᵢ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦ if x = zeroBitString n then ψ.ofLp x else -ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp

/-- Step 6(c) specification at `|0^n⟩`: `R₀ |0^n⟩ = |0^n⟩` (`main.tex:306`). -/
theorem zeroPhaseShift_ket_zero (n : ℕ) :
    zeroPhaseShift n (ket (zeroBitString n)) = ket (zeroBitString n) := by
  ext x
  simp only [zeroPhaseShift, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, ket_apply]
  split_ifs <;> simp

/-- Step 6(c) specification for `x ≠ 0^n`: `R₀ |x⟩ = -|x⟩` (`main.tex:306`). -/
theorem zeroPhaseShift_ket_ne_zero {n : ℕ} {x : Fin n → Bool} (hx : x ≠ zeroBitString n) :
    zeroPhaseShift n (ket x) = -ket x := by
  ext y
  simp only [zeroPhaseShift, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, PiLp.neg_apply, ket_apply]
  split_ifs with h1 h2
  · exact absurd (h2.symm.trans h1) hx
  · simp
  · rfl
  · simp

/-- Operator decomposition `R₀ ψ = 2 ψ(0^n) |0^n⟩ - ψ`. -/
theorem zeroPhaseShift_eq_reflection (n : ℕ) (ψ : Qubits n) :
    zeroPhaseShift n ψ =
      (2 : ℂ) • (ψ.ofLp (zeroBitString n) • ket (zeroBitString n)) - ψ := by
  ext x
  simp only [zeroPhaseShift, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with hx
  · subst hx; ring
  · ring

/-- Composite diffusion operator `H^{⊗n} ∘ R₀ ∘ H^{⊗n}` from Steps 6(b)-(d) of Algorithm 1
(`prot:2`, `main.tex:305-307`). -/
@[expose] noncomputable def algorithmDiffusion (n : ℕ) : Qubits n →ₗᵢ[ℂ] Qubits n :=
  (hadamardRegister n).comp ((zeroPhaseShift n).comp (hadamardRegister n))

/-- **Exact Grover diffusion identity for Algorithm 1 Steps 6(b)-(d)** (`prot:2`,
`main.tex:305-307`):
`H^{⊗n} R₀ H^{⊗n} ψ = 2 ⟨s, ψ⟩ |s⟩ - ψ`, the reflection about the uniform superposition `|s⟩`. -/
theorem algorithmDiffusion_eq_reflection (n : ℕ) (ψ : Qubits n) :
    algorithmDiffusion n ψ =
      (2 : ℂ) • (inner ℂ (uniformQubits n) ψ • uniformQubits n) - ψ := by
  have hcoord : (hadamardRegister n ψ).ofLp (zeroBitString n) = inner ℂ (uniformQubits n) ψ := by
    rw [hadamardRegister_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, RCLike.star_def, uniformQubits_apply, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdot : a ⬝ᵥ zeroBitString n = false := by
      change a ⬝ᵥ (0 : Fin n → Bool) = 0
      exact dotProduct_zero a
    rw [hdot, signVal_false]
    simp [mul_comm]
  calc
    algorithmDiffusion n ψ
        = hadamardRegister n (zeroPhaseShift n (hadamardRegister n ψ)) := rfl
    _ = hadamardRegister n
          ((2 : ℂ) • ((hadamardRegister n ψ).ofLp (zeroBitString n) • ket (zeroBitString n)) -
            hadamardRegister n ψ) := by
          rw [zeroPhaseShift_eq_reflection]
    _ = (2 : ℂ) • ((hadamardRegister n ψ).ofLp (zeroBitString n) •
          hadamardRegister n (ket (zeroBitString n))) -
          hadamardRegister n (hadamardRegister n ψ) := by
          simp only [map_sub, map_smul]
    _ = (2 : ℂ) • (inner ℂ (uniformQubits n) ψ • uniformQubits n) - ψ := by
          rw [hcoord, hadamardRegister_involutive]
          rfl

/-- Coordinatewise inversion-about-the-mean formula for Algorithm 1's diffusion operator. -/
theorem algorithmDiffusion_apply (n : ℕ) (ψ : Qubits n) (y : Fin n → Bool) :
    (algorithmDiffusion n ψ).ofLp y =
      2 * (((2 ^ n : ℕ) : ℂ)⁻¹ * ∑ a : Fin n → Bool, ψ.ofLp a) - ψ.ofLp y := by
  rw [algorithmDiffusion_eq_reflection]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, uniformQubits_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
    Complex.conj_ofReal]
  have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hsum : ∑ a : Fin n → Bool, ψ.ofLp a * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ∑ a : Fin n → Bool, ψ.ofLp a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [hsum]
  linear_combination (2 * ∑ a : Fin n → Bool, ψ.ofLp a) * hsq

/-- Canonical embedding of an `n`-qubit register `Qubits n` into the control-`1` subspace of
`Cslib.Quantum.State (2 ^ n) Unit` via `Cslib.BitString.equivFin n`. -/
@[expose] noncomputable def embedControlOne (n : ℕ) (ψ : Qubits n) :
    Cslib.Quantum.State (2 ^ n) Unit :=
  WithLp.toLp 2 fun p ↦ if groverControl p then ψ.ofLp ((equivFin n).symm p.1) else 0

/-- `embedControlOne n` sends `uniformQubits n` to `Cslib.Quantum.uniform (2 ^ n)`. -/
theorem embedControlOne_uniformQubits (n : ℕ) :
    embedControlOne n (uniformQubits n) = Cslib.Quantum.uniform (2 ^ n) := by
  ext p
  simp only [embedControlOne, Cslib.Quantum.uniform, PiLp.toLp_apply, uniformQubits_apply,
    Nat.cast_pow, Nat.cast_ofNat]

/-- **Exact equivalence between Algorithm 1's diffusion operator and `Cslib.Quantum.diffusion`**:
embedding `algorithmDiffusion n ψ` into the control-`1` subspace agrees identically with
`Cslib.Quantum.diffusion (2 ^ n) (embedControlOne n ψ)`. -/
theorem embedControlOne_algorithmDiffusion (n : ℕ) (ψ : Qubits n) :
    embedControlOne n (algorithmDiffusion n ψ) =
      Cslib.Quantum.diffusion (2 ^ n) (embedControlOne n ψ) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  ext p
  rw [diffusion_apply hpos]
  have hsum : ∑ q : Fin (2 ^ n) × Bool × Unit,
      (if groverControl q then (embedControlOne n ψ).ofLp q else 0) =
      ∑ a : Fin n → Bool, ψ.ofLp a := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton,
      groverControl_mk, embedControlOne, PiLp.toLp_apply, ite_true, Bool.false_eq_true, ite_false,
      add_zero]
    exact (equivFin n).symm.sum_comp (fun a : Fin n → Bool ↦ ψ.ofLp a)
  rw [hsum]
  obtain ⟨i, b, u⟩ := p
  cases b
  · simp [embedControlOne, groverControl]
  · simp only [embedControlOne, groverControl_mk, PiLp.toLp_apply, ite_true,
      algorithmDiffusion_apply]

/-! ### Multi-Solution Grover PoW Success & Quadratic Speedup (`main.tex:188-198,249`) -/

/-- Total probability of measuring any valid nonce (any index `i` with `x i = true`) after `k`
iterations of Grover's algorithm on a search space of size `N` (`prot:2` Step 6, `main.tex:302`). -/
@[expose] noncomputable def powSuccessProb (N : ℕ) (x : Fin N → Bool) (k : ℕ) : ℝ :=
  ∑ i : Fin N,
    if x i then regProb (Cslib.Quantum.run (grover N) (Cslib.Quantum.uniform N) x k) i else 0

/-- If no valid nonce exists (`weight x = 0`), the PoW success probability is `0`. -/
theorem powSuccessProb_eq_zero_of_weight_zero (N : ℕ) {x : Fin N → Bool} (h0 : weight x = 0)
    (k : ℕ) :
    powSuccessProb N x k = 0 := by
  have hfalse : ∀ i : Fin N, x i = false := by
    intro i
    by_contra hi
    have htrue : x i = true := by cases h : x i <;> simp_all
    have hpos : 0 < weight x := Finset.card_pos.mpr ⟨i, by simp [htrue]⟩
    omega
  simp [powSuccessProb, hfalse]

/-- **Exact multi-solution Grover PoW success probability** (`prot:2` Step 6, `main.tex:188-198`):
for any search space of size `N > 0` containing `M = weight x > 0` valid nonces, after `k`
Grover iterations the probability of measuring a valid nonce is exactly
`sin²((2k + 1) * searchAngle N M)`, where `sin(searchAngle N M) = √(M / N)`. -/
theorem powSuccessProb_eq_sin_sq {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (hM : 0 < weight x) (k : ℕ) :
    powSuccessProb N x k =
      Real.sin ((2 * (k : ℝ) + 1) * searchAngle N (weight x)) ^ 2 := by
  set M := weight x with hM_def
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hreg : ∀ i : Fin N, x i = true →
      regProb (Cslib.Quantum.run (grover N) (Cslib.Quantum.uniform N) x k) i =
        Real.sin ((2 * (k : ℝ) + 1) * searchAngle N M) ^ 2 / M := by
    intro i hi
    rw [regProb_eq_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton,
      run_grover_of_weight hN x k, groverControl_mk, ite_true, Bool.false_eq_true, ite_false,
      hi, norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, div_pow]
    rw [← hM_def, Real.sq_sqrt hMpos.le]
  have hsum : powSuccessProb N x k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i = true),
        Real.sin ((2 * (k : ℝ) + 1) * searchAngle N M) ^ 2 / M := by
    rw [powSuccessProb, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact hreg i (Finset.mem_filter.mp hi).2
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : #(Finset.univ.filter fun i : Fin N ↦ x i = true) = M := rfl
  rw [hcard, mul_div_cancel₀ _ hMpos.ne']

/-- **Near-certain multi-solution Grover PoW mining theorem** (`main.tex:190-198,302`):
when `N > 0` and there are `M = weight x > 0` valid nonces, setting
`T = ⌊π / (4 * searchAngle N M)⌋₊` yields:
1. Success probability at least `1 - M / N` (arbitrarily close to `1` when `M ≪ N`);
2. Iteration count `T ≤ (π / 4) * √(N / M)`;
3. Iteration count `T < √(N / M)`, verifying the paper's `t = √(N / M)` iteration budget
   (`main.tex:196`) as a strict upper bound on the optimal iteration count. -/
theorem powGrover_near_certain_success {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (hM : 0 < weight x) :
    let M := weight x
    let T := ⌊Real.pi / (4 * searchAngle N M)⌋₊
    1 - (M : ℝ) / N ≤ powSuccessProb N x T ∧
      (T : ℝ) ≤ Real.pi / 4 * Real.sqrt ((N : ℝ) / M) ∧
      (T : ℝ) < Real.sqrt ((N : ℝ) / M) := by
  intro M T
  have hMN : M ≤ N := weight_le_length x
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set θ := searchAngle N M
  have hsinθ : Real.sin θ = Real.sqrt ((M : ℝ) / N) := sin_searchAngle hMN
  have hsin_pos : 0 < Real.sin θ := by rw [hsinθ]; positivity
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (by positivity)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hT1 : (T : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hT2 : Real.pi / (4 * θ) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hprob : 1 - (M : ℝ) / N ≤ powSuccessProb N x T := by
    rw [powSuccessProb_eq_sin_sq hN x hM]
    set y := (2 * (T : ℝ) + 1) * θ
    have hy1 : y ≤ Real.pi / 2 + θ := by
      nlinarith [(le_div_iff₀ (by positivity)).mp hT1,
        show y = (2 * (T : ℝ) + 1) * θ from rfl]
    have hy2 : Real.pi / 2 - θ < y := by
      nlinarith [(div_lt_iff₀ (by positivity)).mp hT2,
        show y = (2 * (T : ℝ) + 1) * θ from rfl]
    have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [← Real.sin_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
      have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    rw [hsinθ, Real.sq_sqrt (by positivity)] at hcos
    nlinarith [Real.sin_sq_add_cos_sq y]
  have hiter : (T : ℝ) ≤ Real.pi / 4 * Real.sqrt ((N : ℝ) / M) := by
    have hsqrt_inv : (Real.sqrt ((M : ℝ) / N))⁻¹ = Real.sqrt ((N : ℝ) / M) := by
      rw [← Real.sqrt_inv, inv_div]
    calc
      (T : ℝ) ≤ Real.pi / (4 * θ) := hT1
      _ ≤ Real.pi / (4 * Real.sin θ) := by
        have h4sin : 0 < 4 * Real.sin θ := by positivity
        have h4le : 4 * Real.sin θ ≤ 4 * θ := by linarith
        exact div_le_div_of_nonneg_left Real.pi_pos.le h4sin h4le
      _ = Real.pi / 4 * (Real.sin θ)⁻¹ := by ring
      _ = Real.pi / 4 * Real.sqrt ((N : ℝ) / M) := by rw [hsinθ, hsqrt_inv]
  have hlt : (T : ℝ) < Real.sqrt ((N : ℝ) / M) := by
    have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) / M) := by positivity
    have hpi_lt_four : Real.pi < 4 := by
      refine lt_of_le_of_ne Real.pi_le_four fun h ↦ ?_
      have hcos : Real.cos 2 = 0 := by
        rw [show (2 : ℝ) = Real.pi / 2 by linarith, Real.cos_pi_div_two]
      linarith [Real.cos_two_neg]
    have hpi4 : Real.pi / 4 < 1 := by linarith
    nlinarith
  exact ⟨hprob, hiter, hlt⟩

/-- **Tunable partial-iteration quadratic amplification** (`main.tex:188,249,276`):
in the monotonic amplification regime `(2k + 1) * searchAngle N M ≤ π / 2`, running `k` Grover
iterations amplifies the valid-nonce probability quadratically in `2k + 1`:
`(4 / π²) * (2k + 1)² * (M / N) ≤ powSuccessProb N x k`. -/
theorem powGrover_partial_iterations_lower_bound {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (hM : 0 < weight x) {k : ℕ}
    (hk : (2 * (k : ℝ) + 1) * searchAngle N (weight x) ≤ Real.pi / 2) :
    4 / Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * ((weight x : ℝ) / N) ≤
      powSuccessProb N x k := by
  have hMN : weight x ≤ N := weight_le_length x
  set θ := searchAngle N (weight x)
  have hθ0 : 0 ≤ θ := searchAngle_nonneg N (weight x)
  have harg0 : 0 ≤ (2 * (k : ℝ) + 1) * θ := by positivity
  have hsin_ge : 2 / Real.pi * ((2 * (k : ℝ) + 1) * θ) ≤
      Real.sin ((2 * (k : ℝ) + 1) * θ) :=
    Real.mul_le_sin harg0 hk
  have hsinθ_le : Real.sqrt ((weight x : ℝ) / N) ≤ θ := by
    rw [← sin_searchAngle hMN]
    exact Real.sin_le hθ0
  have hbase : 0 ≤ 2 / Real.pi * ((2 * (k : ℝ) + 1) * Real.sqrt ((weight x : ℝ) / N)) := by
    positivity
  have hcomb : 2 / Real.pi * ((2 * (k : ℝ) + 1) * Real.sqrt ((weight x : ℝ) / N)) ≤
      Real.sin ((2 * (k : ℝ) + 1) * θ) := by
    have h1 : 2 / Real.pi * ((2 * (k : ℝ) + 1) * Real.sqrt ((weight x : ℝ) / N)) ≤
        2 / Real.pi * ((2 * (k : ℝ) + 1) * θ) := by
      gcongr
    linarith
  have hsq := pow_le_pow_left₀ hbase hcomb 2
  rw [powSuccessProb_eq_sin_sq hN x hM]
  have hsimp :
      (2 / Real.pi * ((2 * (k : ℝ) + 1) * Real.sqrt ((weight x : ℝ) / N))) ^ 2 =
        4 / Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * ((weight x : ℝ) / N) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  linarith

/-- Monotonicity of partial-iteration PoW success probability in the amplification regime
`(2k₂ + 1) * searchAngle N M ≤ π / 2` (`main.tex:249`). -/
theorem powGrover_partial_iterations_mono {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (hM : 0 < weight x) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hbound : (2 * (k₂ : ℝ) + 1) * searchAngle N (weight x) ≤ Real.pi / 2) :
    powSuccessProb N x k₁ ≤ powSuccessProb N x k₂ := by
  rw [powSuccessProb_eq_sin_sq hN x hM, powSuccessProb_eq_sin_sq hN x hM]
  set θ := searchAngle N (weight x)
  have hθ0 : 0 ≤ θ := searchAngle_nonneg N (weight x)
  have hk_real : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast hk
  have ha1 : 0 ≤ (2 * (k₁ : ℝ) + 1) * θ := by positivity
  have ha12 : (2 * (k₁ : ℝ) + 1) * θ ≤ (2 * (k₂ : ℝ) + 1) * θ := by nlinarith
  have hsin1_nonneg : 0 ≤ Real.sin ((2 * (k₁ : ℝ) + 1) * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha1 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin ((2 * (k₁ : ℝ) + 1) * θ) ≤ Real.sin ((2 * (k₂ : ℝ) + 1) * θ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hbound ha12
  exact pow_le_pow_left₀ hsin1_nonneg hsin_le 2

/-- **Optimality of Grover's quadratic speedup** (instantiating `Cslib.Quantum.card_sub_two_le`
from `CslibFrontier.Computability.QueryComplexity.Quantum.Search`): any `T`-query quantum algorithm
finding an arbitrary unique valid nonce among `N` nonces with probability `≥ 2 / 3` satisfies
`N - 2 ≤ 144 * T²`. -/
theorem powGrover_single_solution_lower_bound {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin N, 2 / 3 ≤ regProb (Cslib.Quantum.run U ψ₀ (marked z) T) z) :
    (N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 :=
  card_sub_two_le U hψ₀ T hsucc

/-! ### Formalization Note on Algorithm 1 Step 2 Target (`main.tex:298` vs. `main.tex:192`) -/

/-- Literal target expression `2^256 - D * 2^32` written in Step 2 of Algorithm 1
(`prot:2`, `main.tex:298`). -/
@[expose] def algorithmTargetExpr (difficulty : ℤ) : ℤ :=
  2 ^ 256 - difficulty * 2 ^ 32

/-- **Formalization note on Algorithm 1 Step 2 (`main.tex:298`)**: the linear expression
`2^256 - D * 2^32` becomes non-positive whenever `D ≥ 2^224`, whereas `M = maxTarget / D`
(`main.tex:192`) remains strictly positive for all `D > 0`. -/
theorem algorithmTargetExpr_nonpos_of_ge {D : ℤ} (hD : 2 ^ 224 ≤ D) :
    algorithmTargetExpr D ≤ 0 := by
  simp only [algorithmTargetExpr]
  have hmul : (2 : ℤ) ^ 224 * 2 ^ 32 ≤ D * 2 ^ 32 := by nlinarith
  have hpow : (2 : ℤ) ^ 224 * 2 ^ 32 = 2 ^ 256 := by norm_num
  linarith

/-- **Formalization note on target mismatch (`main.tex:192` vs. `main.tex:298`)**:
for Bitcoin's standard `maxTarget = (2^16 - 1) * 2^208` at `D = 1`, the Methodology formula gives
`maxTarget / 1 < 2^224` while Algorithm 1 Step 2 gives `2^256 - 2^32 > 2^255`, so the two
expressions disagree. -/
theorem algorithmTargetExpr_ne_methodologyTargetCount :
    methodologyTargetCount (((2 : ℝ) ^ 16 - 1) * (2 : ℝ) ^ 208) 1 < (2 : ℝ) ^ 224 ∧
      (2 : ℝ) ^ 255 < (algorithmTargetExpr 1 : ℝ) ∧
      (algorithmTargetExpr 1 : ℝ) ≠
        methodologyTargetCount (((2 : ℝ) ^ 16 - 1) * (2 : ℝ) ^ 208) 1 := by
  have h1 : methodologyTargetCount (((2 : ℝ) ^ 16 - 1) * (2 : ℝ) ^ 208) 1 < (2 : ℝ) ^ 224 := by
    rw [methodologyTargetCount_one]
    norm_num
  have h2 : (2 : ℝ) ^ 255 < (algorithmTargetExpr 1 : ℝ) := by
    simp only [algorithmTargetExpr]
    norm_num
  have h3 : (2 : ℝ) ^ 224 < (2 : ℝ) ^ 255 := by norm_num
  exact ⟨h1, h2, by linarith⟩

end Papers.arxiv_2306_03321
