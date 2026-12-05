module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.GateDecomps

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional `O(log(1/δ))` Synthesis of Single-Qubit Rotations over `{H, S, T, CNOT}`

This module provides an unconditional, constructive proof (using only standard Lean axioms and
Mathlib's `Nat.sum_four_squares`) that any single-qubit target state `α|0⟩ + β|1⟩`
(`|α|² + |β|² = 1`, covering both real `R_y(θ)|0⟩` and complex amplitudes of Appendix C) can be
approximated to error `δ > 0` by a 2-qubit circuit (1 target + 1 ancilla) of length `O(log(1/δ))`
over `{H, S, T, CNOT}` whose macro-operations (`H`, `S`, `X`, `CNOT`, `CS`, `ωI`) all admit exact
constant-depth controlled implementations over `{H, S, T, CNOT}` with 1 clean scratch qubit.

## Mathematical Construction

1. Given `α, β ∈ ℂ` with `|α|² + |β|² = 1` and precision parameter `m : ℕ`, round `2^m · α` and
   `2^m · β` toward zero to obtain Gaussian integers `z₀, z₁ ∈ ℤ[i]` with
   `|z₀|² + |z₁|² ≤ 4^m` and remainder `R = 4^m - |z₀|² - |z₁|² ≤ 8 · 2^m`.
2. By Lagrange's four-square theorem (`Nat.sum_four_squares`), write `R = x₁² + x₂² + x₃² + x₄²`,
   forming `z₂ = x₁ + i x₂`, `z₃ = x₃ + i x₄ ∈ ℤ[i]` with `∑_{j=0}^3 |z_j|² = 2^{2m}`.
3. Exact Gaussian-integer 2-qubit synthesis reduces any unit vector
   `v = (√2)^{-k} (z₀, z₁, z₂, z₃)^T` (`z_j ∈ ℤ[i]`, `∑ |z_j|² = 2^k`) to `ω^r |00⟩` in `O(k)`
   operations from `{H, S, X, CNOT, CS}` by parity reduction modulo `1 + i` and `2`:
   - `0` odd norms: divide all entries by `1 + i = √2 · ω` (`k → k - 1`, 0 gates).
   - `4` odd norms: match residues mod `2` on pairs `(0,1)` and `(2,3)` via `{I, S, CS, X}`, then
     apply `H₁` so all four sums/differences are divisible by `2` (`k → k - 1`).
   - `2` odd norms: permute the two odd entries to `(0,1)` using `{X, CNOT}`, misalign them mod `2`
     via `S₁` if needed, and apply `H₁` to reach the `4`-odd case (since `∑ |z_j|² ≡ 0 (mod 4)`
     forces the two even entries to be `0` and `1 + i` mod `2`).
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Matrix Real
open scoped Finset

/-! ### Gaussian-Integer Arithmetic (`ℤ × ℤ` representing `a + b·i`) -/

/-- Gaussian integer `(a, b)` representing `a + b * I ∈ ℂ`. -/
abbrev GaussInt := ℤ × ℤ

/-- Embed a Gaussian integer into `ℂ`. -/
@[expose] def GaussInt.toComplex (z : GaussInt) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

theorem GaussInt.toComplex_eq (z : GaussInt) :
    z.toComplex = (z.1 : ℂ) + (z.2 : ℂ) * Complex.I := rfl

/-- Squared Euclidean norm `a² + b² : ℕ` of a Gaussian integer. -/
@[expose] def GaussInt.normSq (z : GaussInt) : ℕ :=
  z.1.natAbs ^ 2 + z.2.natAbs ^ 2

theorem GaussInt.normSq_eq (z : GaussInt) :
    z.normSq = z.1.natAbs ^ 2 + z.2.natAbs ^ 2 := rfl

theorem GaussInt.normSq_cast (z : GaussInt) :
    (z.normSq : ℤ) = z.1 ^ 2 + z.2 ^ 2 := by
  simp [GaussInt.normSq]

/-- Multiply by `i`: `(a, b) ↦ (-b, a)`. -/
@[expose] def GaussInt.mulI (z : GaussInt) : GaussInt := (-z.2, z.1)

theorem GaussInt.mulI_eq (z : GaussInt) : z.mulI = (-z.2, z.1) := rfl

theorem GaussInt.toComplex_mulI (z : GaussInt) :
    z.mulI.toComplex = Complex.I * z.toComplex := by
  simp only [GaussInt.mulI, GaussInt.toComplex, Int.cast_neg]
  ring_nf
  simp [Complex.I_sq]

theorem GaussInt.normSq_mulI (z : GaussInt) : z.mulI.normSq = z.normSq := by
  simp [GaussInt.mulI, GaussInt.normSq, add_comm]

/-- Exact division by `1 + i`: `(a + bi) / (1 + i) = ((a + b)/2, (b - a)/2)`. -/
@[expose] def GaussInt.divOneAddI (z : GaussInt) : GaussInt :=
  ((z.1 + z.2) / 2, (z.2 - z.1) / 2)

/-- Exact division by `2`. -/
@[expose] def GaussInt.divTwo (z : GaussInt) : GaussInt :=
  (z.1 / 2, z.2 / 2)

/-- Parity of `z.normSq` (true iff `z.1 + z.2` is odd). -/
@[expose] def GaussInt.isOdd (z : GaussInt) : Bool :=
  (z.1 + z.2) % 2 != 0

theorem GaussInt.isOdd_eq (z : GaussInt) : z.isOdd = ((z.1 + z.2) % 2 != 0) := rfl

/-- For an odd Gaussian integer `z`, `isRealMod2 z` is true iff `z ≡ 1 (mod 2)` (else `z ≡ i`). -/
@[expose] def GaussInt.isRealMod2 (z : GaussInt) : Bool :=
  z.1 % 2 != 0

theorem GaussInt.isRealMod2_eq (z : GaussInt) : z.isRealMod2 = (z.1 % 2 != 0) := rfl

theorem GaussInt.normSq_mod_two (z : GaussInt) :
    z.normSq % 2 = if z.isOdd then 1 else 0 := by
  have hcast := GaussInt.normSq_cast z
  have hsq (a : ℤ) : a ^ 2 % 2 = a % 2 := by
    set q := a / 2
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · have ha : a = 2 * q := by omega
      have : a ^ 2 = 4 * q ^ 2 := by rw [ha]; ring
      omega
    · have ha : a = 2 * q + 1 := by omega
      have : a ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [ha]; ring
      omega
  have h1 := hsq z.1
  have h2 := hsq z.2
  unfold GaussInt.isOdd
  by_cases h : (z.1 + z.2) % 2 = 0 <;> simp [h] <;> omega

theorem GaussInt.normSq_mod_four_of_odd {z : GaussInt} (h : z.isOdd = true) :
    z.normSq % 4 = 1 := by
  have hcast := GaussInt.normSq_cast z
  unfold GaussInt.isOdd at h
  have h1 : (z.1 + z.2) % 2 ≠ 0 := by simpa using h
  set q1 := z.1 / 2
  set q2 := z.2 / 2
  have ha : z.1 % 2 = 0 ∨ z.1 % 2 = 1 := by omega
  have hb : z.2 % 2 = 0 ∨ z.2 % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · omega
  · have hq1 : z.1 = 2 * q1 := by omega
    have hq2 : z.2 = 2 * q2 + 1 := by omega
    have hsq : z.1 ^ 2 + z.2 ^ 2 = 4 * (q1 ^ 2 + q2 ^ 2 + q2) + 1 := by
      rw [hq1, hq2]; ring
    omega
  · have hq1 : z.1 = 2 * q1 + 1 := by omega
    have hq2 : z.2 = 2 * q2 := by omega
    have hsq : z.1 ^ 2 + z.2 ^ 2 = 4 * (q1 ^ 2 + q1 + q2 ^ 2) + 1 := by
      rw [hq1, hq2]; ring
    omega
  · omega

theorem GaussInt.toComplex_divOneAddI {z : GaussInt} (h : z.isOdd = false) :
    z.toComplex = (1 + Complex.I) * z.divOneAddI.toComplex := by
  unfold GaussInt.isOdd at h
  have hev : (z.1 + z.2) % 2 = 0 := by simpa using h
  have h1 : 2 * ((z.1 + z.2) / 2) = z.1 + z.2 := by omega
  have h2 : 2 * ((z.2 - z.1) / 2) = z.2 - z.1 := by omega
  have h1c : (2 : ℂ) * (((z.1 + z.2) / 2 : ℤ) : ℂ) = (z.1 : ℂ) + (z.2 : ℂ) := by
    exact_mod_cast h1
  have h2c : (2 : ℂ) * (((z.2 - z.1) / 2 : ℤ) : ℂ) = (z.2 : ℂ) - (z.1 : ℂ) := by
    exact_mod_cast h2
  simp only [GaussInt.divOneAddI, GaussInt.toComplex]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-1 / 2 : ℂ) * h1c + (1 / 2 : ℂ) * h2c -
    (1 / 2 : ℂ) * Complex.I * h1c - (1 / 2 : ℂ) * Complex.I * h2c -
    (((z.2 - z.1) / 2 : ℤ) : ℂ) * hI

theorem GaussInt.normSq_divOneAddI {z : GaussInt} (h : z.isOdd = false) :
    2 * z.divOneAddI.normSq = z.normSq := by
  unfold GaussInt.isOdd at h
  have hev : (z.1 + z.2) % 2 = 0 := by simpa using h
  set q1 := (z.1 + z.2) / 2
  set q2 := (z.2 - z.1) / 2
  have h1 : 2 * q1 = z.1 + z.2 := by omega
  have h2 : 2 * q2 = z.2 - z.1 := by omega
  have hz := GaussInt.normSq_cast z
  have hd : (z.divOneAddI.normSq : ℤ) = q1 ^ 2 + q2 ^ 2 := GaussInt.normSq_cast z.divOneAddI
  have hsq : 4 * (q1 ^ 2 + q2 ^ 2) = 2 * (z.1 ^ 2 + z.2 ^ 2) := by
    have : (2 * q1) ^ 2 + (2 * q2) ^ 2 = 2 * (z.1 ^ 2 + z.2 ^ 2) := by rw [h1, h2]; ring
    linarith
  omega

theorem GaussInt.toComplex_add_divTwo {z w : GaussInt}
    (h1 : z.1 % 2 = w.1 % 2) (h2 : z.2 % 2 = w.2 % 2) :
    z.toComplex + w.toComplex = 2 * (GaussInt.divTwo (z.1 + w.1, z.2 + w.2)).toComplex := by
  have ha : 2 * ((z.1 + w.1) / 2) = z.1 + w.1 := by omega
  have hb : 2 * ((z.2 + w.2) / 2) = z.2 + w.2 := by omega
  have hac : (2 : ℂ) * (((z.1 + w.1) / 2 : ℤ) : ℂ) = (z.1 : ℂ) + (w.1 : ℂ) := by exact_mod_cast ha
  have hbc : (2 : ℂ) * (((z.2 + w.2) / 2 : ℤ) : ℂ) = (z.2 : ℂ) + (w.2 : ℂ) := by exact_mod_cast hb
  simp only [GaussInt.divTwo, GaussInt.toComplex]
  linear_combination -hac - Complex.I * hbc

theorem GaussInt.toComplex_sub_divTwo {z w : GaussInt}
    (h1 : z.1 % 2 = w.1 % 2) (h2 : z.2 % 2 = w.2 % 2) :
    z.toComplex - w.toComplex = 2 * (GaussInt.divTwo (z.1 - w.1, z.2 - w.2)).toComplex := by
  have ha : 2 * ((z.1 - w.1) / 2) = z.1 - w.1 := by omega
  have hb : 2 * ((z.2 - w.2) / 2) = z.2 - w.2 := by omega
  have hac : (2 : ℂ) * (((z.1 - w.1) / 2 : ℤ) : ℂ) = (z.1 : ℂ) - (w.1 : ℂ) := by exact_mod_cast ha
  have hbc : (2 : ℂ) * (((z.2 - w.2) / 2 : ℤ) : ℂ) = (z.2 : ℂ) - (w.2 : ℂ) := by exact_mod_cast hb
  simp only [GaussInt.divTwo, GaussInt.toComplex]
  linear_combination -hac - Complex.I * hbc

theorem GaussInt.normSq_add_sub_divTwo {z w : GaussInt}
    (h1 : z.1 % 2 = w.1 % 2) (h2 : z.2 % 2 = w.2 % 2) :
    2 * ((GaussInt.divTwo (z.1 + w.1, z.2 + w.2)).normSq +
         (GaussInt.divTwo (z.1 - w.1, z.2 - w.2)).normSq) = z.normSq + w.normSq := by
  set a1 := (z.1 + w.1) / 2
  set b1 := (z.2 + w.2) / 2
  set a2 := (z.1 - w.1) / 2
  set b2 := (z.2 - w.2) / 2
  have ha1 : 2 * a1 = z.1 + w.1 := by omega
  have hb1 : 2 * b1 = z.2 + w.2 := by omega
  have ha2 : 2 * a2 = z.1 - w.1 := by omega
  have hb2 : 2 * b2 = z.2 - w.2 := by omega
  have hz := GaussInt.normSq_cast z
  have hw := GaussInt.normSq_cast w
  have hp : ((GaussInt.divTwo (z.1 + w.1, z.2 + w.2)).normSq : ℤ) = a1 ^ 2 + b1 ^ 2 :=
    GaussInt.normSq_cast _
  have hm : ((GaussInt.divTwo (z.1 - w.1, z.2 - w.2)).normSq : ℤ) = a2 ^ 2 + b2 ^ 2 :=
    GaussInt.normSq_cast _
  have hsq : 4 * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2) =
      2 * (z.1 ^ 2 + z.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2) := by
    have : (2 * a1) ^ 2 + (2 * b1) ^ 2 + (2 * a2) ^ 2 + (2 * b2) ^ 2 =
        2 * (z.1 ^ 2 + z.2 ^ 2 + w.1 ^ 2 + w.2 ^ 2) := by rw [ha1, hb1, ha2, hb2]; ring
    linarith
  omega

theorem GaussInt.isOdd_divOneAddI_of_add_sub {z w : GaussInt}
    (hz : z.isOdd = true) (hw : w.isOdd = true) (hne : z.isRealMod2 ≠ w.isRealMod2) :
    (GaussInt.divOneAddI (z.1 + w.1, z.2 + w.2)).isOdd = true ∧
    (GaussInt.divOneAddI (z.1 - w.1, z.2 - w.2)).isOdd = true := by
  unfold GaussInt.isOdd GaussInt.isRealMod2 GaussInt.divOneAddI at *
  dsimp only at *
  have hz' : (z.1 + z.2) % 2 ≠ 0 := by simpa using hz
  have hw' : (w.1 + w.2) % 2 ≠ 0 := by simpa using hw
  have hne' : z.1 % 2 ≠ w.1 % 2 := by
    intro heq; exact hne (by simp [heq])
  constructor <;> simp only [bne_iff_ne, ne_eq] <;> omega

theorem GaussInt.isOdd_divOneAddI_of_even_pair {z w : GaussInt}
    (hz : z.isOdd = false) (hw : w.isOdd = false) (hsum : (z.normSq + w.normSq) % 4 = 2) :
    (GaussInt.divOneAddI (z.1 + w.1, z.2 + w.2)).isOdd = true ∧
    (GaussInt.divOneAddI (z.1 - w.1, z.2 - w.2)).isOdd = true := by
  have hzcast := GaussInt.normSq_cast z
  have hwcast := GaussInt.normSq_cast w
  unfold GaussInt.isOdd GaussInt.divOneAddI at *
  dsimp only at *
  have hz0 : (z.1 + z.2) % 2 = 0 := by simpa using hz
  have hw0 : (w.1 + w.2) % 2 = 0 := by simpa using hw
  -- `z.normSq % 4` is `0` if `z.1 % 2 = 0` and `2` if `z.1 % 2 = 1`
  have hmod4 (u : GaussInt) (hu : (u.1 + u.2) % 2 = 0) :
      (u.1 ^ 2 + u.2 ^ 2) % 4 = if u.1 % 2 = 0 then 0 else 2 := by
    set q1 := u.1 / 2
    set q2 := u.2 / 2
    by_cases h0 : u.1 % 2 = 0
    · simp only [h0, ↓reduceIte]
      have h1 : u.1 = 2 * q1 := by omega
      have h2 : u.2 = 2 * q2 := by omega
      have : u.1 ^ 2 + u.2 ^ 2 = 4 * (q1 ^ 2 + q2 ^ 2) := by rw [h1, h2]; ring
      omega
    · simp only [h0, ↓reduceIte]
      have h1 : u.1 = 2 * q1 + 1 := by omega
      have h2 : u.2 = 2 * q2 + 1 := by omega
      have : u.1 ^ 2 + u.2 ^ 2 = 4 * (q1 ^ 2 + q1 + q2 ^ 2 + q2) + 2 := by
        rw [h1, h2]; ring
      omega
  have hz4 := hmod4 z hz0
  have hw4 := hmod4 w hw0
  have hsumZ : ((z.normSq : ℤ) + (w.normSq : ℤ)) % 4 = 2 := by exact_mod_cast hsum
  have hne : z.1 % 2 ≠ w.1 % 2 := by
    by_cases h1 : z.1 % 2 = 0 <;> by_cases h2 : w.1 % 2 = 0 <;>
      simp only [h1, h2, ↓reduceIte] at hz4 hw4 <;> omega
  constructor <;> simp only [bne_iff_ne, ne_eq] <;> omega

/-! ### Synthesis Macro-Operations (All Exactly Realizable and Controllable over `{H, S, T,
  CNOT}`) -/

/-- Macro-operations for exact 2-qubit Gaussian synthesis. Every operation and its adjoint has an
exact constant-size expansion (both uncontrolled and singly-controlled) over `{H, S, T, CNOT}`. -/
inductive SynthOp where
  | H1 : SynthOp       -- Hadamard on qubit 1
  | S1 : SynthOp       -- S on qubit 1
  | X0 : SynthOp       -- X on qubit 0
  | X1 : SynthOp       -- X on qubit 1
  | CNOT01 : SynthOp   -- CNOT(0 → 1)
  | CNOT10 : SynthOp   -- CNOT(1 → 0)
  | CS : SynthOp       -- Controlled-S(0 → 1)
  | Omega : SynthOp    -- Global phase ω = e^{iπ/4} on 2 qubits
  deriving DecidableEq

/-- Exact global-phase `ω = e^{iπ/4}` circuit on qubit `a` over `{H, S, T, CNOT}`: `T · X · T · X`
(10 gates). -/
@[expose] noncomputable def circuitOmega {n : ℕ} (a : Fin n) : Circuit n :=
  [place1 Gate.phaseT a] ++ circuitX a ++ [place1 Gate.phaseT a] ++ circuitX a

theorem circuitOmega_eq {n : ℕ} (a : Fin n) :
    circuitOmega a =
      [place1 Gate.phaseT a] ++ circuitX a ++ [place1 Gate.phaseT a] ++ circuitX a := rfl

theorem circuitOmega_length {n : ℕ} (a : Fin n) : (circuitOmega a).length = 10 := rfl

theorem circuitOmega_isOver_HSTCNOT {n : ℕ} (a : Fin n) :
    Circuit.IsOver gateSetHSTCNOT (circuitOmega a) := by
  intro g hg
  simp only [circuitOmega, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | h) | rfl) | h
  · simp [place1_sigma, phaseT_mem_gateSetHSTCNOT]
  · exact circuitX_isOver_HSTCNOT a g h
  · simp [place1_sigma, phaseT_mem_gateSetHSTCNOT]
  · exact circuitX_isOver_HSTCNOT a g h

theorem circuitOmega_eval {n : ℕ} (a : Fin n) (ψ : Qubits n) :
    Circuit.eval (circuitOmega a) ψ = Complex.exp (Complex.I * (π / 4)) • ψ := by
  have hmat : Circuit.matrix (circuitOmega a) = (place1 (gateGlobalPhase (π / 4)) a).matrix := by
    have hx : Circuit.matrix (circuitX a) = place (wire1 a) Gate.not := circuitX_matrix a
    simp only [circuitOmega, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, hx, place1_matrix]
    rw [← map_mul, ← map_mul, ← map_mul]
    exact congrArg (place (wire1 a))
      (by simpa [mul_assoc] using not_phaseT_not_phaseT_eq_globalPhase)
  have hket (x : Fin n → Bool) :
      Circuit.eval (circuitOmega a) (ket x) = Complex.exp (Complex.I * (π / 4)) • ket x := by
    have hm : Circuit.eval (circuitOmega a) (ket x) =
        (place1 (gateGlobalPhase (π / 4)) a).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval, hmat]
    rw [hm]
    exact place1_diag_eval_ket (gateGlobalPhase (π / 4))
      (fun _ => Complex.exp (Complex.I * (π / 4)))
      (fun y z => by simp [gateGlobalPhase_apply]) a x
  rw [← sum_smul_ket ψ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, hket, smul_comm]

/-- Expand a `SynthOp` onto two distinct qubits `(q0, q1)` of an `n`-qubit register over
`{H, S, T, CNOT}`. -/
@[expose] noncomputable def SynthOp.toCircuit {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp → Circuit n
  | .H1 => [place1 Gate.hadamard q1]
  | .S1 => [place1 gateS q1]
  | .X0 => circuitX q0
  | .X1 => circuitX q1
  | .CNOT01 => [place2 Gate.cnot q0 q1 h01]
  | .CNOT10 => [place2 Gate.cnot q1 q0 h01.symm]
  | .CS => circuitCS q0 q1 h01
  | .Omega => circuitOmega q0

theorem SynthOp.toCircuit_H1 {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.H1.toCircuit q0 q1 h01 = [place1 Gate.hadamard q1] := rfl
theorem SynthOp.toCircuit_S1 {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.S1.toCircuit q0 q1 h01 = [place1 gateS q1] := rfl
theorem SynthOp.toCircuit_X0 {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.X0.toCircuit q0 q1 h01 = circuitX q0 := rfl
theorem SynthOp.toCircuit_X1 {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.X1.toCircuit q0 q1 h01 = circuitX q1 := rfl
theorem SynthOp.toCircuit_CNOT01 {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.CNOT01.toCircuit q0 q1 h01 = [place2 Gate.cnot q0 q1 h01] := rfl
theorem SynthOp.toCircuit_CNOT10 {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.CNOT10.toCircuit q0 q1 h01 = [place2 Gate.cnot q1 q0 h01.symm] := rfl
theorem SynthOp.toCircuit_CS {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.CS.toCircuit q0 q1 h01 = circuitCS q0 q1 h01 := rfl
theorem SynthOp.toCircuit_Omega {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    SynthOp.Omega.toCircuit q0 q1 h01 = circuitOmega q0 := rfl

theorem SynthOp.toCircuit_isOver_HSTCNOT {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) (op : SynthOp) :
    Circuit.IsOver gateSetHSTCNOT (op.toCircuit q0 q1 h01) := by
  cases op with
  | H1 =>
    intro g hg; simp only [toCircuit, List.mem_singleton] at hg; subst hg
    exact hadamard_mem_gateSetHSTCNOT
  | S1 =>
    intro g hg; simp only [toCircuit, List.mem_singleton] at hg; subst hg
    exact gateS_mem_gateSetHSTCNOT
  | X0 => exact circuitX_isOver_HSTCNOT q0
  | X1 => exact circuitX_isOver_HSTCNOT q1
  | CNOT01 =>
    intro g hg; simp only [toCircuit, List.mem_singleton] at hg; subst hg
    exact cnot_mem_gateSetHSTCNOT
  | CNOT10 =>
    intro g hg; simp only [toCircuit, List.mem_singleton] at hg; subst hg
    exact cnot_mem_gateSetHSTCNOT
  | CS => exact circuitCS_isOver_HSTCNOT q0 q1 h01
  | Omega => exact circuitOmega_isOver_HSTCNOT q0

theorem SynthOp.toCircuit_length_le {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) (op : SynthOp) :
    (op.toCircuit q0 q1 h01).length ≤ 10 := by
  cases op <;> simp [toCircuit, circuitX_length, circuitCS_length, circuitOmega_length]

/-- Exact adjoint of a `SynthOp` as a list of `SynthOp`s (`≤ 7` ops). -/
@[expose] def SynthOp.adjoint : SynthOp → List SynthOp
  | .H1 => [.H1]
  | .S1 => [.S1, .S1, .S1]
  | .X0 => [.X0]
  | .X1 => [.X1]
  | .CNOT01 => [.CNOT01]
  | .CNOT10 => [.CNOT10]
  | .CS => [.CS, .CS, .CS]
  | .Omega => [.Omega, .Omega, .Omega, .Omega, .Omega, .Omega, .Omega]

/-- Expand a list of `SynthOp`s into a circuit over `{H, S, T, CNOT}`. -/
@[expose] noncomputable def synthOpsToCircuit {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1)
    (ops : List SynthOp) : Circuit n :=
  (ops.map (SynthOp.toCircuit q0 q1 h01)).flatten

theorem synthOpsToCircuit_eq {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) (ops : List SynthOp) :
    synthOpsToCircuit q0 q1 h01 ops = (ops.map (SynthOp.toCircuit q0 q1 h01)).flatten := rfl

theorem synthOpsToCircuit_nil {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) :
    synthOpsToCircuit q0 q1 h01 [] = [] := rfl

theorem synthOpsToCircuit_cons {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1)
    (op : SynthOp) (ops : List SynthOp) :
    synthOpsToCircuit q0 q1 h01 (op :: ops) =
      op.toCircuit q0 q1 h01 ++ synthOpsToCircuit q0 q1 h01 ops := rfl

theorem synthOpsToCircuit_append {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1)
    (ops₁ ops₂ : List SynthOp) :
    synthOpsToCircuit q0 q1 h01 (ops₁ ++ ops₂) =
      synthOpsToCircuit q0 q1 h01 ops₁ ++ synthOpsToCircuit q0 q1 h01 ops₂ := by
  simp [synthOpsToCircuit, List.map_append, List.flatten_append]

theorem synthOpsToCircuit_isOver_HSTCNOT {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1)
    (ops : List SynthOp) :
    Circuit.IsOver gateSetHSTCNOT (synthOpsToCircuit q0 q1 h01 ops) := by
  intro g hg
  rw [synthOpsToCircuit, List.mem_flatten] at hg
  rcases hg with ⟨c, hc, hg⟩
  rcases List.mem_map.mp hc with ⟨op, _, rfl⟩
  exact op.toCircuit_isOver_HSTCNOT q0 q1 h01 g hg

theorem synthOpsToCircuit_length_le {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1)
    (ops : List SynthOp) :
    (synthOpsToCircuit q0 q1 h01 ops).length ≤ 10 * ops.length := by
  induction ops with
  | nil => simp [synthOpsToCircuit]
  | cons op ops ih =>
    simp only [synthOpsToCircuit, List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons] at ih ⊢
    have h1 := op.toCircuit_length_le q0 q1 h01
    omega

/-- Controlled expansion of a `SynthOp` on `(ctrl, q0, q1, scratch)` over `{H, S, T, CNOT}`:
acts as exact identity when `ctrl = 0` (leaving `scratch = 0`), and executes `op` on `(q0, q1)`
when `ctrl = 1` (leaving `scratch = 0`). -/
@[expose] noncomputable def SynthOp.toControlledCircuit {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) : SynthOp → Circuit n
  | .H1 => circuitControlledH c q1 hc1
  | .S1 => circuitCS c q1 hc1
  | .X0 => [place2 Gate.cnot c q0 hc0]
  | .X1 => [place2 Gate.cnot c q1 hc1]
  | .CNOT01 => circuitToffoli c q0 q1 hc0 hc1 h01
  | .CNOT10 => circuitToffoli c q1 q0 hc1 hc0 h01.symm
  | .CS =>
      circuitToffoli c q0 d hc0 hcd h0d ++
      circuitCS d q1 h1d.symm ++
      circuitToffoli c q0 d hc0 hcd h0d
  | .Omega => [place1 Gate.phaseT c]

theorem SynthOp.toControlledCircuit_isOver_HSTCNOT {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) (op : SynthOp) :
    Circuit.IsOver gateSetHSTCNOT
      (op.toControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d) := by
  cases op with
  | H1 => exact circuitControlledH_isOver_HSTCNOT c q1 hc1
  | S1 => exact circuitCS_isOver_HSTCNOT c q1 hc1
  | X0 =>
    intro g hg; simp only [toControlledCircuit, List.mem_singleton] at hg; subst hg
    exact cnot_mem_gateSetHSTCNOT
  | X1 =>
    intro g hg; simp only [toControlledCircuit, List.mem_singleton] at hg; subst hg
    exact cnot_mem_gateSetHSTCNOT
  | CNOT01 => exact circuitToffoli_isOver_HSTCNOT c q0 q1 hc0 hc1 h01
  | CNOT10 => exact circuitToffoli_isOver_HSTCNOT c q1 q0 hc1 hc0 h01.symm
  | CS =>
    intro g hg
    simp only [toControlledCircuit, List.mem_append] at hg
    rcases hg with (h | h) | h
    · exact circuitToffoli_isOver_HSTCNOT c q0 d hc0 hcd h0d g h
    · exact circuitCS_isOver_HSTCNOT d q1 h1d.symm g h
    · exact circuitToffoli_isOver_HSTCNOT c q0 d hc0 hcd h0d g h
  | Omega =>
    intro g hg; simp only [toControlledCircuit, List.mem_singleton] at hg; subst hg
    exact phaseT_mem_gateSetHSTCNOT

theorem SynthOp.toControlledCircuit_length_le {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) (op : SynthOp) :
    (op.toControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d).length ≤ 60 := by
  cases op <;>
    simp [toControlledCircuit, circuitControlledH_length, circuitCS_length,
      circuitToffoli_length]

theorem SynthOp.adjoint_matrix {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) (op : SynthOp) :
    Circuit.matrix (synthOpsToCircuit q0 q1 h01 op.adjoint) *
      Circuit.matrix (op.toCircuit q0 q1 h01) = 1 := by
  have hX2 (u : Fin n) : Circuit.matrix (circuitX u) * Circuit.matrix (circuitX u) = 1 := by
    rw [circuitX_matrix, place1_matrix, ← map_mul]
    have hnot2 : Gate.not * Gate.not = 1 := by
      apply Subtype.ext; ext y x
      have hnot (a b : Fin 1 → Bool) :
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
            if a 0 = !b 0 then 1 else 0 := by
        change ((Gate.ofPerm _ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b = _
        rw [Gate.ofPerm_apply]
        refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩ rfl rfl
        rw [Fin.eq_zero i]; exact h
      simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply, hnot]
      have heq : (y = x) ↔ y 0 = x 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
      rw [if_congr heq rfl rfl]
      rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ (fun _ => rfl),
        Fintype.sum_bool]
      cases y 0 <;> cases x 0 <;> simp
    rw [hnot2, map_one]
  have hCNOT2 (u v : Fin n) (huv : u ≠ v) :
      (place2 Gate.cnot u v huv).matrix * (place2 Gate.cnot u v huv).matrix = 1 := by
    have h := circuit_matrix_eq_of_eval_ket
      (C := [place2 Gate.cnot u v huv, place2 Gate.cnot u v huv]) (D := []) fun x => by
      simp only [Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket,
        Function.update_self, Function.update_of_ne huv, Function.update_idem]
      have hx : ((x v ^^ x u) ^^ x u) = x v := by cases x u <;> cases x v <;> rfl
      rw [hx, Function.update_eq_self]
    simpa [Circuit.matrix_cons, Circuit.matrix_nil] using h
  cases op with
  | H1 =>
    simp [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, place1_matrix,
      ← map_mul, Gate.hadamard_mul_self]
  | S1 =>
    simp only [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, place1_matrix, ← map_mul,
      gateS_pow_four, map_one]
  | X0 =>
    simp [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, hX2]
  | X1 =>
    simp [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, hX2]
  | CNOT01 =>
    simp [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, hCNOT2]
  | CNOT10 =>
    simp [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, hCNOT2]
  | CS =>
    have h4 : Circuit.matrix (circuitCS q0 q1 h01 ++ circuitCS q0 q1 h01 ++
        circuitCS q0 q1 h01 ++ circuitCS q0 q1 h01) = 1 := by
      have h := circuit_matrix_eq_of_eval_ket
        (C := circuitCS q0 q1 h01 ++ circuitCS q0 q1 h01 ++
          circuitCS q0 q1 h01 ++ circuitCS q0 q1 h01) (D := []) fun x => by
        simp only [Circuit.eval_append, Circuit.eval_nil, circuitCS_eval_ket, map_smul, smul_smul]
        cases x q0 <;> cases x q1 <;> simp
      simpa using h
    simpa [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, List.append_assoc,
      Circuit.matrix_append, mul_assoc] using h4
  | Omega =>
    have h8 : Circuit.matrix (circuitOmega q0 ++ circuitOmega q0 ++ circuitOmega q0 ++
        circuitOmega q0 ++ circuitOmega q0 ++ circuitOmega q0 ++ circuitOmega q0 ++
        circuitOmega q0) = 1 := by
      have h := circuit_matrix_eq_of_eval_ket
        (C := circuitOmega q0 ++ circuitOmega q0 ++ circuitOmega q0 ++ circuitOmega q0 ++
          circuitOmega q0 ++ circuitOmega q0 ++ circuitOmega q0 ++ circuitOmega q0)
        (D := []) fun x => by
        simp only [Circuit.eval_append, Circuit.eval_nil, circuitOmega_eval, smul_smul]
        have hpow : Complex.exp (Complex.I * (π / 4)) * Complex.exp (Complex.I * (π / 4)) *
            Complex.exp (Complex.I * (π / 4)) * Complex.exp (Complex.I * (π / 4)) *
            Complex.exp (Complex.I * (π / 4)) * Complex.exp (Complex.I * (π / 4)) *
            Complex.exp (Complex.I * (π / 4)) * Complex.exp (Complex.I * (π / 4)) = 1 := by
          simp only [← Complex.exp_add]
          have harg : Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) +
              Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) +
              Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) +
              Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) =
              2 * (π : ℂ) * Complex.I := by ring
          rw [harg, Complex.exp_two_pi_mul_I]
        rw [show (Complex.exp (Complex.I * (π / 4)) *
            (Complex.exp (Complex.I * (π / 4)) *
            (Complex.exp (Complex.I * (π / 4)) *
            (Complex.exp (Complex.I * (π / 4)) *
            (Complex.exp (Complex.I * (π / 4)) *
            (Complex.exp (Complex.I * (π / 4)) *
            (Complex.exp (Complex.I * (π / 4)) *
              Complex.exp (Complex.I * (π / 4))))))))) = 1 by
          simpa only [← mul_assoc] using hpow, one_smul]
      simpa using h
    simpa [SynthOp.adjoint, synthOpsToCircuit, SynthOp.toCircuit, List.append_assoc,
      Circuit.matrix_append, mul_assoc] using h8

/-- Adjoint of a list of `SynthOp`s. -/
@[expose] def synthOpsAdjoint (ops : List SynthOp) : List SynthOp :=
  (ops.reverse.map SynthOp.adjoint).flatten

theorem synthOpsAdjoint_length_le (ops : List SynthOp) :
    (synthOpsAdjoint ops).length ≤ 7 * ops.length := by
  induction ops with
  | nil => simp [synthOpsAdjoint]
  | cons op ops ih =>
    simp only [synthOpsAdjoint, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, List.length_cons] at ih ⊢
    have h1 : op.adjoint.length ≤ 7 := by cases op <;> simp [SynthOp.adjoint]
    omega

theorem synthOpsAdjoint_eval_cancel {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1)
    (ops : List SynthOp) (ψ : Qubits n) :
    Circuit.eval (synthOpsToCircuit q0 q1 h01 (synthOpsAdjoint ops))
      (Circuit.eval (synthOpsToCircuit q0 q1 h01 ops) ψ) = ψ := by
  induction ops generalizing ψ with
  | nil => simp [synthOpsAdjoint, synthOpsToCircuit]
  | cons op ops ih =>
    have h1 : synthOpsToCircuit q0 q1 h01 (op :: ops) =
        op.toCircuit q0 q1 h01 ++ synthOpsToCircuit q0 q1 h01 ops := rfl
    have h2 : synthOpsToCircuit q0 q1 h01 (synthOpsAdjoint (op :: ops)) =
        synthOpsToCircuit q0 q1 h01 (synthOpsAdjoint ops) ++
        synthOpsToCircuit q0 q1 h01 op.adjoint := by
      simp [synthOpsAdjoint, synthOpsToCircuit, List.map_append, List.flatten_append]
    rw [h1, h2, Circuit.eval_append, Circuit.eval_append, ih]
    rw [← Circuit.eval_append]
    have hm : Circuit.matrix (op.toCircuit q0 q1 h01 ++
        synthOpsToCircuit q0 q1 h01 op.adjoint) = 1 := by
      rw [Circuit.matrix_append]
      exact op.adjoint_matrix q0 q1 h01
    simp [Circuit.eval, hm]

/-- Controlled evaluation of a single `SynthOp` on `(c, q0, q1, d)` when `scratch d = 0`:
if `c = 0`, acts as identity; if `c = 1`, acts as `op.toCircuit q0 q1 h01`! -/
theorem SynthOp.eval_toControlledCircuit_ket {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) (op : SynthOp)
    (x : Fin n → Bool) (hxd : x d = false) :
    Circuit.eval (op.toControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d) (ket x) =
      if x c then Circuit.eval (op.toCircuit q0 q1 h01) (ket x) else ket x := by
  have hX_ket (u : Fin n) (z : Fin n → Bool) :
      Circuit.eval (circuitX u) (ket z) = ket (Function.update z u (!z u)) := by
    have hm : Circuit.eval (circuitX u) (ket z) = (place1 Gate.not u).eval (ket z) := by
      simp [Circuit.eval, PlacedGate.eval, circuitX_matrix]
    rw [hm]
    change (PlacedGate.mk 1 (Gate.ofPerm _) (wire1 u)).eval (ket z) = _
    rw [PlacedGate.eval_ofPerm_ket]
    congr 1; funext j
    by_cases hju : j = u
    · subst hju
      exact (splitEquiv_symm_apply_wire (wire1 j) _ _ 0).trans
        (by rw [Function.update_self]; rfl)
    · have hnot : ¬∃ i, wire1 u i = j := by rintro ⟨i, hi⟩; exact hju hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
        Function.update_of_ne hju]
  cases op with
  | H1 =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_cons, Circuit.eval_nil]
    have hm : Circuit.eval (circuitControlledH c q1 hc1) (ket x) =
        (place2 (Gate.controlled Gate.hadamard) c q1 hc1).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval, circuitControlledH_matrix]
    rw [hm, place2_controlled_eval_ket]
  | S1 =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_cons, Circuit.eval_nil,
      circuitCS_eval_ket]
    rw [place1_diag_eval_ket gateS (fun b => if b then Complex.I else 1)
      (fun y x => gateS_apply y x) q1 x]
    cases x c <;> simp
  | X0 =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_cons, Circuit.eval_nil,
      place2_cnot_eval_ket, hX_ket]
    cases x c <;> simp [Function.update_eq_self]
  | X1 =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_cons, Circuit.eval_nil,
      place2_cnot_eval_ket, hX_ket]
    cases x c <;> simp [Function.update_eq_self]
  | CNOT01 =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_cons, Circuit.eval_nil]
    have hm : Circuit.eval (circuitToffoli c q0 q1 hc0 hc1 h01) (ket x) =
        (place3 Gate.toffoli c q0 q1 hc0 hc1 h01).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval, circuitToffoli_matrix]
    rw [hm, place3_toffoli_eval_ket, place2_cnot_eval_ket]
    cases x c <;> simp [Function.update_eq_self]
  | CNOT10 =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_cons, Circuit.eval_nil]
    have hm : Circuit.eval (circuitToffoli c q1 q0 hc1 hc0 h01.symm) (ket x) =
        (place3 Gate.toffoli c q1 q0 hc1 hc0 h01.symm).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval, circuitToffoli_matrix]
    rw [hm, place3_toffoli_eval_ket, place2_cnot_eval_ket]
    cases x c <;> simp [Function.update_eq_self]
  | CS =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_append, circuitCS_eval_ket]
    have hm (z : Fin n → Bool) : Circuit.eval (circuitToffoli c q0 d hc0 hcd h0d) (ket z) =
        (place3 Gate.toffoli c q0 d hc0 hcd h0d).eval (ket z) := by
      simp [Circuit.eval, PlacedGate.eval, circuitToffoli_matrix]
    rw [hm, place3_toffoli_eval_ket, circuitCS_eval_ket, map_smul, hm, place3_toffoli_eval_ket]
    simp only [Function.update_self, Function.update_of_ne h1d, Function.update_of_ne hcd,
      Function.update_of_ne h0d, Function.update_idem, hxd, Bool.false_xor]
    have hx : ((x c && x q0) ^^ (x c && x q0)) = false := by cases x c <;> cases x q0 <;> rfl
    rw [hx, ← hxd, Function.update_eq_self]
    cases x c <;> cases x q0 <;> cases x q1 <;> simp
  | Omega =>
    simp only [toControlledCircuit, toCircuit, Circuit.eval_cons, Circuit.eval_nil,
      circuitOmega_eval]
    rw [place1_diag_eval_ket Gate.phaseT
      (fun b => if b then Complex.exp (Complex.I * (π / 4)) else 1)
      (fun y x => Gate.phaseT_apply y x) c x]
    cases x c <;> simp

/-- Controlled expansion of a list of `SynthOp`s. -/
@[expose] noncomputable def synthOpsToControlledCircuit {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) (ops : List SynthOp) : Circuit n :=
  (ops.map (SynthOp.toControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d)).flatten

theorem synthOpsToControlledCircuit_isOver_HSTCNOT {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) (ops : List SynthOp) :
    Circuit.IsOver gateSetHSTCNOT
      (synthOpsToControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d ops) := by
  intro g hg
  rw [synthOpsToControlledCircuit, List.mem_flatten] at hg
  rcases hg with ⟨C, hC, hg⟩
  rcases List.mem_map.mp hC with ⟨op, _, rfl⟩
  exact op.toControlledCircuit_isOver_HSTCNOT c q0 q1 d hc0 hc1 hcd h01 h0d h1d g hg

theorem synthOpsToControlledCircuit_length_le {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) (ops : List SynthOp) :
    (synthOpsToControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d ops).length ≤
      60 * ops.length := by
  induction ops with
  | nil => simp [synthOpsToControlledCircuit]
  | cons op ops ih =>
    simp only [synthOpsToControlledCircuit, List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons] at ih ⊢
    have h1 := op.toControlledCircuit_length_le c q0 q1 d hc0 hc1 hcd h01 h0d h1d
    omega

/-- Controlled evaluation of a list of `SynthOp`s on any state where `c` is fixed to `b` and
scratch qubit `d` is in `|0⟩`. -/
theorem eval_synthOpsToControlledCircuit_ket {n : ℕ} (c q0 q1 d : Fin n)
    (hc0 : c ≠ q0) (hc1 : c ≠ q1) (hcd : c ≠ d)
    (h01 : q0 ≠ q1) (h0d : q0 ≠ d) (h1d : q1 ≠ d) (ops : List SynthOp)
    (x : Fin n → Bool) (hxd : x d = false) :
    Circuit.eval (synthOpsToControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d ops) (ket x) =
      if x c then Circuit.eval (synthOpsToCircuit q0 q1 h01 ops) (ket x) else ket x := by
  -- Prove simultaneously that `op.toCircuit q0 q1 h01` never touches `c` or `d`.
  have hnot_cd (op : SynthOp) :
      ∀ g ∈ op.toCircuit q0 q1 h01, ∀ i : Fin g.arity, g.wires i ≠ c ∧ g.wires i ≠ d := by
    intro g hg i
    have h1 (u : Fin n) (huc : u ≠ c) (hud : u ≠ d) (U : Gate 1) :
        ∀ j : Fin (place1 U u).arity, (place1 U u).wires j ≠ c ∧ (place1 U u).wires j ≠ d := by
      intro j; fin_cases j; exact ⟨huc, hud⟩
    have h2 (u v : Fin n) (huv : u ≠ v) (huc : u ≠ c) (hud : u ≠ d)
        (hvc : v ≠ c) (hvd : v ≠ d) (U : Gate 2) :
        ∀ j : Fin (place2 U u v huv).arity,
          (place2 U u v huv).wires j ≠ c ∧ (place2 U u v huv).wires j ≠ d := by
      intro j
      fin_cases j
      · exact ⟨huc, hud⟩
      · exact ⟨hvc, hvd⟩
    cases op
    · simp only [SynthOp.toCircuit, List.mem_singleton] at hg; subst hg
      exact h1 q1 hc1.symm h1d _ i
    · simp only [SynthOp.toCircuit, List.mem_singleton] at hg; subst hg
      exact h1 q1 hc1.symm h1d _ i
    · simp only [SynthOp.toCircuit, circuitX_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact h1 q0 hc0.symm h0d _ i
    · simp only [SynthOp.toCircuit, circuitX_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact h1 q1 hc1.symm h1d _ i
    · simp only [SynthOp.toCircuit, List.mem_singleton] at hg; subst hg
      exact h2 q0 q1 h01 hc0.symm h0d hc1.symm h1d _ i
    · simp only [SynthOp.toCircuit, List.mem_singleton] at hg; subst hg
      exact h2 q1 q0 h01.symm hc1.symm h1d hc0.symm h0d _ i
    · simp only [SynthOp.toCircuit, circuitCS_eq, circuitTdag_eq, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h2 q0 q1 h01 hc0.symm h0d hc1.symm h1d _ i
      · exact h1 q1 hc1.symm h1d _ i
      · exact h1 q1 hc1.symm h1d _ i
      · exact h1 q1 hc1.symm h1d _ i
      · exact h1 q1 hc1.symm h1d _ i
      · exact h2 q0 q1 h01 hc0.symm h0d hc1.symm h1d _ i
      · exact h1 q0 hc0.symm h0d _ i
      · exact h1 q1 hc1.symm h1d _ i
    · simp only [SynthOp.toCircuit, circuitOmega, circuitX_eq, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact h1 q0 hc0.symm h0d _ i
  induction ops generalizing x with
  | nil => simp [synthOpsToControlledCircuit, synthOpsToCircuit]
  | cons op ops ih =>
    have h1 : synthOpsToControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d (op :: ops) =
        op.toControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d ++
        synthOpsToControlledCircuit c q0 q1 d hc0 hc1 hcd h01 h0d h1d ops := rfl
    have h2 : synthOpsToCircuit q0 q1 h01 (op :: ops) =
        op.toCircuit q0 q1 h01 ++ synthOpsToCircuit q0 q1 h01 ops := rfl
    rw [h1, h2, Circuit.eval_append, Circuit.eval_append,
      op.eval_toControlledCircuit_ket c q0 q1 d hc0 hc1 hcd h01 h0d h1d x hxd]
    split_ifs with hxc
    · -- Expand `Circuit.eval (op.toCircuit q0 q1 h01) (ket x)` in the computational basis;
      -- every basis state `y` with nonzero amplitude satisfies `y c = true` and `y d = false`!
      set ψ := Circuit.eval (op.toCircuit q0 q1 h01) (ket x)
      rw [← sum_smul_ket ψ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [map_smul]
      by_cases hy0 : ψ.ofLp y = 0
      · simp [hy0]
      · have hyc : y c = x c := by
          by_contra hne
          apply hy0
          have hmat := Circuit.matrix_eq_zero_of_ne (C := op.toCircuit q0 q1 h01)
            (fun g hg i => (hnot_cd op g hg i).1) hne
          simpa [ψ, Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct] using hmat
        have hyd : y d = x d := by
          by_contra hne
          apply hy0
          have hmat := Circuit.matrix_eq_zero_of_ne (C := op.toCircuit q0 q1 h01)
            (fun g hg i => (hnot_cd op g hg i).2) hne
          simpa [ψ, Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct] using hmat
        rw [ih y (hyd.trans hxd), hyc, hxc, ite_eq_left rfl]
    · rw [ih x hxd, ite_eq_right hxc]


end Papers.arxiv_2303_02131
