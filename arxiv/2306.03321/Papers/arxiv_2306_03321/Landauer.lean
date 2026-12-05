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
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Landauer's Principle, Unitary Entropy Neutrality, and Information Erasure

This module formalizes the thermodynamic and information-theoretic foundation of
`arXiv:2306.03321` (*Quantum Blockchain Miners Provide Massive Energy Savings*, Section 1 and
Section 3 `eq:landauer`, `main.tex:79,157-163,185-186`):

- **Landauer's principle** (`eq:landauer`, `main.tex:158-160`): erasing `B` bits of information
  into a heat sink at temperature `T` requires minimum energy `E = k_B T ln 2 * B`.
- **Unitary energy neutrality** (`main.tex:79,186`): any `n`-qubit quantum circuit
  (`Cslib.Quantum.Circuit n`) induces a unitary conjugation on density matrices that preserves
  von Neumann entropy (`Cslib.Quantum.vonNeumannEntropy`), so unitary evolution incurs zero
  Landauer information-erasure cost.
- **Qubit measurement/reset erasure bound** (`main.tex:186`): resetting or measuring a `q`-qubit
  register to a pure basis state erases at most `q` bits of von Neumann entropy (with equality on
  the maximally mixed state), giving an upper bound `k_B T ln 2 * q` independent of mining
  difficulty.
- **Classical reversible vs. irreversible erasure and NAND gate analysis** (`main.tex:162-163`):
  built on `Cslib.Probability.PMF.entropy`, injective maps erase zero bits, deterministic maps
  have nonnegative erasure, and a 2-input NAND gate on uniform inputs erases exactly
  `(3 / 4) * log₂ 3 > 1 > 0.625` bits.

## Main definitions

- `landauerBitEnergy`: minimum energy `k_B * T * Real.log 2` to erase one bit.
- `landauerEnergy`: Landauer lower bound `k_B * T * Real.log 2 * B` (`eq:landauer`).
- `circuitEntropyErased`: von Neumann entropy drop across a quantum circuit.
- `classicalEntropyErased`: Shannon entropy drop across a deterministic map on a `PMF`.
- `nandGate`: 2-input classical Boolean NAND gate.

## Main results

- `landauerEnergy_div_landauerEnergy`: ratios of Landauer energies cancel `k_B T ln 2`.
- `circuitEntropyErased_eq_zero` and `circuitUnitaryLandauerEnergy_eq_zero`: unitary quantum
  circuits preserve von Neumann entropy and incur zero Landauer erasure energy.
- `registerResetEntropy_le_qubits` and `registerResetEntropy_maximallyMixed`: resetting `q`
  qubits erases at most `q` bits, achieved by the maximally mixed state.
- `classicalEntropyErased_eq_zero_of_injective`: reversible classical maps erase zero bits.
- `nandGate_uniform_entropyErased` and `nandGate_uniform_entropyErased_gt_paper`: exact uniform
  NAND-gate Shannon erasure `(3 / 4) * log₂ 3`, strictly exceeding `1` and the paper's cited
  empirical `0.625` bits/gate.
-/

public section

namespace Papers.arxiv_2306_03321

open Cslib.Quantum
open scoped Matrix ComplexOrder

/-! ### Landauer's Principle (`eq:landauer`, `main.tex:157-161`) -/

/-- Minimum thermodynamic energy `k_B * T * ln 2` required to erase a single bit of information
at heat-sink temperature `T` with Boltzmann constant `k_B` (`eq:landauer`, `main.tex:158-161`). -/
@[expose] noncomputable def landauerBitEnergy (kB T : ℝ) : ℝ :=
  kB * T * Real.log 2

/-- Landauer's lower bound `E = k_B * T * ln 2 * B` on the minimum energy required to erase `B`
bits of information at heat-sink temperature `T` (`eq:landauer`, `main.tex:158-160`). -/
@[expose] noncomputable def landauerEnergy (kB T B : ℝ) : ℝ :=
  landauerBitEnergy kB T * B

/-- The single-bit Landauer energy is strictly positive for positive `k_B` and `T`. -/
theorem landauerBitEnergy_pos {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    0 < landauerBitEnergy kB T := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact mul_pos (mul_pos hkB hT) hlog

/-- The single-bit Landauer energy is nonnegative for nonnegative `k_B` and `T`. -/
theorem landauerBitEnergy_nonneg {kB T : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T) :
    0 ≤ landauerBitEnergy kB T := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact mul_nonneg (mul_nonneg hkB hT) hlog

/-- Erasing zero bits has zero Landauer energy cost. -/
@[simp] theorem landauerEnergy_zero (kB T : ℝ) :
    landauerEnergy kB T 0 = 0 := by
  simp [landauerEnergy]

/-- Landauer energy is additive in the number of erased bits. -/
theorem landauerEnergy_add (kB T B₁ B₂ : ℝ) :
    landauerEnergy kB T (B₁ + B₂) = landauerEnergy kB T B₁ + landauerEnergy kB T B₂ := by
  simp only [landauerEnergy]
  ring

/-- Landauer energy is homogeneous in the number of erased bits. -/
theorem landauerEnergy_mul (kB T c B : ℝ) :
    landauerEnergy kB T (c * B) = c * landauerEnergy kB T B := by
  simp only [landauerEnergy]
  ring

/-- Landauer energy is nonnegative for nonnegative `k_B`, `T`, and `B`. -/
theorem landauerEnergy_nonneg {kB T B : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    0 ≤ landauerEnergy kB T B :=
  mul_nonneg (landauerBitEnergy_nonneg hkB hT) hB

/-- Landauer energy is strictly positive for strictly positive `k_B`, `T`, and `B`. -/
theorem landauerEnergy_pos {kB T B : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hB : 0 < B) :
    0 < landauerEnergy kB T B :=
  mul_pos (landauerBitEnergy_pos hkB hT) hB

/-- Landauer energy is monotone in the number of erased bits when `k_B, T ≥ 0`. -/
@[gcongr] theorem landauerEnergy_mono {kB T B₁ B₂ : ℝ}
    (hkB : 0 ≤ kB) (hT : 0 ≤ T) (hB : B₁ ≤ B₂) :
    landauerEnergy kB T B₁ ≤ landauerEnergy kB T B₂ :=
  mul_le_mul_of_nonneg_left hB (landauerBitEnergy_nonneg hkB hT)

/-- Landauer energy is strictly monotone in the number of erased bits when `k_B, T > 0`. -/
theorem landauerEnergy_strictMono {kB T B₁ B₂ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hB : B₁ < B₂) :
    landauerEnergy kB T B₁ < landauerEnergy kB T B₂ :=
  mul_lt_mul_of_pos_left hB (landauerBitEnergy_pos hkB hT)

/-- **Temperature- and constant-independence of Landauer energy ratios**: for any shared positive
Boltzmann constant `k_B` and heat-sink temperature `T`, the ratio of two Landauer minimum energies
equals the ratio of the erased bit counts. -/
theorem landauerEnergy_div_landauerEnergy {kB T B₁ B₂ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) :
    landauerEnergy kB T B₁ / landauerEnergy kB T B₂ = B₁ / B₂ := by
  have hpos : landauerBitEnergy kB T ≠ 0 := (landauerBitEnergy_pos hkB hT).ne'
  simp only [landauerEnergy]
  exact mul_div_mul_left B₁ B₂ hpos

/-- Room-temperature physical Boltzmann constant (`k_B = 1.380649e-23` J/K, SI 2019 exact) and
heat sink `T = 293.15` K yield `k_B * T * ln 2 ∈ (2.80e-21, 2.81e-21)` J, matching the paper's
room-temperature bit energy `2.8e-21` J (`main.tex:161,186`). -/
theorem roomTemp_landauerBitEnergy_bounds :
    (2.80e-21 : ℝ) < landauerBitEnergy (1.380649e-23) 293.15 ∧
      landauerBitEnergy (1.380649e-23) 293.15 < 2.81e-21 := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  constructor <;> simp only [landauerBitEnergy] <;> nlinarith

/-! ### Unitary Evolution Is Entropy-Preserving / Energy-Neutral (`main.tex:79,186`) -/

/-- The von Neumann entropy erased by applying an `n`-qubit quantum circuit `C` to a density
matrix `ρ`, defined as `S(ρ) - S(U ρ U†)` where `U = C.matrix`. -/
@[expose] noncomputable def circuitEntropyErased {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  vonNeumannEntropy ρ - vonNeumannEntropy ((C.matrix : Matrix _ _ ℂ) * ρ *
    (C.matrix : Matrix _ _ ℂ)ᴴ)

/-- **Unitary evolution preserves von Neumann entropy** (`main.tex:79,186`): every `n`-qubit
quantum circuit `C` induces a unitary matrix `C.matrix`, so conjugating any density matrix `ρ`
by `C.matrix` erases zero bits of von Neumann entropy. -/
theorem circuitEntropyErased_eq_zero {n : ℕ} (C : Cslib.Quantum.Circuit n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    circuitEntropyErased C ρ = 0 := by
  have hU : (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp C.matrix.property)
  have heq : vonNeumannEntropy ((C.matrix : Matrix _ _ ℂ) * ρ * (C.matrix : Matrix _ _ ℂ)ᴴ) =
      vonNeumannEntropy ρ :=
    vonNeumannEntropy_conj_isometry hU hρ.posSemidef.isHermitian
  simp [circuitEntropyErased, heq]

/-- **Unitary quantum circuit execution is Landauer energy-neutral** (`main.tex:79,186`):
the Landauer erasure energy associated with any unitary `n`-qubit quantum circuit `C` acting on
any density matrix `ρ` is identically `0`. -/
theorem circuitUnitaryLandauerEnergy_eq_zero {n : ℕ} (kB T : ℝ)
    (C : Cslib.Quantum.Circuit n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    landauerEnergy kB T (circuitEntropyErased C ρ) = 0 := by
  rw [circuitEntropyErased_eq_zero C hρ, landauerEnergy_zero]

/-- Evolving a pure state `|x⟩` through any quantum circuit `C` yields a pure state with zero
von Neumann entropy. -/
theorem circuit_run_vonNeumannEntropy_zero {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (x : Fin n → Bool) :
    vonNeumannEntropy (pureState (C.run x)) = 0 :=
  vonNeumannEntropy_pureState (C.norm_run x)

/-- **Qubit measurement/reset erasure upper bound** (`main.tex:186`): resetting any `q`-qubit
density matrix `ρ` to a pure computational basis state erases at most `q` bits of von Neumann
entropy (equivalently, `S(ρ) ≤ q`). -/
theorem registerResetEntropy_le_qubits {q : ℕ}
    {ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ q := by
  calc
    vonNeumannEntropy ρ ≤ Real.logb 2 (Fintype.card (Fin q → Bool)) :=
      vonNeumannEntropy_le_logb_card hρ
    _ = Real.logb 2 ((2 : ℝ) ^ q) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    _ = q := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- **Tightness on the maximally mixed `q`-qubit register** (`main.tex:186`): resetting the
maximally mixed state on `q` qubits to a pure state erases exactly `q` bits of von Neumann
entropy. -/
theorem registerResetEntropy_maximallyMixed (q : ℕ) :
    vonNeumannEntropy ((Fintype.card (Fin q → Bool) : ℂ)⁻¹ •
      (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)) = q := by
  rw [vonNeumannEntropy_maximallyMixed]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- **Non-ECC quantum measurement Landauer bound** (`main.tex:186`): resetting or measuring any
`q`-qubit state to a pure basis state requires at most `landauerEnergy kB T q` Joules,
independent of the algorithm, search difficulty, or target success probability. -/
theorem registerResetLandauerEnergy_le {q : ℕ} {kB T : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T)
    {ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    landauerEnergy kB T (vonNeumannEntropy ρ) ≤ landauerEnergy kB T q :=
  landauerEnergy_mono hkB hT (registerResetEntropy_le_qubits hρ)

/-! ### Classical Reversible vs. Irreversible Erasure and NAND Gates (`main.tex:157-163`) -/

/-- Shannon entropy (in bits) erased by applying a deterministic map `f : α → β` to a finite
probability distribution `p : PMF α`. -/
@[expose] noncomputable def classicalEntropyErased {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) : ℝ :=
  Cslib.Probability.PMF.entropy p - Cslib.Probability.PMF.entropy (p.map f)

/-- Every deterministic classical operation has nonnegative Shannon entropy erasure. -/
theorem classicalEntropyErased_nonneg {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) :
    0 ≤ classicalEntropyErased p f :=
  sub_nonneg.mpr (Cslib.Probability.PMF.entropy_map_le p f)

/-- Every reversible (injective) classical operation erases zero bits of Shannon entropy and
incurs zero Landauer energy cost. -/
theorem classicalEntropyErased_eq_zero_of_injective {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) {f : α → β} (hf : Function.Injective f) :
    classicalEntropyErased p f = 0 := by
  simp [classicalEntropyErased, Cslib.Probability.PMF.entropy_map_of_injective p hf]

/-- The classical 2-input Boolean NAND gate (`main.tex:162-163`). -/
@[expose] def nandGate (p : Bool × Bool) : Bool :=
  !(p.1 && p.2)

/-- Exact Shannon entropy erased by a single 2-input NAND gate on uniformly distributed inputs:
`H(U₄) - H(NAND(U₄)) = (3 / 4) * log₂ 3` bits (`≈ 1.1887` bits). -/
theorem nandGate_uniform_entropyErased :
    classicalEntropyErased (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)) nandGate =
      (3 / 4 : ℝ) * Real.logb 2 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hin : Cslib.Probability.PMF.entropy
      (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)) = 2 := by
    rw [Cslib.Probability.PMF.entropy_uniform]
    have hcard : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hmap_false :
      ((Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)).map nandGate false).toReal =
        (1 / 4 : ℝ) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, nandGate, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_prod, Fintype.card_bool, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero]
    norm_num
  have hmap_true :
      ((Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)).map nandGate true).toReal =
        (3 / 4 : ℝ) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, nandGate, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_prod, Fintype.card_bool, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, ↓reduceIte, Bool.true_eq_false, zero_add]
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have hout : Cslib.Probability.PMF.entropy
      ((Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)).map nandGate) =
      2 - (3 / 4 : ℝ) * Real.logb 2 3 := by
    rw [Cslib.Probability.PMF.entropy_eq_sum, Fintype.sum_bool, hmap_true, hmap_false]
    simp only [Real.negMulLog, Real.logb]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, hlog4]
      ring
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), hlog4]
    rw [hlog14, hlog34]
    field_simp [hlog2_ne]
    ring
  rw [classicalEntropyErased, hin, hout]
  ring

/-- A uniform-input 2-input NAND gate erases strictly more than `1` bit, hence strictly more than
the paper's cited empirical figure of `0.625` bits/NAND gate (`main.tex:163`), confirming that the
paper's classical Landauer energy baseline is conservative with respect to uniform NAND erasure. -/
theorem nandGate_uniform_entropyErased_gt_paper :
    (0.625 : ℝ) <
        classicalEntropyErased (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)) nandGate ∧
      (1 : ℝ) <
        classicalEntropyErased (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)) nandGate := by
  rw [nandGate_uniform_entropyErased]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `2^4 = 16 < 27 = 3^3`, hence `(4 / 3) < log₂ 3`, hence `1 < (3 / 4) * log₂ 3`.
  have h16_lt_27 : (2 : ℝ) ^ (4 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog_ineq : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) h16_lt_27
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have hgt1 : (1 : ℝ) < (3 / 4 : ℝ) * Real.logb 2 3 := by
    rw [Real.logb, show (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) =
      (3 * Real.log 3) / (4 * Real.log 2) by ring]
    rw [one_lt_div (by positivity)]
    exact hlog_ineq
  exact ⟨by linarith, hgt1⟩

end Papers.arxiv_2306_03321
