module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Ayanzadeh, Ahmad Mousavi, Amirhossein
   Basareh, Narges Alavisamani, Kazem Taram, "Enigma: Application-Layer Privacy for Quantum
   Optimization on Untrusted Computers", arXiv:2311.13546, https://arxiv.org/abs/2311.13546.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13546.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enigma-I: Ciphering Coefficients (arXiv:2311.13546, Section 4)

Formalizes Section 4 (`sec:e1`, `main.tex:476-627`) of `arXiv:2311.13546`:
spin-flip coefficient encryption, positive stretching, energy-spectrum and global-minimum
preservation, spectral-gap scaling, output-distribution decryption, target-subset keyspace
counting, the zero-linear-coefficient invariance remark, and a formalization note on the
stretching precision formula (`main.tex:614-616`).

## Main definitions

* `flipSpin`, `flipBool`, `decryptDist`: target-qubit spin/bit flips and distribution decryption.
* `enigmaIFlip`, `enigmaIScale`, `enigmaIScaleCoeffs`, `enigmaI`, `enigmaIDefaultScale`:
  Enigma-I transformations (`main.tex:520-534`, `eqn:e2_stretching`).

## Main results

* `eval_enigmaIFlip`, `energyMultiset_enigmaIFlip`, `isGlobalMin_enigmaIFlip_iff`:
  spin flips preserve the energy spectrum and bijectively map global minima (`main.tex:539-541`).
* `eval_enigmaI`, `isGlobalMin_enigmaI_iff`, `spectralGap_enigmaI`,
  `spectralGap_le_enigmaI_defaultScale`: Enigma-I preserves global minima under decryption and
  never decreases the spectral gap for `τ = 1 + |x|` (`main.tex:558-579`).
* `expectedEnergy_decryptDist_enigmaI`, `approxRatio_enigmaI`: output-distribution decryption
  preserves probabilities and Approximation Ratio (`sec:e1_decoding`).
* `card_targetSubsets_of_card`, `card_targetSubsets`: keyspace counts `C(n, |T|)` and `2^n`
  (`eqn:e1_attack_complexity`, `main.tex:603-609`).
* `enigmaI_precision_formula_discrepancy`: formalization note for `main.tex:614-616`
  (`1 / (3 * α)` vs `(4 - 1) / α = 3 / α`).
-/

public section

namespace Papers.arxiv_2311_13546

open Finset

/-! ### Spin flips and Enigma-I transformations -/

/-- Flip the signs of entries in a spin vector at target coordinates `T` (`main.tex:536-541`). -/
def flipSpin {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ T then -z i else z i

/-- Toggle Boolean values at target coordinates `T` (`sec:e1_decoding`, `main.tex:579`). -/
def flipBool {n : ℕ} (T : Finset (Fin n)) (b : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if i ∈ T then !b i else b i

/-- Decrypt an output distribution `p` by toggling the target qubits `T` (`sec:e1_decoding`). -/
def decryptDist {n : ℕ} (T : Finset (Fin n)) (p : (Fin n → Bool) → ℝ) :
    (Fin n → Bool) → ℝ :=
  fun b ↦ p (flipBool T b)

/-- Coordinate formula for `flipSpin`. -/
theorem flipSpin_apply {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℝ) (i : Fin n) :
    flipSpin T z i = if i ∈ T then -z i else z i := by
  rfl

/-- Coordinate formula for `flipBool`. -/
theorem flipBool_apply {n : ℕ} (T : Finset (Fin n)) (b : Fin n → Bool) (i : Fin n) :
    flipBool T b i = if i ∈ T then !b i else b i := by
  rfl

/-- `flipSpin T` is an involution. -/
@[simp]
theorem flipSpin_flipSpin {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℝ) :
    flipSpin T (flipSpin T z) = z := by
  funext i
  by_cases hi : i ∈ T <;> simp [flipSpin, hi]

/-- `flipBool T` is an involution. -/
@[simp]
theorem flipBool_flipBool {n : ℕ} (T : Finset (Fin n)) (b : Fin n → Bool) :
    flipBool T (flipBool T b) = b := by
  funext i
  by_cases hi : i ∈ T <;> simp [flipBool, hi]

/-- `flipSpin T` commutes with `spinOfBool` and `flipBool T`. -/
theorem spinOfBool_flipBool {n : ℕ} (T : Finset (Fin n)) (b : Fin n → Bool) :
    spinOfBool (flipBool T b) = flipSpin T (spinOfBool b) := by
  funext i
  by_cases hi : i ∈ T
  · cases hbi : b i <;> simp [flipBool, flipSpin, hi, hbi]
  · simp [spinOfBool_apply, flipBool, flipSpin, hi]

/-- `flipSpin T` preserves `IsSpinVec`. -/
theorem isSpinVec_flipSpin {n : ℕ} (T : Finset (Fin n)) {z : Fin n → ℝ} (hz : IsSpinVec z) :
    IsSpinVec (flipSpin T z) := by
  rw [isSpinVec_iff] at hz ⊢
  intro i
  by_cases hi : i ∈ T
  · rcases hz i with h | h
    · right; simp [flipSpin, hi, h]
    · left; simp [flipSpin, hi, h]
  · simp [flipSpin, hi, hz i]

/-- `flipSpin T z` is a spin vector iff `z` is a spin vector. -/
theorem isSpinVec_flipSpin_iff {n : ℕ} (T : Finset (Fin n)) {z : Fin n → ℝ} :
    IsSpinVec (flipSpin T z) ↔ IsSpinVec z := by
  refine ⟨fun h ↦ ?_, isSpinVec_flipSpin T⟩
  simpa [flipSpin_flipSpin] using isSpinVec_flipSpin T h

/-- Enigma-I sign-flip coefficient transformation (`main.tex:520-534`):
negate `h i` for `i ∈ T` and negate `J i j` whenever exactly one of `i, j` belongs to `T`. -/
def enigmaIFlip {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n) : IsingHamiltonian n where
  h := fun i ↦ if i ∈ T then -H.h i else H.h i
  J := fun i j ↦ if (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T) then -H.J i j else H.J i j
  offset := H.offset

/-- Scaling an Ising Hamiltonian objective by `τ` (`main.tex:558`). -/
def enigmaIScale {n : ℕ} (τ : ℝ) (H : IsingHamiltonian n) : IsingHamiltonian n where
  h := fun i ↦ τ * H.h i
  J := fun i j ↦ τ * H.J i j
  offset := τ * H.offset

/-- Scaling only the linear and quadratic coefficients (`h` and `J`) by `τ`, keeping `offset`
fixed (`main.tex:559`). -/
def enigmaIScaleCoeffs {n : ℕ} (τ : ℝ) (H : IsingHamiltonian n) : IsingHamiltonian n where
  h := fun i ↦ τ * H.h i
  J := fun i j ↦ τ * H.J i j
  offset := H.offset

/-- Full Enigma-I obfuscation: apply target-qubit sign flips `T` followed by positive scaling `τ`
(`sec:e1`, `main.tex:484-570`). -/
def enigmaI {n : ℕ} (T : Finset (Fin n)) (τ : ℝ) (H : IsingHamiltonian n) :
    IsingHamiltonian n :=
  enigmaIScale τ (enigmaIFlip T H)

/-- Default Enigma-I stretching factor `τ = 1 + |x|` (`eqn:e2_stretching`, `main.tex:566`). -/
def enigmaIDefaultScale (x : ℝ) : ℝ :=
  1 + |x|

/-- The default Enigma-I stretching factor satisfies `1 ≤ τ` for every real draw `x`. -/
theorem one_le_enigmaIDefaultScale (x : ℝ) : 1 ≤ enigmaIDefaultScale x := by
  unfold enigmaIDefaultScale
  linarith [abs_nonneg x]

/-- The default Enigma-I stretching factor is strictly positive. -/
theorem enigmaIDefaultScale_pos (x : ℝ) : 0 < enigmaIDefaultScale x := by
  linarith [one_le_enigmaIDefaultScale x]

/-- Multiset of all energy values of `H` over the `2^n` spin configurations `{-1, +1}ⁿ`. -/
def energyMultiset {n : ℕ} (H : IsingHamiltonian n) : Multiset ℝ :=
  (Finset.univ : Finset (Fin n → Bool)).val.map (fun b ↦ H.eval (spinOfBool b))

/-! ### Energy, spectrum, and global-minimum preservation -/

/-- Exact energy identity under Enigma-I spin flips:
`(enigmaIFlip T H).eval (flipSpin T z) = H.eval z` (`main.tex:539-541`). -/
theorem eval_enigmaIFlip {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    (enigmaIFlip T H).eval (flipSpin T z) = H.eval z := by
  simp only [IsingHamiltonian.eval_eq, enigmaIFlip, flipSpin]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ T <;> simp [hi]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]

/-- Dual energy identity: `(enigmaIFlip T H).eval z = H.eval (flipSpin T z)`. -/
theorem eval_enigmaIFlip_self {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n)
    (z : Fin n → ℝ) :
    (enigmaIFlip T H).eval z = H.eval (flipSpin T z) := by
  simpa [flipSpin_flipSpin] using eval_enigmaIFlip T H (flipSpin T z)

/-- Spin flips leave the set of energy levels invariant (`main.tex:540`). -/
theorem energySet_enigmaIFlip {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n) :
    (enigmaIFlip T H).energySet = H.energySet := by
  ext r
  rw [IsingHamiltonian.mem_energySet_iff, IsingHamiltonian.mem_energySet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨flipSpin T z, isSpinVec_flipSpin T hz, (eval_enigmaIFlip_self T H z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨flipSpin T z, isSpinVec_flipSpin T hz, eval_enigmaIFlip T H z⟩

/-- `flipBool T` bundled as an equivalence `(Fin n → Bool) ≃ (Fin n → Bool)`. -/
private def flipBoolEquiv {n : ℕ} (T : Finset (Fin n)) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flipBool T
  invFun := flipBool T
  left_inv := flipBool_flipBool T
  right_inv := flipBool_flipBool T

/-- Spin flips leave the full multiset energy spectrum (including multiplicities) invariant
(`main.tex:540`). -/
theorem energyMultiset_enigmaIFlip {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n) :
    energyMultiset (enigmaIFlip T H) = energyMultiset H := by
  unfold energyMultiset
  let e := flipBoolEquiv T
  have hmap : (Finset.univ : Finset (Fin n → Bool)).val.map e =
      (Finset.univ : Finset (Fin n → Bool)).val := by
    have hfin : (Finset.univ : Finset (Fin n → Bool)).map e.toEmbedding = Finset.univ := by
      ext b
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
      exact ⟨e.symm b, by simp⟩
    have hval := congr_arg Finset.val hfin
    rw [Finset.map_val] at hval
    exact hval
  calc
    (Finset.univ : Finset (Fin n → Bool)).val.map (fun b ↦ (enigmaIFlip T H).eval (spinOfBool b))
        = (Finset.univ : Finset (Fin n → Bool)).val.map
            (fun b ↦ H.eval (spinOfBool (e b))) := by
          refine Multiset.map_congr rfl fun b _ ↦ ?_
          rw [eval_enigmaIFlip_self, ← spinOfBool_flipBool]
          rfl
    _ = ((Finset.univ : Finset (Fin n → Bool)).val.map e).map
            (fun b ↦ H.eval (spinOfBool b)) := by
          rw [Multiset.map_map]
          rfl
    _ = (Finset.univ : Finset (Fin n → Bool)).val.map (fun b ↦ H.eval (spinOfBool b)) := by
          rw [hmap]

/-- Spin flips preserve the global minimum value (`main.tex:541`). -/
theorem globalMinVal_enigmaIFlip {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n) :
    (enigmaIFlip T H).globalMinVal = H.globalMinVal := by
  obtain ⟨z, hmin, hval⟩ := H.exists_isGlobalMin
  have hz : IsSpinVec z := (IsingHamiltonian.isGlobalMin_iff.1 hmin).1
  obtain ⟨w, hmin', hval'⟩ := (enigmaIFlip T H).exists_isGlobalMin
  have hw : IsSpinVec w := (IsingHamiltonian.isGlobalMin_iff.1 hmin').1
  apply le_antisymm
  · calc
      (enigmaIFlip T H).globalMinVal ≤ (enigmaIFlip T H).eval (flipSpin T z) :=
        (enigmaIFlip T H).globalMinVal_le_eval (isSpinVec_flipSpin T hz)
      _ = H.eval z := eval_enigmaIFlip T H z
      _ = H.globalMinVal := hval
  · calc
      H.globalMinVal ≤ H.eval (flipSpin T w) := H.globalMinVal_le_eval (isSpinVec_flipSpin T hw)
      _ = (enigmaIFlip T H).eval w := (eval_enigmaIFlip_self T H w).symm
      _ = (enigmaIFlip T H).globalMinVal := hval'

/-- Global minimizers under spin flips correspond bijectively via `flipSpin T`
(`main.tex:539-541`). -/
theorem isGlobalMin_enigmaIFlip_iff {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n)
    (z : Fin n → ℝ) :
    (enigmaIFlip T H).IsGlobalMin z ↔ H.IsGlobalMin (flipSpin T z) := by
  rw [IsingHamiltonian.isGlobalMin_iff_eval_eq_globalMinVal,
    IsingHamiltonian.isGlobalMin_iff_eval_eq_globalMinVal,
    isSpinVec_flipSpin_iff, eval_enigmaIFlip_self, globalMinVal_enigmaIFlip]

/-- Scaling multiplies every evaluation by `τ` (`main.tex:558`). -/
theorem eval_enigmaIScale {n : ℕ} (τ : ℝ) (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    (enigmaIScale τ H).eval z = τ * H.eval z := by
  simp only [IsingHamiltonian.eval_eq, enigmaIScale]
  have h1 : ∑ i : Fin n, τ * H.h i * z i = τ * ∑ i : Fin n, H.h i * z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 :
      ∑ i : Fin n, ∑ j : Fin n with i < j, τ * H.J i j * z i * z j =
        τ * ∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * z i * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

/-- Coefficient-only scaling preserves affine energy differences:
`(enigmaIScaleCoeffs τ H).eval z = τ * (H.eval z - H.offset) + H.offset`. -/
theorem eval_enigmaIScaleCoeffs {n : ℕ} (τ : ℝ) (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    (enigmaIScaleCoeffs τ H).eval z = τ * (H.eval z - H.offset) + H.offset := by
  simp only [IsingHamiltonian.eval_eq, enigmaIScaleCoeffs]
  have h1 : ∑ i : Fin n, τ * H.h i * z i = τ * ∑ i : Fin n, H.h i * z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 :
      ∑ i : Fin n, ∑ j : Fin n with i < j, τ * H.J i j * z i * z j =
        τ * ∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * z i * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

/-- Full Enigma-I evaluation identity: `(enigmaI T τ H).eval z = τ * H.eval (flipSpin T z)`. -/
theorem eval_enigmaI {n : ℕ} (T : Finset (Fin n)) (τ : ℝ) (H : IsingHamiltonian n)
    (z : Fin n → ℝ) :
    (enigmaI T τ H).eval z = τ * H.eval (flipSpin T z) := by
  rw [enigmaI, eval_enigmaIScale, eval_enigmaIFlip_self]

/-- For `τ > 0`, Enigma-I preserves the ordering of energies (`main.tex:558`). -/
theorem enigmaI_eval_le_iff {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) (z₁ z₂ : Fin n → ℝ) :
    (enigmaI T τ H).eval z₁ ≤ (enigmaI T τ H).eval z₂ ↔
      H.eval (flipSpin T z₁) ≤ H.eval (flipSpin T z₂) := by
  rw [eval_enigmaI, eval_enigmaI, mul_le_mul_iff_right₀ hτ]

/-- For `τ > 0`, Enigma-I preserves strict energy inequalities. -/
theorem enigmaI_eval_lt_iff {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) (z₁ z₂ : Fin n → ℝ) :
    (enigmaI T τ H).eval z₁ < (enigmaI T τ H).eval z₂ ↔
      H.eval (flipSpin T z₁) < H.eval (flipSpin T z₂) := by
  rw [eval_enigmaI, eval_enigmaI, mul_lt_mul_iff_right₀ hτ]

/-- For `τ > 0`, Enigma-I multiplies the global minimum value by `τ`. -/
theorem globalMinVal_enigmaI {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) :
    (enigmaI T τ H).globalMinVal = τ * H.globalMinVal := by
  obtain ⟨z, hmin, hval⟩ := H.exists_isGlobalMin
  have hz : IsSpinVec z := (IsingHamiltonian.isGlobalMin_iff.1 hmin).1
  obtain ⟨w, hmin', hval'⟩ := (enigmaI T τ H).exists_isGlobalMin
  have hw : IsSpinVec w := (IsingHamiltonian.isGlobalMin_iff.1 hmin').1
  apply le_antisymm
  · calc
      (enigmaI T τ H).globalMinVal ≤ (enigmaI T τ H).eval (flipSpin T z) :=
        (enigmaI T τ H).globalMinVal_le_eval (isSpinVec_flipSpin T hz)
      _ = τ * H.eval z := by rw [eval_enigmaI, flipSpin_flipSpin]
      _ = τ * H.globalMinVal := by rw [hval]
  · calc
      τ * H.globalMinVal ≤ τ * H.eval (flipSpin T w) :=
        mul_le_mul_of_nonneg_left (H.globalMinVal_le_eval (isSpinVec_flipSpin T hw)) (le_of_lt hτ)
      _ = (enigmaI T τ H).eval w := (eval_enigmaI T τ H w).symm
      _ = (enigmaI T τ H).globalMinVal := hval'

/-- **Enigma-I Recovery Theorem** (`sec:e1`, `sec:e1_decoding`, `main.tex:539-579`):
for any target set `T` and positive stretch factor `τ > 0`, a spin vector `z` is a global
minimizer of `enigmaI T τ H` iff its decrypted spin vector `flipSpin T z` is a global minimizer
of `H`. -/
theorem isGlobalMin_enigmaI_iff {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    (enigmaI T τ H).IsGlobalMin z ↔ H.IsGlobalMin (flipSpin T z) := by
  rw [IsingHamiltonian.isGlobalMin_iff_eval_eq_globalMinVal,
    IsingHamiltonian.isGlobalMin_iff_eval_eq_globalMinVal,
    isSpinVec_flipSpin_iff, eval_enigmaI, globalMinVal_enigmaI T hτ]
  have hne : τ ≠ 0 := ne_of_gt hτ
  exact ⟨fun ⟨hz, heq⟩ ↦ ⟨hz, mul_left_cancel₀ hne heq⟩,
    fun ⟨hz, heq⟩ ↦ ⟨hz, by rw [heq]⟩⟩

/-- Coefficient-only scaling (`offset` unchanged) also preserves ordering for `τ > 0`. -/
theorem enigmaIScaleCoeffs_eval_le_iff {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) (z₁ z₂ : Fin n → ℝ) :
    (enigmaIScaleCoeffs τ H).eval z₁ ≤ (enigmaIScaleCoeffs τ H).eval z₂ ↔
      H.eval z₁ ≤ H.eval z₂ := by
  rw [eval_enigmaIScaleCoeffs, eval_enigmaIScaleCoeffs]
  constructor
  · intro h
    have h' : τ * (H.eval z₁ - H.offset) ≤ τ * (H.eval z₂ - H.offset) := by linarith
    have h'' := (mul_le_mul_iff_right₀ hτ).1 h'
    linarith
  · intro h
    have h' : τ * (H.eval z₁ - H.offset) ≤ τ * (H.eval z₂ - H.offset) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hτ)
    linarith

/-- Coefficient-only scaling preserves global minimizers for `τ > 0`. -/
theorem isGlobalMin_enigmaIScaleCoeffs_iff {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    (enigmaIScaleCoeffs τ H).IsGlobalMin z ↔ H.IsGlobalMin z := by
  simp only [IsingHamiltonian.isGlobalMin_iff, enigmaIScaleCoeffs_eval_le_iff hτ]

/-! ### Spectral gap scaling under Enigma-I -/

/-- For `τ > 0`, Enigma-I preserves existence of an excited state. -/
theorem hasExcitedState_enigmaI_iff {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) :
    (enigmaI T τ H).HasExcitedState ↔ H.HasExcitedState := by
  simp only [IsingHamiltonian.hasExcitedState_iff, eval_enigmaI, globalMinVal_enigmaI T hτ,
    mul_lt_mul_iff_right₀ hτ]
  constructor
  · rintro ⟨z, hz, hlt⟩
    exact ⟨flipSpin T z, isSpinVec_flipSpin T hz, hlt⟩
  · rintro ⟨z, hz, hlt⟩
    exact ⟨flipSpin T z, isSpinVec_flipSpin T hz, by simpa [flipSpin_flipSpin] using hlt⟩

/-- For `τ > 0`, Enigma-I multiplies the spectral gap by `τ` (`main.tex:561-570`). -/
theorem spectralGap_enigmaI {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) :
    (enigmaI T τ H).spectralGap = τ * H.spectralGap := by
  by_cases hex : H.HasExcitedState
  · have hex' : (enigmaI T τ H).HasExcitedState := (hasExcitedState_enigmaI_iff T hτ H).2 hex
    rw [(enigmaI T τ H).spectralGap_eq_of_hasExcitedState hex',
      H.spectralGap_eq_of_hasExcitedState hex, globalMinVal_enigmaI T hτ]
    have hne : H.excitedEnergySet.Nonempty := (H.excitedEnergySet_nonempty_iff).2 hex
    have hne' : (enigmaI T τ H).excitedEnergySet.Nonempty :=
      ((enigmaI T τ H).excitedEnergySet_nonempty_iff).2 hex'
    have hmin_eq : (enigmaI T τ H).excitedEnergySet.min' hne' =
        τ * H.excitedEnergySet.min' hne := by
      apply le_antisymm
      · have hmem := (H.mem_excitedEnergySet_iff _).1 (Finset.min'_mem H.excitedEnergySet hne)
        obtain ⟨z, hz, hval⟩ := (H.mem_energySet_iff _).1 hmem.1
        have hmem' : τ * H.excitedEnergySet.min' hne ∈ (enigmaI T τ H).excitedEnergySet := by
          rw [(enigmaI T τ H).mem_excitedEnergySet_iff]
          refine ⟨((enigmaI T τ H).mem_energySet_iff _).2
            ⟨flipSpin T z, isSpinVec_flipSpin T hz, ?_⟩, ?_⟩
          · rw [eval_enigmaI, flipSpin_flipSpin, hval]
          · rw [globalMinVal_enigmaI T hτ]
            exact mul_lt_mul_of_pos_left hmem.2 hτ
        exact Finset.min'_le _ _ hmem'
      · have hmem' := ((enigmaI T τ H).mem_excitedEnergySet_iff _).1
          (Finset.min'_mem (enigmaI T τ H).excitedEnergySet hne')
        obtain ⟨z, hz, hval⟩ := ((enigmaI T τ H).mem_energySet_iff _).1 hmem'.1
        have hlt : H.globalMinVal < H.eval (flipSpin T z) := by
          have := hmem'.2
          rw [globalMinVal_enigmaI T hτ, ← hval, eval_enigmaI] at this
          exact (mul_lt_mul_iff_right₀ hτ).1 this
        have hmem : H.eval (flipSpin T z) ∈ H.excitedEnergySet := by
          rw [H.mem_excitedEnergySet_iff]
          exact ⟨(H.mem_energySet_iff _).2 ⟨flipSpin T z, isSpinVec_flipSpin T hz, rfl⟩, hlt⟩
        have hle := Finset.min'_le H.excitedEnergySet _ hmem
        calc
          τ * H.excitedEnergySet.min' hne ≤ τ * H.eval (flipSpin T z) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hτ)
          _ = (enigmaI T τ H).eval z := (eval_enigmaI T τ H z).symm
          _ = (enigmaI T τ H).excitedEnergySet.min' hne' := hval
    rw [hmin_eq]
    ring
  · have hex' : ¬ (enigmaI T τ H).HasExcitedState := by
      rwa [hasExcitedState_enigmaI_iff T hτ]
    rw [(enigmaI T τ H).spectralGap_eq_zero_of_not_hasExcitedState hex',
      H.spectralGap_eq_zero_of_not_hasExcitedState hex, mul_zero]

/-- Contraction (`0 < τ < 1`) strictly narrows a positive spectral gap (`main.tex:561`). -/
theorem spectralGap_enigmaI_lt_of_lt_one {n : ℕ} (T : Finset (Fin n)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {H : IsingHamiltonian n} (hex : H.HasExcitedState) :
    (enigmaI T τ H).spectralGap < H.spectralGap := by
  rw [spectralGap_enigmaI T hτ0]
  have hpos := H.spectralGap_pos hex
  nlinarith

/-- Stretching (`1 < τ`) strictly widens a positive spectral gap (`main.tex:562`). -/
theorem spectralGap_enigmaI_gt_of_one_lt {n : ℕ} (T : Finset (Fin n)) {τ : ℝ}
    (hτ1 : 1 < τ) {H : IsingHamiltonian n} (hex : H.HasExcitedState) :
    H.spectralGap < (enigmaI T τ H).spectralGap := by
  rw [spectralGap_enigmaI T (by linarith)]
  have hpos := H.spectralGap_pos hex
  nlinarith

/-- Unit scaling (`τ = 1`) leaves the spectral gap unchanged (`main.tex:563`). -/
theorem spectralGap_enigmaI_one {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n) :
    (enigmaI T 1 H).spectralGap = H.spectralGap := by
  rw [spectralGap_enigmaI T zero_lt_one, one_mul]

/-- With the default stretching factor `τ = 1 + |x|` (`eqn:e2_stretching`), Enigma-I never
decreases the spectral gap (`main.tex:564-570`). -/
theorem spectralGap_le_enigmaI_defaultScale {n : ℕ} (T : Finset (Fin n)) (x : ℝ)
    (H : IsingHamiltonian n) :
    H.spectralGap ≤ (enigmaI T (enigmaIDefaultScale x) H).spectralGap := by
  rw [spectralGap_enigmaI T (enigmaIDefaultScale_pos x)]
  have h1 := one_le_enigmaIDefaultScale x
  have hgap := H.spectralGap_nonneg
  nlinarith

/-! ### Problem graph, distribution decryption, security, and inherent limitation -/

/-- Spin flips leave the problem graph identically unchanged (`main.tex:635`, `681`). -/
theorem problemGraph_enigmaIFlip {n : ℕ} (T : Finset (Fin n)) (H : IsingHamiltonian n) :
    (enigmaIFlip T H).problemGraph = H.problemGraph := by
  ext i j
  simp only [IsingHamiltonian.problemGraph_adj_iff, enigmaIFlip]
  have hneg : ∀ a b : Fin n,
      ((if (a ∈ T ∧ b ∉ T) ∨ (a ∉ T ∧ b ∈ T) then -H.J a b else H.J a b) ≠ 0) ↔ H.J a b ≠ 0 := by
    intro a b
    split_ifs <;> simp
  rw [hneg i j, hneg j i]

/-- For `τ ≠ 0`, Enigma-I leaves the problem graph identically unchanged (`main.tex:635`, `681`). -/
theorem problemGraph_enigmaI {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : τ ≠ 0)
    (H : IsingHamiltonian n) :
    (enigmaI T τ H).problemGraph = H.problemGraph := by
  rw [← problemGraph_enigmaIFlip T H]
  ext i j
  simp only [IsingHamiltonian.problemGraph_adj_iff, enigmaI, enigmaIScale]
  simp [hτ]

/-- Decrypting a probability distribution by toggling `T` yields a probability distribution
(`sec:e1_decoding`, `main.tex:579`). -/
theorem isProbDist_decryptDist {n : ℕ} (T : Finset (Fin n)) {p : (Fin n → Bool) → ℝ}
    (hp : IsProbDist p) :
    IsProbDist (decryptDist T p) := by
  rw [isProbDist_iff] at hp ⊢
  refine ⟨fun b ↦ hp.1 (flipBool T b), ?_⟩
  calc
    ∑ b : Fin n → Bool, p (flipBool T b) = ∑ b : Fin n → Bool, p (flipBoolEquiv T b) := rfl
    _ = ∑ b : Fin n → Bool, p b := Equiv.sum_comp (flipBoolEquiv T) p
    _ = 1 := hp.2

/-- Decrypting the server's output distribution `p` gives the exact original expected energy
(scaled by `τ` on the encrypted Hamiltonian) (`sec:e1_decoding`). -/
theorem expectedEnergy_enigmaI_eq_mul_decryptDist {n : ℕ} (T : Finset (Fin n)) (τ : ℝ)
    (H : IsingHamiltonian n) (p : (Fin n → Bool) → ℝ) :
    expectedEnergy (enigmaI T τ H) p = τ * expectedEnergy H (decryptDist T p) := by
  rw [expectedEnergy_eq, expectedEnergy_eq, Finset.mul_sum]
  calc
    ∑ b : Fin n → Bool, p b * (enigmaI T τ H).eval (spinOfBool b)
        = ∑ b : Fin n → Bool, τ * (p b * H.eval (spinOfBool (flipBoolEquiv T b))) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [eval_enigmaI, ← spinOfBool_flipBool]
          change p b * (τ * H.eval (spinOfBool (flipBoolEquiv T b))) =
            τ * (p b * H.eval (spinOfBool (flipBoolEquiv T b)))
          ring
    _ = ∑ b : Fin n → Bool, τ * (p (flipBoolEquiv T b) * H.eval (spinOfBool b)) := by
          refine Fintype.sum_equiv (flipBoolEquiv T) _ _ fun b ↦ ?_
          have heb : flipBoolEquiv T (flipBoolEquiv T b) = b := flipBool_flipBool T b
          simp [heb]
    _ = ∑ b : Fin n → Bool, τ * (decryptDist T p b * H.eval (spinOfBool b)) := rfl

/-- For `τ > 0`, the Approximation Ratio of an output distribution `p` on `enigmaI T τ H` equals
the Approximation Ratio of the decrypted distribution `decryptDist T p` on `H`. -/
theorem approxRatio_enigmaI {n : ℕ} (T : Finset (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (H : IsingHamiltonian n) (p : (Fin n → Bool) → ℝ) :
    approxRatio (enigmaI T τ H) p = approxRatio H (decryptDist T p) := by
  rw [approxRatio_eq, approxRatio_eq, expectedEnergy_enigmaI_eq_mul_decryptDist,
    globalMinVal_enigmaI T hτ]
  exact mul_div_mul_left _ _ (ne_of_gt hτ)

/-- Number of Enigma-I target subsets `T ⊆ Fin n` of fixed cardinality `k` is `C(n, k)`
(`main.tex:603`). -/
theorem card_targetSubsets_of_card (n k : ℕ) :
    #((Finset.univ : Finset (Fin n)).powersetCard k) = Nat.choose n k := by
  simp

/-- Total Enigma-I target-subset keyspace size is `2^n`, matching `∑ k, C(n, k) = 2^n`
(`eqn:e1_attack_complexity`, `main.tex:604-609`). -/
theorem card_targetSubsets (n : ℕ) :
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
      ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n := by
  exact ⟨by simp, Nat.sum_range_choose n⟩

/-- Zero linear coefficients remain identically zero under Enigma-I (`main.tex:625`):
knowing `(enigmaI T τ H).h` leaks no information about `T` when `H.h = 0`. -/
theorem enigmaI_linear_zero_eq_zero {n : ℕ} (T : Finset (Fin n)) (τ : ℝ)
    {H : IsingHamiltonian n} (hh : H.h = 0) :
    (enigmaI T τ H).h = 0 := by
  funext i
  have hi : H.h i = 0 := congr_fun hh i
  by_cases hmem : i ∈ T <;> simp [enigmaI, enigmaIScale, enigmaIFlip, hmem, hi]

/-- **Formalization note on `main.tex:614-616`** (Enigma-I stretching precision count):
dividing the interval `[1, 4]` (length `4 - 1 = 3`) into precision steps `α > 0` yields
`3 / α` combinations (giving `300` at `α = 1% = 1/100`), whereas the printed formula
`1 / (3 * α)` yields `100 / 3 ≠ 300` at `α = 1/100` and differs from `(4 - 1) / α` for all
`α > 0`. -/
theorem enigmaI_precision_formula_discrepancy :
    ((4 - 1 : ℝ) / (1 / 100 : ℝ) = 300) ∧
    (1 / (3 * (1 / 100 : ℝ)) ≠ 300) ∧
    (∀ α : ℝ, 0 < α → 1 / (3 * α) ≠ (4 - 1 : ℝ) / α) := by
  refine ⟨by norm_num, by norm_num, fun α hα h ↦ ?_⟩
  have hne : α ≠ 0 := ne_of_gt hα
  have hne3 : (3 * α : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hne
  have h1 : (1 / (3 * α)) * (3 * α) = 1 := div_mul_cancel₀ 1 hne3
  have h2 : ((4 - 1 : ℝ) / α) * (3 * α) = 9 := by
    calc
      ((4 - 1 : ℝ) / α) * (3 * α) = (3 / α) * α * 3 := by ring
      _ = 3 * 3 := by rw [div_mul_cancel₀ 3 hne]
      _ = 9 := by norm_num
  have hmul : (1 / (3 * α)) * (3 * α) = ((4 - 1 : ℝ) / α) * (3 * α) := congrArg (· * (3 * α)) h
  linarith

end Papers.arxiv_2311_13546
