module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagnik Chatterjee, Vyacheslav Kungurtsev,
   "Quantum Solutions to the Privacy vs. Utility Tradeoff", arXiv:2307.03118,
   https://arxiv.org/abs/2307.03118. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum States, Unitary Distinguishability Preservation, and Walsh--Hadamard Operators

Core definitions and unitary-invariance results for `arXiv:2307.03118`
(*Quantum Solutions to the Privacy vs. Utility Tradeoff* by Sagnik Chatterjee and
Vyacheslav Kungurtsev), corresponding to Section 2
(`main.tex:296-307`) and the opening unitary-preservation equation
of Section 3 (`main.tex:308-324`).

All $n$-qubit states are modeled on the canonical `PaperLib` computational-basis Hilbert space
`InformationTheory.Coding.QubitHilbert (Fin n)` (`EuclideanSpace ℂ (Fin n → ZMod 2)`), of complex
dimension $2^n$.

## Main definitions

* `Papers.arxiv_2307_03118.QubitState`: the $n$-qubit complex Hilbert space $\mathbb{C}^{2^n}$.
* `Papers.arxiv_2307_03118.IsQuantumState`: unit-norm predicate `‖ψ‖ = 1` on $n$-qubit vectors.
* `Papers.arxiv_2307_03118.ket`: computational basis state $\ket{x}$ for $x \in \mathbb{F}_2^n$.
* `Papers.arxiv_2307_03118.plusState`: uniform superposition $\ket{+}^{\otimes n}$.
* `Papers.arxiv_2307_03118.diagUnitary`: diagonal unitary operator on `QubitState n` from
  unit-modulus phases.
* `Papers.arxiv_2307_03118.phaseOracle`: binary phase-kickback unitary
  $O_r : \ket{y} \mapsto (-1)^{r(y)} \ket{y}$.
* `Papers.arxiv_2307_03118.phaseState`: binary phase state ensemble
  $\ket{\psi}_r = 2^{-n/2} \sum_{y \in \mathbb{F}_2^n} (-1)^{r(y)} \ket{y}$.
* `Papers.arxiv_2307_03118.hadamardOp`: the $n$-qubit Walsh--Hadamard unitary $H^{\otimes n}$.
* `Papers.arxiv_2307_03118.pureFidelity`, `Papers.arxiv_2307_03118.pureTraceDistance`,
  `Papers.arxiv_2307_03118.swapTestProb`,
  `Papers.arxiv_2307_03118.IsUnitarilyInvariantDistinguishability`: quantum distinguishability
  measures and unitary invariance.

## Main results

* `Papers.arxiv_2307_03118.isQuantumState_phaseState`: every phase state $\ket{\psi}_r$ is a
  unit vector in $\mathbb{C}^{2^n}$.
* `Papers.arxiv_2307_03118.unitary_inner_eq`,
  `Papers.arxiv_2307_03118.pureFidelity_unitary`,
  `Papers.arxiv_2307_03118.pureTraceDistance_unitary`,
  `Papers.arxiv_2307_03118.unitary_preserves_distinguishability`: unitary encryption preserves
  inner products, pure-state fidelity, pure-state trace distance, Euclidean distance, SWAP-test
  acceptance probability, and all unitarily invariant distinguishability measures.
* `Papers.arxiv_2307_03118.hadamardOp_involutive`: $H^{\otimes n} H^{\otimes n} = I$.
-/

public section

noncomputable section

open Complex Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2307_03118

/-! ### 1. Multi-qubit Hilbert space, computational basis, and phase states -/

/-- The $n$-qubit complex Hilbert space $\mathbb{C}^{2^n} = \ell^2(\mathbb{F}_2^n, \mathbb{C})$,
reusing `InformationTheory.Coding.QubitHilbert`. -/
abbrev QubitState (n : ℕ) := InformationTheory.Coding.QubitHilbert (Fin n)

/-- Predicate asserting that an $n$-qubit vector is a valid normalized quantum state (`‖ψ‖ = 1`).
Corresponds to Section 2 (`main.tex:297`). -/
def IsQuantumState {n : ℕ} (ψ : QubitState n) : Prop := ‖ψ‖ = 1

/-- Characterization of `IsQuantumState` in terms of unit norm. -/
theorem isQuantumState_iff {n : ℕ} (ψ : QubitState n) : IsQuantumState ψ ↔ ‖ψ‖ = 1 :=
  Iff.rfl

/-- Every unitary operator maps normalized quantum states to normalized quantum states. -/
theorem isQuantumState_map_unitary {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    {ψ : QubitState n} (hψ : IsQuantumState ψ) :
    IsQuantumState (U ψ) := by
  rw [isQuantumState_iff, U.norm_map]
  exact hψ

/-- Computational basis state $\ket{x} \in \mathbb{C}^{2^n}$ indexed by $x \in \mathbb{F}_2^n$. -/
def ket {n : ℕ} (x : Fin n → ZMod 2) : QubitState n :=
  EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ x

@[simp]
theorem ket_apply {n : ℕ} (x y : Fin n → ZMod 2) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  classical
  simp only [ket, EuclideanSpace.basisFun_apply]
  by_cases h : y = x
  · subst h; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, h]

/-- Every computational basis state $\ket{x}$ has unit norm. -/
@[simp]
theorem norm_ket {n : ℕ} (x : Fin n → ZMod 2) : ‖ket x‖ = 1 := by
  simp [ket]

/-- Every computational basis state $\ket{x}$ is a valid quantum state. -/
theorem isQuantumState_ket {n : ℕ} (x : Fin n → ZMod 2) : IsQuantumState (ket x) :=
  norm_ket x

/-- Computational basis states are orthonormal: $\langle x \mid y \rangle = \delta_{x, y}$. -/
@[simp]
theorem inner_ket_ket {n : ℕ} (x y : Fin n → ZMod 2) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  classical
  simpa [ket] using orthonormal_iff_ite.mp
    (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ).orthonormal x y

/-- Algebraic bridge identifying $( \sqrt{2^n} )^{-1}$ with the real power $2^{-n/2}$ written
in `main.tex:299`. -/
theorem inv_sqrt_two_pow_eq_rpow (n : ℕ) :
    (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul h2.le,
    ← Real.rpow_neg h2.le]
  congr 1
  ring

private lemma card_fin_fun_zmod2 (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

private lemma inv_sqrt_two_pow_sq (n : ℕ) :
    ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private lemma inv_sqrt_two_pow_mul_self_complex (n : ℕ) :
    (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq, inv_sqrt_two_pow_sq, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_ofNat]

/-- The $n$-qubit uniform superposition state
$\ket{+}^{\otimes n} = 2^{-n/2} \sum_{y \in \mathbb{F}_2^n} \ket{y}$. -/
def plusState (n : ℕ) : QubitState n :=
  WithLp.toLp 2 fun _ : Fin n → ZMod 2 ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)

@[simp]
theorem plusState_apply (n : ℕ) (y : Fin n → ZMod 2) :
    (plusState n).ofLp y = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by rfl

/-- Expansion of $\ket{+}^{\otimes n}$ in the computational basis with coefficient $2^{-n/2}$. -/
theorem plusState_eq_sum (n : ℕ) :
    plusState n = ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) • ∑ y : Fin n → ZMod 2, ket y := by
  ext y
  rw [plusState_apply, ← inv_sqrt_two_pow_eq_rpow]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]

/-- The uniform superposition state $\ket{+}^{\otimes n}$ has unit norm. -/
@[simp]
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [plusState, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_sqrt_two_pow_sq, Finset.sum_const, Finset.card_univ, card_fin_fun_zmod2, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (plusState n)]

/-- The uniform superposition state $\ket{+}^{\otimes n}$ is a valid quantum state. -/
theorem isQuantumState_plusState (n : ℕ) : IsQuantumState (plusState n) :=
  norm_plusState n

/-! ### 2. Diagonal unitaries and binary phase-kickback states -/

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

private lemma mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one hz]

/-- Construct a diagonal unitary operator on `QubitState n` from a family of unit-modulus phases
`d : (Fin n → ZMod 2) → ℂ` satisfying `∀ y, ‖d y‖ = 1`. -/
def diagUnitary {n : ℕ} (d : (Fin n → ZMod 2) → ℂ) (hd : ∀ y, ‖d y‖ = 1) :
    QubitState n ≃ₗᵢ[ℂ] QubitState n where
  toFun ψ := WithLp.toLp 2 fun y ↦ d y * ψ.ofLp y
  invFun ψ := WithLp.toLp 2 fun y ↦ star (d y) * ψ.ofLp y
  left_inv ψ := by
    ext y
    simp only [← mul_assoc, star_mul_self_of_norm_eq_one (hd y), one_mul]
  right_inv ψ := by
    ext y
    simp only [← mul_assoc, mul_star_self_of_norm_eq_one (hd y), one_mul]
  map_add' ψ φ := by
    ext y
    simp only [PiLp.add_apply, mul_add]
  map_smul' c ψ := by
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    change ‖WithLp.toLp 2 fun y ↦ d y * ψ.ofLp y‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun y ↦ d y * ψ.ofLp y)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [norm_mul, hd y, one_mul]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun y ↦ d y * ψ.ofLp y), norm_nonneg ψ]

@[simp]
theorem diagUnitary_apply {n : ℕ} (d : (Fin n → ZMod 2) → ℂ) (hd : ∀ y, ‖d y‖ = 1)
    (ψ : QubitState n) (y : Fin n → ZMod 2) :
    (diagUnitary d hd ψ).ofLp y = d y * ψ.ofLp y := by rfl

@[simp]
theorem diagUnitary_symm_apply {n : ℕ} (d : (Fin n → ZMod 2) → ℂ) (hd : ∀ y, ‖d y‖ = 1)
    (ψ : QubitState n) (y : Fin n → ZMod 2) :
    ((diagUnitary d hd).symm ψ).ofLp y = star (d y) * ψ.ofLp y := by rfl

/-- Any two diagonal unitaries on `QubitState n` commute pointwise. -/
theorem diagUnitary_comm {n : ℕ} (d₁ d₂ : (Fin n → ZMod 2) → ℂ)
    (hd₁ : ∀ y, ‖d₁ y‖ = 1) (hd₂ : ∀ y, ‖d₂ y‖ = 1) (ψ : QubitState n) :
    diagUnitary d₁ hd₁ (diagUnitary d₂ hd₂ ψ) = diagUnitary d₂ hd₂ (diagUnitary d₁ hd₁ ψ) := by
  ext y
  simp only [diagUnitary_apply]
  ring

private lemma norm_neg_one_pow (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-- Binary phase-kickback unitary oracle $O_r : \ket{y} \mapsto (-1)^{r(y)} \ket{y}$ associated
with a Boolean function $r : \mathbb{F}_2^n \to \mathbb{F}_2$. Corresponds to the phase-kickback
step in `main.tex:299`, `main.tex:337`, and `main.tex:349`. -/
def phaseOracle {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  diagUnitary (fun y ↦ (-1 : ℂ) ^ (r y).val) (fun y ↦ norm_neg_one_pow (r y).val)

@[simp]
theorem phaseOracle_apply {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) (ψ : QubitState n)
    (y : Fin n → ZMod 2) :
    (phaseOracle r ψ).ofLp y = (-1 : ℂ) ^ (r y).val * ψ.ofLp y := by rfl

/-- Action of `phaseOracle r` on computational basis states:
$O_r \ket{y} = (-1)^{r(y)} \ket{y}$. -/
@[simp]
theorem phaseOracle_ket {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    phaseOracle r (ket y) = ((-1 : ℂ) ^ (r y).val) • ket y := by
  ext z
  simp only [phaseOracle_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : z = y
  · subst h; simp
  · simp [h]

/-- Every binary phase oracle is an involution: $O_r (O_r \psi) = \psi$. -/
@[simp]
theorem phaseOracle_involutive {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) (ψ : QubitState n) :
    phaseOracle r (phaseOracle r ψ) = ψ := by
  ext y
  simp only [phaseOracle_apply, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- Any two binary phase oracles commute. -/
theorem phaseOracle_comm {n : ℕ} (r s : (Fin n → ZMod 2) → ZMod 2) (ψ : QubitState n) :
    phaseOracle r (phaseOracle s ψ) = phaseOracle s (phaseOracle r ψ) :=
  diagUnitary_comm _ _ _ _ ψ

/-- Binary phase state $\ket{\psi}_r = 2^{-n/2} \sum_{y \in \mathbb{F}_2^n} (-1)^{r(y)} \ket{y}$
from Section 2 (`main.tex:298-300`). -/
def phaseState {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) : QubitState n :=
  phaseOracle r (plusState n)

/-- Representation of `phaseState r` as the phase oracle $O_r$ applied to $\ket{+}^{\otimes n}$. -/
theorem phaseState_eq_phaseOracle_plusState {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) :
    phaseState r = phaseOracle r (plusState n) := by rfl

@[simp]
theorem phaseState_apply {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    (phaseState r).ofLp y =
      (-1 : ℂ) ^ (r y).val * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by rfl

/-- Explicit basis expansion of `phaseState r` matching `main.tex:299`:
$\ket{\psi}_r = 2^{-n/2} \sum_{y \in \mathbb{F}_2^n} (-1)^{r(y)} \ket{y}$. -/
theorem phaseState_eq_sum {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) :
    phaseState r =
      ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) •
        ∑ y : Fin n → ZMod 2, ((-1 : ℂ) ^ (r y).val) • ket y := by
  ext y
  rw [phaseState_apply, ← inv_sqrt_two_pow_eq_rpow]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The binary phase state for the zero function is $\ket{+}^{\otimes n}$. -/
@[simp]
theorem phaseState_zero (n : ℕ) : phaseState (0 : (Fin n → ZMod 2) → ZMod 2) = plusState n := by
  ext y
  simp [phaseState_apply, plusState_apply]

/-- Every binary phase state $\ket{\psi}_r$ has unit norm. -/
@[simp]
theorem norm_phaseState {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) : ‖phaseState r‖ = 1 := by
  rw [phaseState, LinearIsometryEquiv.norm_map, norm_plusState]

/-- Every binary phase state $\ket{\psi}_r$ is a valid $n$-qubit quantum state. -/
theorem isQuantumState_phaseState {n : ℕ} (r : (Fin n → ZMod 2) → ZMod 2) :
    IsQuantumState (phaseState r) :=
  norm_phaseState r

/-! ### 3. Unitary preservation of quantum distinguishability measures -/

section Distinguishability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pure-state quantum fidelity $F(\psi, \phi) = |\langle \psi \mid \phi \rangle|^2$. -/
def pureFidelity (ψ φ : E) : ℝ := ‖⟪ψ, φ⟫_ℂ‖ ^ 2

/-- Formula expressing `pureFidelity` in terms of the squared modulus of the inner product. -/
theorem pureFidelity_eq_norm_inner_sq (ψ φ : E) : pureFidelity ψ φ = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by rfl

/-- Pure-state fidelity of two states agrees whenever their inner products agree. -/
theorem pureFidelity_eq_of_inner_eq {ψ₁ φ₁ ψ₂ φ₂ : E} (h : ⟪ψ₁, φ₁⟫_ℂ = ⟪ψ₂, φ₂⟫_ℂ) :
    pureFidelity ψ₁ φ₁ = pureFidelity ψ₂ φ₂ := by
  simp only [pureFidelity, h]

/-- Pure-state trace distance $T(\psi, \phi) = \sqrt{1 - |\langle \psi \mid \phi \rangle|^2}$.
For unit states $\psi, \phi$, this equals $\frac{1}{2} \|\ket{\psi}\bra{\psi} -
  \ket{\phi}\bra{\phi}\|_1$. -/
def pureTraceDistance (ψ φ : E) : ℝ := Real.sqrt (1 - pureFidelity ψ φ)

/-- Formula expressing `pureTraceDistance` from `pureFidelity`. -/
theorem pureTraceDistance_eq_sqrt (ψ φ : E) :
    pureTraceDistance ψ φ = Real.sqrt (1 - pureFidelity ψ φ) := by rfl

/-- Acceptance probability $\frac{1 + |\langle \psi \mid \phi \rangle|^2}{2}$ of the quantum
SWAP test on pure states $(\psi, \phi)$. -/
def swapTestProb (ψ φ : E) : ℝ := (1 + pureFidelity ψ φ) / 2

/-- Formula expressing `swapTestProb` from `pureFidelity`. -/
theorem swapTestProb_eq (ψ φ : E) : swapTestProb ψ φ = (1 + pureFidelity ψ φ) / 2 := by rfl

/-- SWAP-test acceptance probability of a unit state with itself equals $1$. -/
theorem swapTestProb_self {ψ : E} (hψ : ‖ψ‖ = 1) : swapTestProb ψ ψ = 1 := by
  rw [swapTestProb_eq, pureFidelity, inner_self_eq_norm_sq_to_K, hψ]
  norm_num

/-- A discrimination / distinguishability function $\mathbb{D} : E \times E \to \alpha$ is
unitarily invariant if $\mathbb{D}(U\psi, U\phi) = \mathbb{D}(\psi, \phi)$ for every unitary
operator $U : E \simeq_{\ell i} E$. Corresponds to Section 3 (`main.tex:317-321`). -/
def IsUnitarilyInvariantDistinguishability {α : Type*} (D : E → E → α) : Prop :=
  ∀ (U : E ≃ₗᵢ[ℂ] E) (ψ φ : E), D (U ψ) (U φ) = D ψ φ

/-- Unitary operators preserve the complex Hilbert inner product
$\langle U \psi \mid U \phi \rangle = \langle \psi \mid \phi \rangle$ (`main.tex:319`). -/
theorem unitary_inner_eq (U : E ≃ₗᵢ[ℂ] E) (ψ φ : E) :
    ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  U.inner_map_map ψ φ

/-- Pure-state fidelity is nonnegative. -/
theorem pureFidelity_nonneg (ψ φ : E) : 0 ≤ pureFidelity ψ φ :=
  sq_nonneg _

/-- By Cauchy--Schwarz, pure-state fidelity on unit states lies in $[0, 1]$. -/
theorem pureFidelity_le_one {ψ φ : E} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    pureFidelity ψ φ ≤ 1 := by
  have hcs : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪ψ, φ⟫_ℂ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have hnn : 0 ≤ ‖⟪ψ, φ⟫_ℂ‖ := norm_nonneg _
  dsimp [pureFidelity]
  nlinarith

/-- Pure-state fidelity is invariant under every unitary operator (`main.tex:318-320`). -/
@[simp]
theorem pureFidelity_unitary (U : E ≃ₗᵢ[ℂ] E) (ψ φ : E) :
    pureFidelity (U ψ) (U φ) = pureFidelity ψ φ := by
  simp only [pureFidelity, unitary_inner_eq]

/-- Pure-state fidelity of a unit state with itself equals $1$. -/
@[simp]
theorem pureFidelity_self {ψ : E} (hψ : ‖ψ‖ = 1) : pureFidelity ψ ψ = 1 := by
  rw [pureFidelity, inner_self_eq_norm_sq_to_K, hψ]
  norm_num

/-- Pure-state trace distance lies in $[0, 1]$ for all vectors. -/
theorem pureTraceDistance_bounds (ψ φ : E) :
    0 ≤ pureTraceDistance ψ φ ∧ pureTraceDistance ψ φ ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [pureTraceDistance, Real.sqrt_le_one]
  linarith [pureFidelity_nonneg ψ φ]

/-- Squared pure-state trace distance identity $T(\psi, \phi)^2 = 1 - F(\psi, \phi)$ on unit
states (guarding `Real.sqrt` nonnegativity via Cauchy--Schwarz). -/
theorem pureTraceDistance_sq {ψ φ : E} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    pureTraceDistance ψ φ ^ 2 = 1 - pureFidelity ψ φ := by
  rw [pureTraceDistance, Real.sq_sqrt]
  linarith [pureFidelity_le_one hψ hφ]

/-- Pure-state trace distance is invariant under every unitary operator (`main.tex:321`). -/
@[simp]
theorem pureTraceDistance_unitary (U : E ≃ₗᵢ[ℂ] E) (ψ φ : E) :
    pureTraceDistance (U ψ) (U φ) = pureTraceDistance ψ φ := by
  simp only [pureTraceDistance, pureFidelity_unitary]

/-- SWAP-test acceptance probability is invariant under every unitary operator. -/
@[simp]
theorem swapTestProb_unitary (U : E ≃ₗᵢ[ℂ] E) (ψ φ : E) :
    swapTestProb (U ψ) (U φ) = swapTestProb ψ φ := by
  simp only [swapTestProb, pureFidelity_unitary]

/-- Norm distance $\|U\psi - U\phi\| = \|\psi - \phi\|$ is preserved by every unitary operator. -/
@[simp]
theorem norm_sub_unitary (U : E ≃ₗᵢ[ℂ] E) (ψ φ : E) :
    ‖U ψ - U φ‖ = ‖ψ - φ‖ := by
  rw [← map_sub, U.norm_map]

/-- Pure-state fidelity is a unitarily invariant distinguishability measure. -/
theorem isUnitarilyInvariant_pureFidelity :
    IsUnitarilyInvariantDistinguishability (pureFidelity (E := E)) :=
  pureFidelity_unitary

/-- Pure-state trace distance is a unitarily invariant distinguishability measure. -/
theorem isUnitarilyInvariant_pureTraceDistance :
    IsUnitarilyInvariantDistinguishability (pureTraceDistance (E := E)) :=
  pureTraceDistance_unitary

/-- The Hilbert inner product is unitarily invariant (`main.tex:319`). -/
theorem isUnitarilyInvariant_inner :
    IsUnitarilyInvariantDistinguishability (fun ψ φ : E ↦ ⟪ψ, φ⟫_ℂ) :=
  unitary_inner_eq

/-- SWAP-test acceptance probability is unitarily invariant. -/
theorem isUnitarilyInvariant_swapTestProb :
    IsUnitarilyInvariantDistinguishability (swapTestProb (E := E)) :=
  swapTestProb_unitary

/-- Norm distance is unitarily invariant. -/
theorem isUnitarilyInvariant_norm_sub :
    IsUnitarilyInvariantDistinguishability (fun ψ φ : E ↦ ‖ψ - φ‖) :=
  norm_sub_unitary

/-- General unitary preservation principle (`main.tex:317-321`): any unitarily invariant
distinguishability measure satisfies $\mathbb{D}(U \psi, U \phi) = \mathbb{D}(\psi, \phi)$. -/
theorem unitary_preserves_distinguishability {α : Type*} {D : E → E → α}
    (hD : IsUnitarilyInvariantDistinguishability D) (U : E ≃ₗᵢ[ℂ] E) (ψ φ : E) :
    D (U ψ) (U φ) = D ψ φ :=
  hD U ψ φ

end Distinguishability

/-- Pure-state fidelity of computational basis states: $F(\ket{x}, \ket{y}) = \delta_{x, y}$. -/
@[simp]
theorem pureFidelity_ket_ket {n : ℕ} (x y : Fin n → ZMod 2) :
    pureFidelity (ket x) (ket y) = if x = y then 1 else 0 := by
  rw [pureFidelity_eq_norm_inner_sq, inner_ket_ket]
  by_cases h : x = y <;> simp [h]

/-- SWAP-test acceptance probability on computational basis states: `1` if `x = y` and `1 / 2`
if `x ≠ y`. -/
@[simp]
theorem swapTestProb_ket_ket {n : ℕ} (x y : Fin n → ZMod 2) :
    swapTestProb (ket x) (ket y) = if x = y then 1 else 1 / 2 := by
  rw [swapTestProb_eq, pureFidelity_ket_ket]
  by_cases h : x = y <;> simp [h]

/-! ### 4. The $n$-qubit Walsh--Hadamard unitary $H^{\otimes n}$ -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [hv1]
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h2]

/-- Binary character orthogonality on $\mathbb{F}_2^n$:
$\sum_{y \in \mathbb{F}_2^n} (-1)^{y \cdot w} = 2^n$ if $w = 0$ and $0$ otherwise. -/
theorem sum_neg_one_pow_dot {n : ℕ} (w : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) =
      if w = 0 then ((2 : ℂ) ^ n) else 0 := by
  classical
  by_cases hw : w = 0
  · subst hw
    simp [Finset.sum_const, Finset.card_univ]
  · simp only [hw, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    have hi₀1 : w i₀ = 1 := (zmod2_eq_zero_or_one (w i₀)).resolve_left hi₀
    let flip : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun y ↦ Function.update y i₀ (y i₀ + 1)
        invFun := fun y ↦ Function.update y i₀ (y i₀ + 1)
        left_inv := fun y ↦ by
          ext j
          by_cases hj : j = i₀
          · subst hj
            have hadd : y j + 1 + 1 = y j := (by decide : ∀ a : ZMod 2, a + 1 + 1 = a) (y j)
            simp [hadd]
          · simp [hj]
        right_inv := fun y ↦ by
          ext j
          by_cases hj : j = i₀
          · subst hj
            have hadd : y j + 1 + 1 = y j := (by decide : ∀ a : ZMod 2, a + 1 + 1 = a) (y j)
            simp [hadd]
          · simp [hj] }
    have hneg : ∀ y : Fin n → ZMod 2,
        (-1 : ℂ) ^ (∑ i : Fin n, (flip y) i * w i).val =
          -((-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) := fun y ↦ by
      have hsum : (∑ i : Fin n, (flip y) i * w i) = (∑ i : Fin n, y i * w i) + 1 := by
        have hdiff : ∀ i : Fin n, (flip y) i * w i =
            y i * w i + if i = i₀ then 1 else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp [flip, hi₀1]
          · simp [flip, hi]
        simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum, neg_one_pow_zmod2_add, ZMod.val_one, pow_one, mul_neg_one]
    have hreidx :
        (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) =
          ∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, (flip y) i * w i).val :=
      (Equiv.sum_comp flip fun y ↦ (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val).symm
    have hself :
        (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) =
          -(∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) := by
      calc (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val)
          = ∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, (flip y) i * w i).val := hreidx
        _ = ∑ y : Fin n → ZMod 2, -((-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) :=
            Finset.sum_congr rfl fun y _ ↦ hneg y
        _ = -(∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) :=
            Finset.sum_neg_distrib _
    have h2S :
        (2 : ℂ) * (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * w i).val) = 0 := by
      linear_combination hself
    exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

private def hadamardFun (n : ℕ) (ψ : QubitState n) : QubitState n :=
  WithLp.toLp 2 fun y ↦
    (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
      ∑ z : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * z i).val * ψ.ofLp z

private lemma hadamardFun_involutive (n : ℕ) (ψ : QubitState n) :
    hadamardFun n (hadamardFun n ψ) = ψ := by
  classical
  ext x
  simp only [hadamardFun, PiLp.toLp_apply]
  have h1 :
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
          ∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, x i * y i).val *
            ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
              ∑ z : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * z i).val * ψ.ofLp z) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) *
          ∑ z : Fin n → ZMod 2,
            (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * (x i + z i)).val) *
              ψ.ofLp z := by
    rw [← inv_sqrt_two_pow_mul_self_complex, mul_assoc]
    congr 1
    calc ∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, x i * y i).val *
            ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
              ∑ z : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * z i).val * ψ.ofLp z)
        = ∑ y : Fin n → ZMod 2, (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            ∑ z : Fin n → ZMod 2,
              (-1 : ℂ) ^ (∑ i : Fin n, y i * (x i + z i)).val * ψ.ofLp z := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← mul_assoc, ← neg_one_pow_zmod2_add]
          congr 3
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            ∑ z : Fin n → ZMod 2,
              (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * (x i + z i)).val) *
                ψ.ofLp z := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
  rw [h1]
  have horth : ∀ z : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * (x i + z i)).val) =
        if z = x then (2 : ℂ) ^ n else 0 := fun z ↦ by
    have hxz : (x + z = 0) ↔ z = x := by
      constructor
      · intro h
        ext i
        have hi : x i + z i = 0 := congrFun h i
        rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
          simp_all
      · rintro rfl
        ext i
        change z i + z i = 0
        exact (by decide : ∀ a : ZMod 2, a + a = 0) (z i)
    simpa [Pi.add_apply, hxz] using sum_neg_one_pow_dot (x + z)
  simp only [horth, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← mul_assoc]
  have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hinv : (((2 : ℝ) ^ n)⁻¹ : ℂ) * (2 : ℂ) ^ n = 1 := by
    push_cast
    exact inv_mul_cancel₀ h2pow
  rw [hinv, one_mul]

private lemma inner_hadamardFun_left (n : ℕ) (ψ φ : QubitState n) :
    ⟪hadamardFun n ψ, φ⟫_ℂ = ⟪ψ, hadamardFun n φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, hadamardFun,
    map_mul, map_sum, Complex.conj_ofReal, map_pow, map_neg, map_one]
  calc ∑ y : Fin n → ZMod 2,
          φ.ofLp y * ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            ∑ z : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * z i).val *
              starRingEnd ℂ (ψ.ofLp z))
      = ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            (-1 : ℂ) ^ (∑ i : Fin n, y i * z i).val * φ.ofLp y) *
            starRingEnd ℂ (ψ.ofLp z) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by ring
    _ = ∑ z : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            (-1 : ℂ) ^ (∑ i : Fin n, z i * y i).val * φ.ofLp y) *
            starRingEnd ℂ (ψ.ofLp z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hdot : (∑ i : Fin n, y i * z i) = ∑ i : Fin n, z i * y i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (z i)
        rw [hdot]
    _ = ∑ z : Fin n → ZMod 2,
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            ∑ y : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, z i * y i).val * φ.ofLp y) *
            starRingEnd ℂ (ψ.ofLp z) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ by ring

private lemma norm_hadamardFun (n : ℕ) (ψ : QubitState n) : ‖hadamardFun n ψ‖ = ‖ψ‖ := by
  have hinner : ⟪hadamardFun n ψ, hadamardFun n ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [inner_hadamardFun_left, hadamardFun_involutive]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖hadamardFun n ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    exact_mod_cast hinner
  nlinarith [norm_nonneg (hadamardFun n ψ), norm_nonneg ψ]

/-- The $n$-qubit Walsh--Hadamard unitary operator $H^{\otimes n}$ on `QubitState n`. -/
def hadamardOp (n : ℕ) : QubitState n ≃ₗᵢ[ℂ] QubitState n where
  toFun := hadamardFun n
  invFun := hadamardFun n
  left_inv := hadamardFun_involutive n
  right_inv := hadamardFun_involutive n
  map_add' ψ φ := by
    ext y
    simp only [hadamardFun, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext y
    simp only [hadamardFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  norm_map' := norm_hadamardFun n

@[simp]
theorem hadamardOp_apply (n : ℕ) (ψ : QubitState n) (y : Fin n → ZMod 2) :
    (hadamardOp n ψ).ofLp y =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        ∑ z : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin n, y i * z i).val * ψ.ofLp z := by rfl

/-- The $n$-qubit Walsh--Hadamard operator is an involution: $H^{\otimes n} H^{\otimes n} = I$. -/
@[simp]
theorem hadamardOp_involutive (n : ℕ) (ψ : QubitState n) :
    hadamardOp n (hadamardOp n ψ) = ψ :=
  hadamardFun_involutive n ψ

/-- The $n$-qubit Walsh--Hadamard operator maps $\ket{0}$ to $\ket{+}^{\otimes n}$. -/
@[simp]
theorem hadamardOp_ket_zero (n : ℕ) : hadamardOp n (ket (0 : Fin n → ZMod 2)) = plusState n := by
  ext y
  simp [hadamardOp_apply, ket_apply, plusState_apply]

end Papers.arxiv_2307_03118
