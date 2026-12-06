module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Edwards, "Quantum Honest Byzantine
   Agreement as a Distributed Quantum Algorithm", arXiv:2301.02944,
   https://arxiv.org/abs/2301.02944. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_02944.Gates

/-!
# Associative Measuring Neurons, Parameterized Oracles, Z-Score Repetitions, and Normalization

This module formalizes Section 3 (*Methods: Associative Measuring Neurons*) of
`arXiv:2301.02944` (*Quantum Honest Byzantine Agreement as a Distributed Quantum Algorithm*,
Marcus Edwards, `main.tex:82-194`), using `CslibFrontier`'s canonical `Cslib.Quantum.Qubits`,
`Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`, and
`Cslib.Quantum.Circuit` carriers.

## Main definitions

* `neuronOutputDist`, `neuronOutputProb`: Definition 2 / Eq. (1) (`main.tex:88-93`) —
  computational-basis measurement of an associative measuring neuron's quantum state $|X_k\rangle$.
* `joinBits`, `oracleUCZ`, `inputFlipX`, `oracleU`: the parameterized phase-flip oracle
  $U_{ki}(ID_{ki}, B_{ki})$ acting on input and output qubit registers (`main.tex:125-155, 169`).
* `weightMean`, `weightVar`, `weightStdDev`, `weightZScore`, `repetitionCount`: Eq. (2)
  standard-score $N_i$ and repetition count $\lfloor b_k + N_i \rfloor$ (`main.tex:157-168`).
* `ketPlus`, `ketMinus`, `senderInitBits`, `senderHadamardCircuit`, `senderEncodeState`:
  sender $S$'s Hadamard encoding of `2` entries in $L_1$ (`main.tex:84, 171`).
* `allZeroBits`, `coincidenceCoeff`, `receiverState`, `paperEq4LHS`: Eq. (3) receiver state
  $|X_k\rangle$ and the literal Eq. (4) expression (`main.tex:177-189`).

## Main results

* `oracleU_eval_join_ket`, `oracleU_tags_matching_state`, `oracleU_fixes_mismatched_input`:
  exact phase-tagging semantics of $U_{ki}$ (`main.tex:169`).
* `weightZScore_fin_one`, `repetitionCount_fin_one_one`, `two_le_of_weightStdDev_pos`,
  `sum_weightZScore_eq_zero`, `sum_weightZScore_sq`, `weightZScore_le_iff`,
  `repetitionCount_mono`, `weightZScore_affine_invariant`, `abs_weightZScore_le_sqrt_pred`:
  algebraic, monotonicity, invariance, single-weight guard, and Samuelson-bound properties
  of Eq. (2) (`main.tex:157-168`).
* `ketPlus_measureProb`, `ketMinus_measureProb`, `senderEncode_measureProb`: exact uniform
  $\{0, 1\}$ replacement of `2`s via Hadamard gates while preserving `0` and `1` entries
  deterministically (`main.tex:171, 400`).
* `receiverState_of_injective`, `receiverState_equal_weights_ofLp`,
  `receiverState_equal_weights_mono`, `receiverState_overcomes_bias_iff`: coincidence-driven
  amplification and bias-threshold behavior of Definition 2 (`main.tex:88-97`).
* `receiverState_norm_sq`, `receiverState_norm_sq_of_ne_zero`: exact repaired normalization
  identity for Eq. (3).
* `receiverState_norm_sq_sub_paperEq4LHS_single_cluster`,
  `not_norm_sq_eq_one_of_paperEq4LHS_eq_one`: formal disproof showing that the literal Eq. (4)
  sum does not equal $\||X_k\rangle\|^2$ when inputs coincide (documented in `README.md`
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_02944

open Matrix Finset Complex Cslib.Quantum
open scoped ComplexConjugate

/-! ### 1. Definition 2: Associative Measuring Neuron Output (`main.tex:88-93`, Eq. (1)) -/

/-- The all-zero computational basis bitstring $0^{\otimes l}$ of length `l`. -/
def allZeroBits (l : ℕ) : Fin l → Bool := fun _ ↦ false

/-- Any bitstring with a `true` coordinate is distinct from `allZeroBits l`. -/
theorem ne_allZeroBits_of_eq_true {l : ℕ} {v : Fin l → Bool} {q : Fin l} (hq : v q = true) :
    v ≠ allZeroBits l := by
  intro h
  have hv := congrFun h q
  simp only [allZeroBits, hq, Bool.true_eq_false] at hv

/-- Definition 2 / Eq. (1) (`main.tex:88-93`): the classical output distribution
$y_k = M |X_k\rangle$ produced by measuring a unit state `psi : Qubits l` in the
computational basis. -/
noncomputable def neuronOutputDist {l : ℕ} (psi : Qubits l) (hpsi : ‖psi‖ = 1) :
    PMF (Fin l → Bool) :=
  Cslib.Quantum.measure psi hpsi

/-- Born-rule probability of observing basis state `y : Fin l → Bool` upon measuring `psi`. -/
noncomputable def neuronOutputProb {l : ℕ} (psi : Qubits l) (y : Fin l → Bool) : ℝ :=
  Cslib.Quantum.measureProb psi {y}

/-- Pointwise evaluation of `neuronOutputProb`: probability equals squared amplitude modulus. -/
theorem neuronOutputProb_eq_norm_sq {l : ℕ} (psi : Qubits l) (y : Fin l → Bool) :
    neuronOutputProb psi y = ‖psi.ofLp y‖ ^ 2 := by
  simp [neuronOutputProb, measureProb]

/-- Measurement probabilities are nonnegative. -/
theorem neuronOutputProb_nonneg {l : ℕ} (psi : Qubits l) (y : Fin l → Bool) :
    0 ≤ neuronOutputProb psi y :=
  measureProb_nonneg psi {y}

/-- The sum of all basis-state probabilities equals `‖psi‖ ^ 2`. -/
theorem sum_neuronOutputProb_eq_norm_sq {l : ℕ} (psi : Qubits l) :
    ∑ y : Fin l → Bool, neuronOutputProb psi y = ‖psi‖ ^ 2 := by
  simpa [neuronOutputProb_eq_norm_sq, measureProb] using measureProb_univ psi

/-- For any normalized neuron state (`‖psi‖ = 1`), the output probabilities sum to `1`. -/
theorem sum_neuronOutputProb_eq_one {l : ℕ} {psi : Qubits l} (hpsi : ‖psi‖ = 1) :
    ∑ y : Fin l → Bool, neuronOutputProb psi y = 1 := by
  rw [sum_neuronOutputProb_eq_norm_sq, hpsi, one_pow]

/-- The PMF mass assigned by `neuronOutputDist` equals `ENNReal.ofReal (neuronOutputProb psi y)`. -/
theorem neuronOutputDist_apply {l : ℕ} (psi : Qubits l) (hpsi : ‖psi‖ = 1) (y : Fin l → Bool) :
    neuronOutputDist psi hpsi y = ENNReal.ofReal (neuronOutputProb psi y) := by
  rw [neuronOutputDist, measure_apply, neuronOutputProb_eq_norm_sq]

/-! ### 2. Parameterized Oracle $U_{ki}$ (`main.tex:125-155, 169`) -/

/-- Concatenate an input bitstring `x : Fin l → Bool` and output bitstring `y : Fin l → Bool`
into a `(l + l)`-qubit register bitstring. -/
def joinBits {l : ℕ} (x y : Fin l → Bool) : Fin (l + l) → Bool :=
  Fin.addCases x y

/-- Left-register projection of `joinBits`. -/
@[simp] theorem joinBits_castAdd {l : ℕ} (x y : Fin l → Bool) (q : Fin l) :
    joinBits x y (Fin.castAdd l q) = x q :=
  Fin.addCases_left q

/-- Right-register projection of `joinBits` using `Fin.addNat`. -/
@[simp] theorem joinBits_addNat {l : ℕ} (x y : Fin l → Bool) (q : Fin l) :
    joinBits x y (q.addNat l) = y q := by
  have h : q.addNat l = Fin.natAdd l q := Fin.ext (Nat.add_comm q.val l)
  rw [h]
  exact Fin.addCases_right q

/-- The multiply-controlled `CZ` operator for `B_{ki} = 1` (`main.tex:127`): applies a `-1` phase
to basis state `|x, y⟩` iff `idSet` is nonempty and every qubit `q ∈ idSet` is `1` in both the
input register `x` and the output register `y`. -/
noncomputable def oracleUCZ {l : ℕ} (idSet : Finset (Fin l)) : Gate (l + l) :=
  ⟨diagonal fun z : Fin (l + l) → Bool ↦
      if idSet.Nonempty ∧
          (∀ q ∈ idSet, z (Fin.castAdd l q) = true ∧ z (q.addNat l) = true) then
        (-1 : ℂ)
      else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1 with z : 1
    by_cases h : idSet.Nonempty ∧
        (∀ q ∈ idSet, z (Fin.castAdd l q) = true ∧ z (q.addNat l) = true)
    · simp only [Pi.star_apply, eq_true h, ↓reduceIte, Complex.star_def, map_neg, map_one,
        mul_neg, mul_one, neg_neg]
    · simp only [Pi.star_apply, eq_false h, ↓reduceIte, Complex.star_def, map_one, mul_one]⟩

/-- Input-register Pauli-$X^{\otimes l} \otimes I^{\otimes l}$ gate flipping every input qubit
while leaving the output register untouched (`main.tex:142`). -/
noncomputable def inputFlipX (l : ℕ) : Gate (l + l) :=
  Gate.ofInvolutive
    (fun z : Fin (l + l) → Bool ↦
      joinBits (fun q ↦ !z (Fin.castAdd l q)) (fun q ↦ z (q.addNat l)))
    (fun z ↦ by
      funext k
      refine Fin.addCases (fun q ↦ by simp) (fun q ↦ ?_) k
      rw [show Fin.natAdd l q = q.addNat l from Fin.ext (Nat.add_comm l q.val)]
      simp)

/-- Action of `inputFlipX l` on a joined computational basis state `|x, y⟩`. -/
theorem inputFlipX_eval_join_ket {l : ℕ} (x y : Fin l → Bool) :
    unitaryEquiv (inputFlipX l) (ket (joinBits x y)) =
      ket (joinBits (fun q ↦ !x q) y) := by
  ext z
  simp only [unitaryEquiv_apply, mulVec, dotProduct, inputFlipX, Gate.ofInvolutive,
    Gate.ofPerm_apply, ket_apply]
  rw [Finset.sum_eq_single (joinBits x y)]
  · simp only [↓reduceIte, mul_one]
    have hEq :
        joinBits (fun q ↦ !joinBits x y (Fin.castAdd l q))
          (fun q ↦ joinBits x y (q.addNat l)) = joinBits (fun q ↦ !x q) y := by
      funext k
      refine Fin.addCases (fun q ↦ by simp) (fun q ↦ ?_) k
      rw [show Fin.natAdd l q = q.addNat l from Fin.ext (Nat.add_comm l q.val)]
      simp
    change (if z = joinBits (fun q ↦ !joinBits x y (Fin.castAdd l q))
      (fun q ↦ joinBits x y (q.addNat l)) then (1 : ℂ) else 0) = _
    rw [hEq]
  · intro w _ hw; simp [hw]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Parameterized oracle $U_{ki}(ID_{ki}, B_{ki})$ (`main.tex:125-155, 169`): for `b = true`
it is `oracleUCZ idSet`; for `b = false` it conjugates `oracleUCZ idSet` by `inputFlipX l` so
that input bits equal to `false` trigger the phase flip while restoring the input register. -/
noncomputable def oracleU {l : ℕ} (idSet : Finset (Fin l)) (b : Bool) : Gate (l + l) :=
  if b then oracleUCZ idSet else inputFlipX l * oracleUCZ idSet * inputFlipX l

/-- Action of `oracleUCZ idSet` on a joined computational basis state `|x, y⟩`. -/
theorem oracleUCZ_eval_join_ket {l : ℕ} (idSet : Finset (Fin l)) (x y : Fin l → Bool) :
    unitaryEquiv (oracleUCZ idSet) (ket (joinBits x y)) =
      (if idSet.Nonempty ∧ (∀ q ∈ idSet, x q = true ∧ y q = true) then (-1 : ℂ) else 1) •
        ket (joinBits x y) := by
  ext z
  simp only [unitaryEquiv_apply, mulVec, dotProduct, oracleUCZ, diagonal_apply,
    WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (joinBits x y)]
  · simp only [↓reduceIte, mul_one]
    by_cases hz : z = joinBits x y
    · subst hz; simp
    · simp [hz]
  · intro w _ hw; simp [hw]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact phase-tagging semantics of `oracleU idSet b` on `|x, y⟩` (`main.tex:125-155, 169`):
multiplies `|x, y⟩` by `-1` iff `idSet` is nonempty, `x` agrees with `b` on `idSet`, and `y` is
`1` on `idSet`; leaves all other basis states fixed. -/
theorem oracleU_eval_join_ket {l : ℕ} (idSet : Finset (Fin l)) (b : Bool)
    (x y : Fin l → Bool) :
    unitaryEquiv (oracleU idSet b) (ket (joinBits x y)) =
      (if idSet.Nonempty ∧ (∀ q ∈ idSet, x q = b ∧ y q = true) then (-1 : ℂ) else 1) •
        ket (joinBits x y) := by
  cases b
  · simp only [oracleU, Bool.false_eq_true, ↓reduceIte, unitaryEquiv_mul]
    rw [inputFlipX_eval_join_ket, oracleUCZ_eval_join_ket, map_smul, inputFlipX_eval_join_ket]
    have hnot : (fun q ↦ !!x q) = x := funext fun q ↦ Bool.not_not (x q)
    rw [hnot]
    have hiff : (∀ q ∈ idSet, (!x q) = true ∧ y q = true) ↔
        (∀ q ∈ idSet, x q = false ∧ y q = true) := by
      constructor <;> intro h q hq <;>
        have h' := h q hq <;> cases hx : x q <;> simp_all
    simp only [hiff]
  · simp only [oracleU, ↓reduceIte]
    exact oracleUCZ_eval_join_ket idSet x y

/-- `oracleU idSet b` is an involution: $U_{ki}^2 = I$. -/
theorem oracleU_mul_self {l : ℕ} (idSet : Finset (Fin l)) (b : Bool) :
    oracleU idSet b * oracleU idSet b = 1 := by
  apply unitary_eq_of_eval_ket
  intro z
  have hz : z = joinBits (fun q ↦ z (Fin.castAdd l q)) (fun q ↦ z (q.addNat l)) := by
    funext k
    refine Fin.addCases (fun q ↦ by simp) (fun q ↦ ?_) k
    rw [show Fin.natAdd l q = q.addNat l from Fin.ext (Nat.add_comm l q.val)]
    simp
  rw [hz, unitaryEquiv_mul, oracleU_eval_join_ket, map_smul, oracleU_eval_join_ket, smul_smul,
    unitaryEquiv_one]
  split_ifs <;> simp

/-- Matching inputs are tagged with a negative phase `-1` for amplitude amplification
(`main.tex:169`). -/
theorem oracleU_tags_matching_state {l : ℕ} {idSet : Finset (Fin l)} {b : Bool}
    {x y : Fin l → Bool} (hne : idSet.Nonempty) (hx : ∀ q ∈ idSet, x q = b)
    (hy : ∀ q ∈ idSet, y q = true) :
    unitaryEquiv (oracleU idSet b) (ket (joinBits x y)) = -(ket (joinBits x y)) := by
  have hcond : idSet.Nonempty ∧ (∀ q ∈ idSet, x q = b ∧ y q = true) :=
    ⟨hne, fun q hq ↦ ⟨hx q hq, hy q hq⟩⟩
  rw [oracleU_eval_join_ket]
  simp only [eq_true hcond, ↓reduceIte, neg_one_smul]

/-- Mismatched inputs leave the state completely unchanged, contributing nothing to amplification
(`main.tex:169`). -/
theorem oracleU_fixes_mismatched_input {l : ℕ} {idSet : Finset (Fin l)} {b : Bool}
    {x y : Fin l → Bool} (hmis : ∃ q ∈ idSet, x q ≠ b) :
    unitaryEquiv (oracleU idSet b) (ket (joinBits x y)) = ket (joinBits x y) := by
  have hcond : ¬(idSet.Nonempty ∧ (∀ q ∈ idSet, x q = b ∧ y q = true)) := by
    rintro ⟨_, hall⟩
    rcases hmis with ⟨q, hq, hneq⟩
    exact hneq (hall q hq).1
  rw [oracleU_eval_join_ket]
  simp only [hcond, ↓reduceIte, one_smul]

/-- Raw (un-uncomputed) `B_{ki} = 0` oracle `oracleUCZ idSet * inputFlipX l` (`main.tex:142`):
applies Pauli-$X$ to the input register and then controlled-$Z$, imparting the exact same `-1`
phase whenever `x` is `0` and `y` is `1` on `idSet`. -/
theorem oracleU_raw_zero_eval_join_ket {l : ℕ} (idSet : Finset (Fin l)) (x y : Fin l → Bool) :
    unitaryEquiv (oracleUCZ idSet * inputFlipX l) (ket (joinBits x y)) =
      (if idSet.Nonempty ∧ (∀ q ∈ idSet, x q = false ∧ y q = true) then (-1 : ℂ) else 1) •
        ket (joinBits (fun q ↦ !x q) y) := by
  rw [unitaryEquiv_mul, inputFlipX_eval_join_ket, oracleUCZ_eval_join_ket]
  have hiff : (∀ q ∈ idSet, (!x q) = true ∧ y q = true) ↔
      (∀ q ∈ idSet, x q = false ∧ y q = true) := by
    constructor <;> intro h q hq <;>
      have h' := h q hq <;> cases hx : x q <;> simp_all
  simp only [hiff]

/-! ### 3. Equation (2): Weight Z-Score $N_i$ and Repetition Count (`main.tex:157-168`) -/

/-- Arithmetic mean $\bar{w}_k = \frac{1}{l}\sum_{j=1}^l w_{kj}$ of a weight vector `w`. -/
noncomputable def weightMean {l : ℕ} (w : Fin l → ℝ) : ℝ :=
  (∑ j : Fin l, w j) / (l : ℝ)

/-- Population variance $\frac{1}{l}\sum_{j=1}^l (w_{kj} - \bar{w}_k)^2$ of a weight vector `w`. -/
noncomputable def weightVar {l : ℕ} (w : Fin l → ℝ) : ℝ :=
  (∑ j : Fin l, (w j - weightMean w) ^ 2) / (l : ℝ)

/-- Population standard deviation $\sigma_k = \sqrt{\frac{1}{l}\sum_{j=1}^l (w_{kj} - \bar{w}_k)^2}$
(`main.tex:162`). -/
noncomputable def weightStdDev {l : ℕ} (w : Fin l → ℝ) : ℝ :=
  Real.sqrt (weightVar w)

/-- Eq. (2) (`main.tex:162`): standard score $N_i = (w_{ki} - \bar{w}_k) / \sigma_k$ giving the
number of standard deviations `w i` lies above the mean weight. -/
noncomputable def weightZScore {l : ℕ} (w : Fin l → ℝ) (i : Fin l) : ℝ :=
  (w i - weightMean w) / weightStdDev w

/-- Total repetition count (`main.tex:157, 167`): returns `0` when there is only one weight and
it is `1` (`main.tex:157`), and otherwise $\lfloor b_k + N_i \rfloor$. -/
noncomputable def repetitionCount {l : ℕ} (b : ℝ) (w : Fin l → ℝ) (i : Fin l) : ℤ := by
  classical
  exact if l = 1 ∧ w i = 1 then 0 else ⌊b + weightZScore w i⌋

/-- Population variance is nonnegative. -/
theorem weightVar_nonneg {l : ℕ} (w : Fin l → ℝ) : 0 ≤ weightVar w := by
  unfold weightVar
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg l)

/-- Population standard deviation is nonnegative. -/
theorem weightStdDev_nonneg {l : ℕ} (w : Fin l → ℝ) : 0 ≤ weightStdDev w :=
  Real.sqrt_nonneg _

/-- Squaring the standard deviation recovers the population variance. -/
theorem weightStdDev_sq {l : ℕ} (w : Fin l → ℝ) : weightStdDev w ^ 2 = weightVar w :=
  Real.sq_sqrt (weightVar_nonneg w)

/-- Deviations from the mean sum to zero whenever `0 < l`. -/
theorem sum_sub_weightMean {l : ℕ} (hl : 0 < l) (w : Fin l → ℝ) :
    ∑ j : Fin l, (w j - weightMean w) = 0 := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    weightMean, mul_div_cancel₀ _ hlR, sub_self]

/-- Standard deviation vanishes iff all weights equal the mean (`0 < l`). -/
theorem weightStdDev_eq_zero_iff {l : ℕ} (hl : 0 < l) (w : Fin l → ℝ) :
    weightStdDev w = 0 ↔ ∀ j : Fin l, w j = weightMean w := by
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  rw [weightStdDev, Real.sqrt_eq_zero (weightVar_nonneg w), weightVar,
    div_eq_zero_iff]
  simp only [hlpos.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h j _
    rw [h j, sub_self, zero_pow two_ne_zero]

/-- Standard deviation is strictly positive iff two weights differ (`0 < l`). -/
theorem weightStdDev_pos_iff {l : ℕ} (hl : 0 < l) (w : Fin l → ℝ) :
    0 < weightStdDev w ↔ ∃ i j : Fin l, w i ≠ w j := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have h0 : weightStdDev w = 0 := by
      rw [weightStdDev_eq_zero_iff hl]
      intro j
      have hconst : ∀ k : Fin l, w k = w j := fun k ↦ hall k j
      simp only [weightMean, hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hl.ne')]
    linarith
  · rintro ⟨i, j, hij⟩
    have hne : weightStdDev w ≠ 0 := by
      intro h0
      have hall := (weightStdDev_eq_zero_iff hl w).mp h0
      exact hij ((hall i).trans (hall j).symm)
    exact lt_of_le_of_ne (weightStdDev_nonneg w) hne.symm

/-- Single-weight degeneracy (`main.tex:157, 162`): when `l = 1`, the population standard
deviation vanishes (`weightStdDev w = 0`), so Eq. (2)'s denominator is `0` and the single-weight
`w 0 = 1` case is handled separately (`repetitionCount_fin_one_one`). -/
theorem weightZScore_fin_one (w : Fin 1 → ℝ) : weightStdDev w = 0 := by
  have hmean : weightMean w = w 0 := by simp [weightMean]
  rw [weightStdDev_eq_zero_iff (by omega)]
  intro j; fin_cases j; exact hmean.symm

/-- Single-weight repetition guard (`main.tex:157`): when there is only one weight and it is `1`,
the operator is not applied at all (`repetitionCount b w 0 = 0`). -/
theorem repetitionCount_fin_one_one (b : ℝ) (w : Fin 1 → ℝ) (hw : w 0 = 1) :
    repetitionCount b w 0 = 0 := by
  simp [repetitionCount, hw]

/-- Positive standard deviation requires at least two weights (`2 ≤ l`). -/
theorem two_le_of_weightStdDev_pos {l : ℕ} {w : Fin l → ℝ} (hsd : 0 < weightStdDev w) :
    2 ≤ l := by
  by_contra hlt
  have hle : l ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
  · simp [weightStdDev, weightVar] at hsd
  · linarith [weightZScore_fin_one w]

/-- Whenever `0 < weightStdDev w` (so `2 ≤ l`), `repetitionCount b w i` equals
$\lfloor b + N_i \rfloor$. -/
theorem repetitionCount_eq_floor {l : ℕ} (b : ℝ) {w : Fin l → ℝ} (hsd : 0 < weightStdDev w)
    (i : Fin l) :
    repetitionCount b w i = ⌊b + weightZScore w i⌋ := by
  have hl : 2 ≤ l := two_le_of_weightStdDev_pos hsd
  have hne : l ≠ 1 := by omega
  simp [repetitionCount, hne]

/-- When `0 < weightStdDev w`, the z-scores sum to `0`. -/
theorem sum_weightZScore_eq_zero {l : ℕ} (w : Fin l → ℝ) (hsd : 0 < weightStdDev w) :
    ∑ i : Fin l, weightZScore w i = 0 := by
  have hl : 0 < l := Nat.lt_of_lt_of_le (by omega) (two_le_of_weightStdDev_pos hsd)
  simp only [weightZScore, ← Finset.sum_div, sum_sub_weightMean hl w, zero_div]

/-- When `0 < weightStdDev w`, the squared z-scores sum to `l` (unit variance). -/
theorem sum_weightZScore_sq {l : ℕ} (w : Fin l → ℝ) (hsd : 0 < weightStdDev w) :
    ∑ i : Fin l, weightZScore w i ^ 2 = (l : ℝ) := by
  have hl : 0 < l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    subst hl0
    simp [weightStdDev, weightVar] at hsd
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hsdne : weightStdDev w ≠ 0 := hsd.ne'
  have hsum : ∑ i : Fin l, (w i - weightMean w) ^ 2 = (l : ℝ) * weightStdDev w ^ 2 := by
    rw [weightStdDev_sq, weightVar, mul_div_cancel₀ _ hlR]
  calc
    ∑ i : Fin l, weightZScore w i ^ 2
        = (∑ i : Fin l, (w i - weightMean w) ^ 2) / weightStdDev w ^ 2 := by
          simp only [weightZScore, div_pow, ← Finset.sum_div]
    _ = ((l : ℝ) * weightStdDev w ^ 2) / weightStdDev w ^ 2 := by rw [hsum]
    _ = (l : ℝ) := mul_div_cancel_right₀ _ (pow_ne_zero 2 hsdne)

/-- Order-preservation (`main.tex:157`): larger weight yields larger z-score whenever
`0 < weightStdDev w`. -/
theorem weightZScore_le_iff {l : ℕ} {w : Fin l → ℝ} (hsd : 0 < weightStdDev w) (i j : Fin l) :
    weightZScore w i ≤ weightZScore w j ↔ w i ≤ w j := by
  simp only [weightZScore, div_le_div_iff_of_pos_right hsd, sub_le_sub_iff_right]

/-- Monotonicity of repetitions (`main.tex:157, 167`): larger weight produces at least as many
Grover repetitions whenever `0 < weightStdDev w`. -/
theorem repetitionCount_mono {l : ℕ} {b : ℝ} {w : Fin l → ℝ} (hsd : 0 < weightStdDev w)
    {i j : Fin l} (hw : w i ≤ w j) :
    repetitionCount b w i ≤ repetitionCount b w j := by
  rw [repetitionCount_eq_floor b hsd i, repetitionCount_eq_floor b hsd j]
  apply Int.floor_mono
  linarith [(weightZScore_le_iff hsd i j).mpr hw]

/-- Positive affine invariance of the z-score $N_i$ whenever `0 < weightStdDev w`: replacing
$w_j$ with $\alpha w_j + \beta$ ($\alpha > 0$) leaves $N_i$ unchanged. -/
theorem weightZScore_affine_invariant {l : ℕ} (w : Fin l → ℝ) (hsd : 0 < weightStdDev w)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (i : Fin l) :
    weightZScore (fun j ↦ α * w j + β) i = weightZScore w i := by
  have hl : 0 < l := Nat.lt_of_lt_of_le (by omega) (two_le_of_weightStdDev_pos hsd)
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hmean : weightMean (fun j ↦ α * w j + β) = α * weightMean w + β := by
    simp only [weightMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hlR]
  have hvar : weightVar (fun j ↦ α * w j + β) = α ^ 2 * weightVar w := by
    simp only [weightVar, hmean]
    have hterm : ∀ j : Fin l, (α * w j + β - (α * weightMean w + β)) ^ 2 =
        α ^ 2 * (w j - weightMean w) ^ 2 := fun j ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hsd_aff : weightStdDev (fun j ↦ α * w j + β) = α * weightStdDev w := by
    rw [weightStdDev, hvar, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le, weightStdDev]
  rw [weightZScore, hmean, hsd_aff]
  have hnum : α * w i + β - (α * weightMean w + β) = α * (w i - weightMean w) := by ring
  rw [hnum, mul_div_mul_left _ _ hα.ne', weightZScore]

/-- Samuelson's inequality (squared form): whenever `0 < weightStdDev w`, every z-score
satisfies $N_i^2 \le l - 1$. -/
theorem weightZScore_sq_le_pred {l : ℕ} (w : Fin l → ℝ) (hsd : 0 < weightStdDev w) (i : Fin l) :
    weightZScore w i ^ 2 ≤ (l : ℝ) - 1 := by
  have hl : 0 < l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    subst hl0
    simp [weightStdDev, weightVar] at hsd
  have hsum0 : ∑ j : Fin l, weightZScore w j = 0 := sum_weightZScore_eq_zero w hsd
  have hsum2 : ∑ j : Fin l, weightZScore w j ^ 2 = (l : ℝ) := sum_weightZScore_sq w hsd
  have herase_sum : ∑ j ∈ Finset.univ.erase i, weightZScore w j = -weightZScore w i := by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ weightZScore w j) (Finset.mem_univ i)
    linarith
  have herase_sq : ∑ j ∈ Finset.univ.erase i, weightZScore w j ^ 2 =
      (l : ℝ) - weightZScore w i ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ weightZScore w j ^ 2) (Finset.mem_univ i)
    linarith
  have hcs : (∑ j ∈ Finset.univ.erase i, weightZScore w j) ^ 2 ≤
      ((Finset.univ.erase i).card : ℝ) * ∑ j ∈ Finset.univ.erase i, weightZScore w j ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ.erase i).card : ℝ) = (l : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hl, Nat.cast_one]
  rw [herase_sum, neg_sq, herase_sq, hcard] at hcs
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  nlinarith

/-- Samuelson's inequality: whenever `0 < weightStdDev w`, $|N_i| \le \sqrt{l - 1}$. -/
theorem abs_weightZScore_le_sqrt_pred {l : ℕ} (w : Fin l → ℝ) (hsd : 0 < weightStdDev w)
    (i : Fin l) :
    |weightZScore w i| ≤ Real.sqrt ((l : ℝ) - 1) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (weightZScore_sq_le_pred w hsd i)

/-- Sum of continuous repetition budgets $\sum_{i=1}^l (b_k + N_i) = l \cdot b_k$ whenever
`0 < weightStdDev w`. -/
theorem sum_bias_add_weightZScore {l : ℕ} (b : ℝ) (w : Fin l → ℝ) (hsd : 0 < weightStdDev w) :
    ∑ i : Fin l, (b + weightZScore w i) = (l : ℝ) * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_weightZScore_eq_zero w hsd, add_zero]

/-! ### 4. Sender's Hadamard Encoding of `2`s in $L_1$ (`main.tex:84, 171, 400, 408`) -/

/-- The single-qubit state $|+\rangle = H|0\rangle = (|0\rangle + |1\rangle)/\sqrt{2}$
(`main.tex:171, 400`). -/
noncomputable def ketPlus : Qubits 1 :=
  (place1 Gate.hadamard (0 : Fin 1)).eval (ket (fun _ ↦ false))

/-- The single-qubit state $|-\rangle = H|1\rangle = (|0\rangle - |1\rangle)/\sqrt{2}$
(`main.tex:171, 400`). -/
noncomputable def ketMinus : Qubits 1 :=
  (place1 Gate.hadamard (0 : Fin 1)).eval (ket (fun _ ↦ true))

/-- Measuring $|+\rangle$ yields either `|0⟩` or `|1⟩` with exact probability `1/2`
(`main.tex:171, 400`). -/
theorem ketPlus_measureProb (y : Fin 1 → Bool) : neuronOutputProb ketPlus y = 1 / 2 := by
  rw [neuronOutputProb_eq_norm_sq, ketPlus, eval_place1_hadamard_ket]
  have huf : Function.update (fun _ : Fin 1 ↦ false) 0 false = fun _ ↦ false := by
    funext i; fin_cases i; simp
  have hut : Function.update (fun _ : Fin 1 ↦ false) 0 true = fun _ ↦ true := by
    funext i; fin_cases i; simp
  rw [huf, hut]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, WithLp.ofLp_smul, WithLp.ofLp_add,
    Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul]
  have hcases : y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) := by
    cases hy : y 0
    · left; funext i; fin_cases i; exact hy
    · right; funext i; fin_cases i; exact hy
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0; simp at this
  rcases hcases with rfl | rfl <;>
    simp [hne, hne.symm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Measuring $|-\rangle$ yields either `|0⟩` or `|1⟩` with exact probability `1/2`
(`main.tex:171, 400`). -/
theorem ketMinus_measureProb (y : Fin 1 → Bool) : neuronOutputProb ketMinus y = 1 / 2 := by
  rw [neuronOutputProb_eq_norm_sq, ketMinus, eval_place1_hadamard_ket]
  have huf : Function.update (fun _ : Fin 1 ↦ true) 0 false = fun _ ↦ false := by
    funext i; fin_cases i; simp
  have hut : Function.update (fun _ : Fin 1 ↦ true) 0 true = fun _ ↦ true := by
    funext i; fin_cases i; simp
  rw [huf, hut]
  simp only [↓reduceIte, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    ket_apply, smul_eq_mul]
  have hcases : y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) := by
    cases hy : y 0
    · left; funext i; fin_cases i; exact hy
    · right; funext i; fin_cases i; exact hy
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0; simp at this
  rcases hcases with rfl | rfl <;>
    simp [hne, hne.symm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Initial computational-basis bitstring prepared by sender $S$ for a trit list
`L : Fin l → Fin 3` (entries `0`, `1`, `2`) and vote bit `B : Bool`: `0 ↦ |0⟩`, `1 ↦ |1⟩`,
and `2 ↦ |0⟩` if `B = true` (yielding $|+\rangle$ after $H$) or `|1⟩` if `B = false`
(yielding $|-\rangle$ after $H$) (`main.tex:171`). -/
def senderInitBits {l : ℕ} (L : Fin l → Fin 3) (B : Bool) : Fin l → Bool :=
  fun i ↦ if L i = 1 then true else if L i = 2 then !B else false

/-- On a `0` entry of `L`, `senderInitBits` prepares `false`. -/
theorem senderInitBits_of_zero {l : ℕ} (L : Fin l → Fin 3) (B : Bool) {i : Fin l}
    (hi : L i = 0) : senderInitBits L B i = false := by
  simp [senderInitBits, hi]

/-- On a `1` entry of `L`, `senderInitBits` prepares `true`. -/
theorem senderInitBits_of_one {l : ℕ} (L : Fin l → Fin 3) (B : Bool) {i : Fin l}
    (hi : L i = 1) : senderInitBits L B i = true := by
  simp [senderInitBits, hi]

/-- On a `2` entry of `L`, `senderInitBits` prepares `!B`. -/
theorem senderInitBits_of_two {l : ℕ} (L : Fin l → Fin 3) (B : Bool) {i : Fin l}
    (hi : L i = 2) : senderInitBits L B i = !B := by
  simp [senderInitBits, hi]

/-- The circuit applying a Hadamard gate to every qubit position `i` where `L i = 2`
(`main.tex:171`). -/
noncomputable def senderHadamardCircuit {l : ℕ} (L : Fin l → Fin 3) : Circuit l :=
  (List.finRange l).filterMap fun i ↦ if L i = 2 then some (place1 Gate.hadamard i) else none

/-- The `l`-qubit state sent by $S$ to each distributor (`main.tex:171`). -/
noncomputable def senderEncodeState {l : ℕ} (L : Fin l → Fin 3) (B : Bool) : Qubits l :=
  (senderHadamardCircuit L).run (senderInitBits L B)

/-- The sender's encoded quantum register is a unit vector. -/
theorem senderEncodeState_norm {l : ℕ} (L : Fin l → Fin 3) (B : Bool) :
    ‖senderEncodeState L B‖ = 1 :=
  Circuit.norm_run _ _

private theorem eval_hadamard_list_ofLp {l : ℕ} (ws : List (Fin l)) (hnd : ws.Nodup)
    (x y : Fin l → Bool) :
    (Circuit.eval (ws.map fun i ↦ place1 Gate.hadamard i) (ket x)).ofLp y =
      if ∀ j : Fin l, j ∉ ws → y j = x j then
        ∏ i ∈ ws.toFinset,
          ((if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
      else 0 := by
  induction ws generalizing x with
  | nil =>
    simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, not_false_eq_true,
      forall_const, List.toFinset_nil, Finset.prod_empty]
    by_cases h : y = x
    · subst h; simp
    · have hnot : ¬∀ j : Fin l, y j = x j := fun hall ↦ h (funext hall)
      simp only [h, hnot, ↓reduceIte]
  | cons i tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hi_not_mem, htl_nd⟩
    simp only [List.map_cons, Circuit.eval_cons]
    rw [eval_place1_hadamard_ket, map_smul, map_add, map_smul, WithLp.ofLp_smul, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ih htl_nd (Function.update x i false), ih htl_nd (Function.update x i true)]
    have hprod_upd : ∀ b : Bool,
        (∏ j ∈ tl.toFinset,
            ((if y j && Function.update x i b j then (-1 : ℂ) else 1) *
              ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) =
          ∏ j ∈ tl.toFinset,
            ((if y j && x j then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
      intro b
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi_not_mem (h ▸ List.mem_toFinset.mp hj)
      rw [Function.update_of_ne hji]
    rw [hprod_upd false, hprod_upd true]
    have hcond_eq : ∀ b : Bool,
        (∀ j : Fin l, j ∉ tl → y j = Function.update x i b j) ↔
          (y i = b ∧ ∀ j : Fin l, j ∉ i :: tl → y j = x j) := by
      intro b
      constructor
      · intro h
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have hi := h i hi_not_mem
          simpa using hi
        · have hji : j ≠ i := fun heq ↦ hj (by simp [heq])
          have hjtl : j ∉ tl := fun hm ↦ hj (by simp [hm])
          simpa [Function.update_of_ne hji] using h j hjtl
      · rintro ⟨hyi, hrest⟩ j hjtl
        by_cases hji : j = i
        · subst hji; simpa using hyi
        · rw [Function.update_of_ne hji]
          exact hrest j (by simp [hji, hjtl])
    have hnot : i ∉ tl.toFinset := by simpa using hi_not_mem
    simp only [hcond_eq false, hcond_eq true, List.toFinset_cons, Finset.prod_insert hnot]
    by_cases hrest : ∀ j : Fin l, j ∉ i :: tl → y j = x j
    · simp only [eq_true hrest, ↓reduceIte, and_true]
      cases y i <;> cases x i <;> simp
    · simp only [eq_false hrest, ↓reduceIte, and_false, add_zero, mul_zero]

/-- Exact computational-basis measurement probabilities of the sender's encoded register
(`main.tex:171, 400`): every `0` and `1` entry in `L` is measured deterministically as `0` or `1`,
and every `2` entry is replaced independently and uniformly by `0` or `1` with probability `1/2`,
regardless of the vote bit `B`. -/
theorem senderEncode_measureProb {l : ℕ} (L : Fin l → Fin 3) (B : Bool) (y : Fin l → Bool) :
    neuronOutputProb (senderEncodeState L B) y =
      if ∀ j : Fin l, L j ≠ 2 → y j = senderInitBits L B j then
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin l ↦ L i = 2).card
      else 0 := by
  let ws : List (Fin l) := (List.finRange l).filter fun i ↦ decide (L i = 2)
  have hcirc : senderHadamardCircuit L = ws.map fun i ↦ place1 Gate.hadamard i := by
    simp only [senderHadamardCircuit, ws]
    induction List.finRange l with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : L a = 2 <;> simp [ha, ih]
  have hnd : ws.Nodup := (List.nodup_finRange l).filter _
  have hmem : ∀ j : Fin l, j ∈ ws ↔ L j = 2 := by
    intro j
    simp [ws, List.mem_filter, List.mem_finRange]
  have htoFinset : ws.toFinset = Finset.univ.filter fun i : Fin l ↦ L i = 2 := by
    ext j
    simp [List.mem_toFinset, hmem]
  rw [neuronOutputProb_eq_norm_sq, senderEncodeState, Circuit.run, hcirc,
    eval_hadamard_list_ofLp ws hnd]
  have hcond_iff : (∀ j : Fin l, j ∉ ws → y j = senderInitBits L B j) ↔
      (∀ j : Fin l, L j ≠ 2 → y j = senderInitBits L B j) := by
    simp [hmem]
  simp only [hcond_iff, htoFinset]
  split_ifs with h
  · rw [norm_prod, ← Finset.prod_pow]
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin l ↦ L i = 2),
        ‖(if y i && senderInitBits L B i then (-1 : ℂ) else 1) *
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      intro i _
      cases y i && senderInitBits L B i <;>
        simp [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  · simp

/-! ### 5. Equations (3) and (4): Receiver State $|X_k\rangle$, Coincidence, and Disproof -/

/-- Inner product of computational basis kets equals the Kronecker delta $\delta(u, v)$. -/
theorem inner_ket_eq_delta {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι) :
    inner ℂ (ket u) (ket v) = if u = v then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, ket_apply]
  rw [Finset.sum_eq_single v]
  · by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro y _ hyv; simp [hyv]
  · intro hv; exact (hv (Finset.mem_univ v)).elim

/-- Eq. (3) (`main.tex:178`): the receiver associative measuring neuron state
$|X_k\rangle = b_k |0^{\otimes l}\rangle +
\sum_i \sum_{j \neq i} (\langle x_i | x_j \rangle w_{ki} w_{kj}) |x_i\rangle$. -/
noncomputable def receiverState {l m : ℕ} (b : ℝ) (x : Fin m → (Fin l → Bool))
    (w : Fin m → ℝ) : Qubits l :=
  (b : ℂ) • ket (allZeroBits l) +
    ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      (inner ℂ (ket (x i)) (ket (x j)) * ((w i * w j : ℝ) : ℂ)) • ket (x i)

/-- Total coincidence weight accumulated on basis state `v` in Eq. (3):
$\sum_{i : x_i = v} \sum_{j \neq i,\, x_j = v} w_i w_j$. -/
def coincidenceCoeff {l m : ℕ} (x : Fin m → (Fin l → Bool)) (w : Fin m → ℝ)
    (v : Fin l → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ x i = v),
    ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin m ↦ x j = v), w i * w j

/-- Exact computational-basis amplitude of `receiverState` at basis state `v`. -/
theorem receiverState_ofLp {l m : ℕ} (b : ℝ) (x : Fin m → (Fin l → Bool)) (w : Fin m → ℝ)
    (v : Fin l → Bool) :
    (receiverState b x w).ofLp v =
      (((if v = allZeroBits l then b else 0) + coincidenceCoeff x w v : ℝ) : ℂ) := by
  simp only [receiverState, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, ket_apply, inner_ket_eq_delta, smul_eq_mul]
  push_cast
  have hbias : (b : ℂ) * (if v = allZeroBits l then (1 : ℂ) else 0) =
      ((if v = allZeroBits l then b else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hbias]
  congr 1
  unfold coincidenceCoeff
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = v
  · simp only [hxi, ↓reduceIte]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : x j = v
    · simp [hxj]
    · simp [hxj, Ne.symm hxj]
  · simp only [hxi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hxi]

/-- Zero-coincidence collapse (Definition 2, `main.tex:88-97`): if all input basis states are
pairwise distinct (`Function.Injective x`), the coincidence sum vanishes and
$|X_k\rangle = b_k |0^{\otimes l}\rangle$. -/
theorem receiverState_of_injective {l m : ℕ} (b : ℝ) {x : Fin m → (Fin l → Bool)}
    (hinj : Function.Injective x) (w : Fin m → ℝ) :
    receiverState b x w = (b : ℂ) • ket (allZeroBits l) := by
  ext v
  rw [receiverState_ofLp]
  have hzero : coincidenceCoeff x w v = 0 := by
    unfold coincidenceCoeff
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hxi : x i = v := (Finset.mem_filter.mp hi).2
    have hxj : x j = v := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    exact (hji (hinj (hxj.trans hxi.symm))).elim
  rw [hzero, add_zero]
  by_cases hv : v = allZeroBits l <;> simp [hv]

/-- Multiplicity formula for uniform weights (`w i = c`): the coincidence coefficient of basis
state `v` with multiplicity `cnt v = |{i | x i = v}|` equals `cnt v * (cnt v - 1) * c ^ 2`. -/
theorem coincidenceCoeff_const_weight {l m : ℕ} (x : Fin m → (Fin l → Bool)) (c : ℝ)
    (v : Fin l → Bool) :
    coincidenceCoeff x (fun _ ↦ c) v =
      (((Finset.univ.filter fun i : Fin m ↦ x i = v).card *
        ((Finset.univ.filter fun i : Fin m ↦ x i = v).card - 1) : ℕ) : ℝ) * c ^ 2 := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ x i = v
  have hinner : ∀ i ∈ S,
      (Finset.univ.erase i).filter (fun j : Fin m ↦ x j = v) = S.erase i := by
    intro i _
    ext j
    simp [S, and_comm]
  unfold coincidenceCoeff
  have hsum :
      (∑ i ∈ S, ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin m ↦ x j = v), c * c) =
        ∑ i ∈ S, (((S.card - 1 : ℕ) : ℝ) * (c * c)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hinner i hi, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]
  change (∑ i ∈ S, ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin m ↦ x j = v), c * c) = _
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, sq]
  ring

/-- Exact amplitude of a non-zero basis state `v ≠ 0^l` under uniform weights `c`. -/
theorem receiverState_equal_weights_ofLp {l m : ℕ} (b c : ℝ) (x : Fin m → (Fin l → Bool))
    {v : Fin l → Bool} (hv : v ≠ allZeroBits l) :
    (receiverState b x (fun _ ↦ c)).ofLp v =
      ((((Finset.univ.filter fun i : Fin m ↦ x i = v).card *
        ((Finset.univ.filter fun i : Fin m ↦ x i = v).card - 1) : ℕ) : ℝ) * c ^ 2 : ℂ) := by
  rw [receiverState_ofLp, coincidenceCoeff_const_weight]
  simp only [hv, ↓reduceIte, zero_add]
  push_cast
  rfl

/-- Multiplicity monotonicity (Definition 2, `main.tex:88-97`): under uniform non-zero weights, a
non-zero basis state appearing more often has strictly higher measurement probability (whenever it
appears at least twice). -/
theorem receiverState_equal_weights_mono {l m : ℕ} (b c : ℝ) (hc : c ≠ 0)
    (x : Fin m → (Fin l → Bool)) {v₁ v₂ : Fin l → Bool}
    (hv₁ : v₁ ≠ allZeroBits l) (hv₂ : v₂ ≠ allZeroBits l)
    (hlt : (Finset.univ.filter fun i : Fin m ↦ x i = v₁).card <
      (Finset.univ.filter fun i : Fin m ↦ x i = v₂).card)
    (h2 : 2 ≤ (Finset.univ.filter fun i : Fin m ↦ x i = v₂).card) :
    neuronOutputProb (receiverState b x (fun _ ↦ c)) v₁ <
      neuronOutputProb (receiverState b x (fun _ ↦ c)) v₂ := by
  rw [neuronOutputProb_eq_norm_sq, neuronOutputProb_eq_norm_sq,
    receiverState_equal_weights_ofLp b c x hv₁, receiverState_equal_weights_ofLp b c x hv₂]
  set k₁ := (Finset.univ.filter fun i : Fin m ↦ x i = v₁).card
  set k₂ := (Finset.univ.filter fun i : Fin m ↦ x i = v₂).card
  have hprod_lt : k₁ * (k₁ - 1) < k₂ * (k₂ - 1) := by
    have hk₁ : k₁ ≤ k₂ - 1 := by omega
    have hk₂ : 0 < k₂ - 1 := by omega
    calc
      k₁ * (k₁ - 1) ≤ k₁ * (k₂ - 1) := Nat.mul_le_mul_left k₁ (by omega)
      _ < k₂ * (k₂ - 1) := Nat.mul_lt_mul_of_pos_right hlt hk₂
  have hc2 : (0 : ℝ) < c ^ 2 := sq_pos_of_ne_zero hc
  have hreal_lt : ((k₁ * (k₁ - 1) : ℕ) : ℝ) * c ^ 2 < ((k₂ * (k₂ - 1) : ℕ) : ℝ) * c ^ 2 := by
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hprod_lt) hc2
  have hnn : 0 ≤ ((k₁ * (k₁ - 1) : ℕ) : ℝ) * c ^ 2 := by positivity
  have hcast : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r hr ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have h1 : ‖(((k₁ * (k₁ - 1) : ℕ) : ℝ) : ℂ) * (c : ℂ) ^ 2‖ ^ 2 =
      (((k₁ * (k₁ - 1) : ℕ) : ℝ) * c ^ 2) ^ 2 := by
    have : (((k₁ * (k₁ - 1) : ℕ) : ℝ) : ℂ) * (c : ℂ) ^ 2 =
        ((((k₁ * (k₁ - 1) : ℕ) : ℝ) * c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hcast _ hnn]
  have h2' : ‖(((k₂ * (k₂ - 1) : ℕ) : ℝ) : ℂ) * (c : ℂ) ^ 2‖ ^ 2 =
      (((k₂ * (k₂ - 1) : ℕ) : ℝ) * c ^ 2) ^ 2 := by
    have : (((k₂ * (k₂ - 1) : ℕ) : ℝ) : ℂ) * (c : ℂ) ^ 2 =
        ((((k₂ * (k₂ - 1) : ℕ) : ℝ) * c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hcast _ (by positivity)]
  rw [h1, h2']
  nlinarith

/-- Bias-overcoming threshold (Definition 2, `main.tex:88-97`): when all inputs are non-zero and
have uniform weight `c`, basis state `v ≠ 0^l` has strictly higher measurement probability than
the bias state $|0^{\otimes l}\rangle$ iff $|b| < \mathrm{cnt}(v)(\mathrm{cnt}(v) - 1) c^2$. -/
theorem receiverState_overcomes_bias_iff {l m : ℕ} (b c : ℝ) (x : Fin m → (Fin l → Bool))
    (hne0 : ∀ i : Fin m, x i ≠ allZeroBits l) {v : Fin l → Bool} (hv : v ≠ allZeroBits l) :
    neuronOutputProb (receiverState b x (fun _ ↦ c)) (allZeroBits l) <
        neuronOutputProb (receiverState b x (fun _ ↦ c)) v ↔
      |b| < (((Finset.univ.filter fun i : Fin m ↦ x i = v).card *
        ((Finset.univ.filter fun i : Fin m ↦ x i = v).card - 1) : ℕ) : ℝ) * c ^ 2 := by
  have h0coeff : coincidenceCoeff x (fun _ ↦ c) (allZeroBits l) = 0 := by
    unfold coincidenceCoeff
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact (hne0 i (Finset.mem_filter.mp hi).2).elim
  rw [neuronOutputProb_eq_norm_sq, neuronOutputProb_eq_norm_sq,
    receiverState_ofLp b x (fun _ ↦ c) (allZeroBits l), h0coeff,
    receiverState_equal_weights_ofLp b c x hv]
  simp only [↓reduceIte, add_zero]
  set r : ℝ := (((Finset.univ.filter fun i : Fin m ↦ x i = v).card *
    ((Finset.univ.filter fun i : Fin m ↦ x i = v).card - 1) : ℕ) : ℝ) * c ^ 2
  have hr : 0 ≤ r := by positivity
  have hnorm_b : ‖(b : ℂ)‖ ^ 2 = |b| ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hnorm_r : ‖((((Finset.univ.filter fun i : Fin m ↦ x i = v).card *
      ((Finset.univ.filter fun i : Fin m ↦ x i = v).card - 1) : ℕ) : ℝ) : ℂ) *
      (c : ℂ) ^ 2‖ ^ 2 = r ^ 2 := by
    have : ((((Finset.univ.filter fun i : Fin m ↦ x i = v).card *
        ((Finset.univ.filter fun i : Fin m ↦ x i = v).card - 1) : ℕ) : ℝ) : ℂ) *
        (c : ℂ) ^ 2 = (r : ℂ) := by
      simp only [r]; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [hnorm_b, hnorm_r]
  constructor
  · intro hlt
    nlinarith [abs_nonneg b]
  · intro hlt
    nlinarith [abs_nonneg b]

/-- Exact (repaired) normalization identity for Eq. (3) (`main.tex:178-189`): the squared norm of
$|X_k\rangle$ sums the squares of the *aggregated* coincidence amplitudes per distinct basis state
(including interference with $b_k$ on $|0^{\otimes l}\rangle$). -/
theorem receiverState_norm_sq {l m : ℕ} (b : ℝ) (x : Fin m → (Fin l → Bool)) (w : Fin m → ℝ) :
    ‖receiverState b x w‖ ^ 2 =
      (b + coincidenceCoeff x w (allZeroBits l)) ^ 2 +
        ∑ v ∈ Finset.univ.erase (allZeroBits l), coincidenceCoeff x w v ^ 2 := by
  rw [← sum_neuronOutputProb_eq_norm_sq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (allZeroBits l))]
  congr 1
  · rw [neuronOutputProb_eq_norm_sq, receiverState_ofLp]
    simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : v ≠ allZeroBits l := (Finset.mem_erase.mp hv).1
    rw [neuronOutputProb_eq_norm_sq, receiverState_ofLp]
    simp only [hne, ↓reduceIte, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Repaired Eq. (4) when all input basis states are non-zero (`∀ i, x i ≠ 0^l`). -/
theorem receiverState_norm_sq_of_ne_zero {l m : ℕ} (b : ℝ) (x : Fin m → (Fin l → Bool))
    (w : Fin m → ℝ) (hne0 : ∀ i : Fin m, x i ≠ allZeroBits l) :
    ‖receiverState b x w‖ ^ 2 =
      b ^ 2 + ∑ v ∈ Finset.univ.erase (allZeroBits l), coincidenceCoeff x w v ^ 2 := by
  have h0 : coincidenceCoeff x w (allZeroBits l) = 0 := by
    unfold coincidenceCoeff
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact (hne0 i (Finset.mem_filter.mp hi).2).elim
  rw [receiverState_norm_sq, h0, add_zero]

/-- The literal LHS of Eq. (4) (`main.tex:188`):
$b_k^2 + \sum_i \sum_{j \neq i} \delta(x_i, x_j) (w_{ki} w_{kj})^2$. -/
def paperEq4LHS {l m : ℕ} (b : ℝ) (x : Fin m → (Fin l → Bool)) (w : Fin m → ℝ) : ℝ :=
  b ^ 2 + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, if x i = x j then (w i * w j) ^ 2 else 0

/-- On pairwise distinct inputs (`Function.Injective x`), the literal Eq. (4) LHS coincides with
`‖receiverState b x w‖ ^ 2` (both equal `b ^ 2`). -/
theorem paperEq4LHS_eq_norm_sq_of_injective {l m : ℕ} (b : ℝ) {x : Fin m → (Fin l → Bool)}
    (hinj : Function.Injective x) (w : Fin m → ℝ) :
    paperEq4LHS b x w = ‖receiverState b x w‖ ^ 2 := by
  have hsum : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      if x i = x j then (w i * w j) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : x i ≠ x j := fun h ↦ hji (hinj h.symm)
    simp only [hne, ↓reduceIte]
  rw [paperEq4LHS, hsum, add_zero, receiverState_of_injective b hinj w, norm_smul, norm_ket,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact discrepancy between the true squared norm of Eq. (3) and the literal Eq. (4) LHS when
`m` inputs all coincide on a single non-zero basis state `v₀ ≠ 0^l` with uniform weight `w`:
`‖|X_k⟩‖² - Eq4LHS = m(m-1)(m(m-1) - 1) w⁴`, which is strictly positive for all `m ≥ 2, w ≠ 0`. -/
theorem receiverState_norm_sq_sub_paperEq4LHS_single_cluster {l m : ℕ} (b c : ℝ)
    {v₀ : Fin l → Bool} (hv₀ : v₀ ≠ allZeroBits l) :
    ‖receiverState b (fun _ : Fin m ↦ v₀) (fun _ ↦ c)‖ ^ 2 -
        paperEq4LHS b (fun _ : Fin m ↦ v₀) (fun _ ↦ c) =
      (((m * (m - 1) : ℕ) : ℝ) ^ 2 - ((m * (m - 1) : ℕ) : ℝ)) * c ^ 4 := by
  have hne0 : ∀ _ : Fin m, v₀ ≠ allZeroBits l := fun _ ↦ hv₀
  rw [receiverState_norm_sq_of_ne_zero b (fun _ : Fin m ↦ v₀) (fun _ ↦ c) hne0]
  have hsum_norm :
      ∑ v ∈ Finset.univ.erase (allZeroBits l),
          coincidenceCoeff (fun _ : Fin m ↦ v₀) (fun _ ↦ c) v ^ 2 =
        (((m * (m - 1) : ℕ) : ℝ) * c ^ 2) ^ 2 := by
    rw [Finset.sum_eq_single v₀]
    · rw [coincidenceCoeff_const_weight]
      simp
    · intro v _ hvv₀
      have hempty : (Finset.univ.filter fun _ : Fin m ↦ v₀ = v) = ∅ := by
        ext i; simp [Ne.symm hvv₀]
      simp [coincidenceCoeff_const_weight, hempty]
    · intro hnot
      exact (hnot (Finset.mem_erase.mpr ⟨hv₀, Finset.mem_univ v₀⟩)).elim
  have hsum_eq4 :
      paperEq4LHS b (fun _ : Fin m ↦ v₀) (fun _ ↦ c) =
        b ^ 2 + ((m * (m - 1) : ℕ) : ℝ) * c ^ 4 := by
    unfold paperEq4LHS
    congr 1
    simp only [↓reduceIte, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hsum_norm, hsum_eq4]
  ring

/-- Formal disproof of Eq. (4) (`main.tex:188`) as the normalization condition of Eq. (3)
(`main.tex:178`): on a 6-qubit register (`l = 6`, matching the paper's Melbourne design) with
`m = 2` identical non-zero inputs and positive weights, `paperEq4LHS = 1` does NOT imply
`‖receiverState‖² = 1` (in fact `‖receiverState‖² = 2`). -/
theorem not_norm_sq_eq_one_of_paperEq4LHS_eq_one :
    ∃ (b : ℝ) (x : Fin 2 → (Fin 6 → Bool)) (w : Fin 2 → ℝ),
      (∀ i, x i ≠ allZeroBits 6) ∧
      (∀ i, 0 < w i) ∧
      paperEq4LHS b x w = 1 ∧
      ‖receiverState b x w‖ ^ 2 = 2 ∧
      ‖receiverState b x w‖ ^ 2 ≠ 1 := by
  let v₀ : Fin 6 → Bool := fun i ↦ i = 0 || i = 2
  have hv₀ : v₀ ≠ allZeroBits 6 := by
    intro h
    have := congrFun h 0
    simp [v₀, allZeroBits] at this
  let c : ℝ := Real.sqrt (Real.sqrt (1 / 2))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc4 : c ^ 4 = 1 / 2 := by
    have hc2 : c ^ 2 = Real.sqrt (1 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = Real.sqrt (1 / 2) ^ 2 := by rw [hc2]
      _ = 1 / 2 := Real.sq_sqrt (by norm_num)
  have heq4 : paperEq4LHS 0 (fun _ : Fin 2 ↦ v₀) (fun _ ↦ c) = 1 := by
    unfold paperEq4LHS
    have hsum : (∑ _i : Fin 2, ∑ _j ∈ Finset.univ.erase _i, (c * c) ^ 2) = 2 * c ^ 4 := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [↓reduceIte]
    rw [hsum, hc4]
    norm_num
  have hnorm2 : ‖receiverState 0 (fun _ : Fin 2 ↦ v₀) (fun _ ↦ c)‖ ^ 2 = 2 := by
    have hdiff := receiverState_norm_sq_sub_paperEq4LHS_single_cluster (l := 6) (m := 2) 0 c hv₀
    rw [heq4, hc4] at hdiff
    norm_num at hdiff
    linarith
  exact ⟨0, fun _ ↦ v₀, fun _ ↦ c, fun _ ↦ hv₀, fun _ ↦ hc_pos, heq4, hnorm2, by linarith⟩

end Papers.arxiv_2301_02944

end
